import Winnow.Wallet.ImportBundle
import Winnow.Wallet.HistoryLedger
import Winnow.Wallet.CoinSelection
import Winnow.Wallet.Descriptor
import Winnow.Wallet.PSBTRoles
import Winnow.Keys.BIP39
import Winnow.Keys.BIP86
import Winnow.Keys.KeyStore
import Winnow.Keys.SilentPayments
import Winnow.Tx.FundingSources
import Winnow.Net.FilterSync
import Std.Sync.Mutex

/-! # The single-sig wallet (port of `actor Wallet` in `Sources/WalletCore/Wallet/Wallet.swift`, plus
`Wallet.importing` / `verifyImport` from `ImportBundle.swift`)

The Swift actor becomes a structure whose mutable state is an `IO.Ref WalletState`; every method is an
`IO` action (`WM`, failing with the Swift error's case). Operations that Swift writes as "persist a
candidate, then adopt it" do exactly that here; the two that mutate first and persist after
(`recordScanHeight`, and `freshReceiveAddress`, which restores the index on failure) keep that order.
The wallet file is written atomically (temporary file in the same directory, then rename) with sorted
keys (the Swift `JSONEncoder()` uses a per-process hash order; the bytes otherwise agree).

Randomness — the fresh mnemonic's entropy, the anti-fee-sniping draws, the change position, BIP340
auxiliary randomness — comes from an injectable `Randomness`, so a test can pin every draw. The secret
store is the `Keys` `KeyStore` interface over `IO` (the Keychain capability on iOS).

`verifyImport` is generic over a `ScanSource` (what it needs of `FilterSync`); the network-driven source is
the I/O area's. -/

namespace Winnow
open Keys SwiftJSON
open Tx (BitcoinNetwork)

/-! ## Failures -/

/-- Every failure a wallet operation surfaces, by the Swift error it mirrors. -/
inductive WalletFailure where
  | wallet (e : WalletError)
  | feeBump (e : FeeBumpError)
  /-- The key store's own error, kept whole: a locked or emptied Keychain is described by its status and the
  wallet it names (backend-test `refusalsFlow`, a send and the recovery phrase with the Keychain locked). -/
  | keys (e : KeyStoreError)
  /-- An error of another module, by its case name (`insufficientFunds`, `keyNotFound`, …). -/
  | named (name : String)
  | io (e : IO.Error)
  deriving Inhabited

def WalletFailure.name : WalletFailure → String
  | .wallet e => e.name | .feeBump e => e.name | .keys e => e.name | .named n => n | .io _ => "ioError"

abbrev WM := ExceptT WalletFailure IO

def WM.liftE {ε α} (name : ε → String) (r : Except ε α) : WM α :=
  match r with | .ok a => pure a | .error e => throw (.named (name e))

def WM.wallet {α} (r : Except WalletError α) : WM α :=
  match r with | .ok a => pure a | .error e => throw (.wallet e)

def WM.io {α} (x : IO α) : WM α := ExceptT.mk do
  try return .ok (← x) catch e => return .error (.io e)

/-- A keyed-store call, its `KeyStoreError` kept whole. -/
def WM.keys {α} (x : ExceptT KeyStoreError IO α) : WM α := do
  match ← WM.io x.run with
  | .ok a => pure a
  | .error e => throw (.keys e)

/-! ## Injectable randomness -/

structure Randomness where
  /-- 16 bytes of mnemonic entropy for `create`. -/
  entropy : IO ByteArray
  /-- One draw in `0 ..< 1` for the anti-fee-sniping locktime (`Double.random(in: 0 ..< 1)`). -/
  draw : IO Float
  /-- The change output's position among `n` payments: uniform in `0 ... n`. -/
  changePosition : Nat → IO Nat
  /-- 32 bytes of BIP340 auxiliary randomness per signature. -/
  auxRand : IO ByteArray

def randomUInt64 : IO UInt64 := do
  let b ← IO.getRandomBytes 8
  return (List.range 8).foldl (fun a i => (a <<< 8) ||| b[i]!.toUInt64) 0

def Randomness.system : Randomness where
  entropy := IO.getRandomBytes 16
  draw := do return ((← randomUInt64) >>> 11).toFloat / (2 ^ 53 : Float)
  changePosition n := do return ((← randomUInt64) % (n + 1).toUInt64).toNat
  auxRand := IO.getRandomBytes 32

/-! ## An in-memory key store over a reference -/

/-- `Tests/Support/InMemoryKeyStore.swift` as an `IO` store: IDs compare by canonical equivalence (NFD). -/
def inMemoryKeyStore (ref : IO.Ref InMemorySecrets) : KeyStore IO where
  store secret id := do
    let k := Unicode.nfd id
    if (← ref.get).contains k then throw (.alreadyExists id)
    ref.modify (·.insert k secret)
  load id := do
    match (← ref.get)[Unicode.nfd id]? with
    | some s => pure s
    | none => throw (.notFound id)
  delete id := ref.modify (·.erase (Unicode.nfd id))

/-! ## The wallet -/

structure Wallet where
  id : String
  network : BitcoinNetwork
  descriptor : Descriptor
  /-- Neutered account key at m/86'/coin'/account'. -/
  accountKey : HDKey
  keyStore : KeyStore IO
  storagePath : Option System.FilePath
  random : Randomness
  stateRef : IO.Ref WalletState
  /-- Derived outputs per index (a pure function of the descriptor, kept because derivation is costly). -/
  derivedCache : IO.Ref (Std.HashMap UInt32 (Array Descriptor.DerivedOutput))
  /-- A card's payment scripts by (address keys ‖ tweak, payment index): a pure function of the card, kept for the
  same reason. `none` is an index whose tweak is refused. -/
  cardCache : IO.Ref (Std.HashMap (ByteArray × UInt32) (Option ByteArray))
  /-- A card's shared secret by (scan key ‖ tweak): one multiplication per card, kept for the same reason. -/
  cardSecretCache : IO.Ref (Std.HashMap ByteArray ByteArray)
  /-- Serialises `advanceCursors` (the Swift actor's guarantee): concurrent reservations keep each chain's
  highest cursor instead of the last writer's. -/
  cursorLock : Std.Mutex Unit

/-- A fully signed send whose selection is not yet committed. -/
structure PreparedSend where
  built : BuiltTransaction
  /-- The silent payments with their derived P2TR scripts, in the order given; the review gate binds them
  (only the wallet can derive them: it needs the selected inputs' keys). -/
  resolvedSilentPayments : Array Payment := #[]
  /-- Their codes, encoded, for the history. -/
  silentPaymentAddresses : Array String := #[]
  selected : Array WalletUTXO
  change : Option Payment
  changeIndex : UInt32
  changeOutputIndex : Option UInt32
  fee : Int64
  deriving Inhabited

/-- A replacement whose wallet mutation waits for the broadcaster. -/
structure PreparedFeeBump where
  originalTxid : ByteArray
  built : BuiltTransaction
  selected : Array WalletUTXO
  originalChangeOutputIndex : UInt32
  change : Option Payment
  changeIndex : UInt32
  changeOutputIndex : Option UInt32
  deriving Inhabited

/-- What `verifyImport` needs of `FilterSync`: its frontier before and after, and a scan that hands every
matched block to the callback. -/
structure ScanSource where
  nextScanHeight : IO UInt32
  lastScannedHeight : IO (Option UInt32)
  sync : Array ByteArray → (Net.BlockMatch → WM Unit) → WM Unit

namespace Wallet

def spentCoinHorizon : UInt32 := 100
def maximumStateBytes : Nat := 64 * 1024 * 1024
def incrementalRelayFeeSatPerVByte : Float := 1.0

def coinType (n : BitcoinNetwork) : UInt32 := if n == .mainnet then 0 else 1
def hdNetwork (n : BitcoinNetwork) : HDKey.Network := if n == .mainnet then .mainnet else .testnet
def networkName : BitcoinNetwork → String
  | .mainnet => "mainnet" | .signet => "signet" | .regtest => "regtest"

def walletDerivation : Array Descriptor.Element := #[.multipath #[0, 1], .wildcard false]

/-- The canonical multipath `tr()` descriptor for an account key. -/
def makeDescriptor (accountKey : HDKey) (origin : Descriptor.KeyOrigin) (network : BitcoinNetwork) : Descriptor :=
  { expression := .tr { origin := some origin, base := .extended accountKey.neutered (hdNetwork network),
                        derivation := { elements := walletDerivation } } }

/-- Validates the wallet descriptor shape and returns its key origin. -/
def origin (d : Descriptor) : Except WalletError Descriptor.KeyOrigin := do
  let bad : WalletError := .invalidDescriptor "expected tr([fp/86'/c'/a']xpub/<0;1>/*)"
  let .tr key := d.expression | throw bad
  let some o := key.origin | throw bad
  unless key.derivation.elements == walletDerivation do throw bad
  if let .extended account _ := key.base then
    if account.depth > 253 then
      throw (.invalidDescriptor s!"account key at depth {account.depth} has no room for <0;1>/*")
  return o

def hex8 (n : UInt32) : String :=
  let h := String.ofList (Nat.toDigits 16 n.toNat)
  String.ofList (List.replicate (8 - h.length) '0') ++ h

def make (network : BitcoinNetwork) (descriptor : Descriptor) (accountKey : HDKey) (keyStore : KeyStore IO)
    (storagePath : Option System.FilePath) (random : Randomness) (state : WalletState) : WM Wallet := do
  let o ← WM.wallet (origin descriptor)
  return { id := hex8 o.fingerprint, network, descriptor, accountKey, keyStore, storagePath, random,
           stateRef := ← IO.mkRef state, derivedCache := ← IO.mkRef {}, cardCache := ← IO.mkRef {}, cardSecretCache := ← IO.mkRef {}, cursorLock := ← Std.Mutex.new () }

/-! ### Persistence -/

/-- Write `text` to `path` atomically: a temporary file beside it, then a rename over it. -/
def writeAtomically (path : System.FilePath) (text : String) : IO Unit := do
  let name := path.fileName.getD "wallet.json"
  let tmp := path.withFileName s!".{name}.{hex (← IO.getRandomBytes 6)}.tmp"
  try
    IO.FS.writeFile tmp text
    IO.FS.rename tmp path
  catch e =>
    try IO.FS.removeFile tmp catch _ => pure ()
    throw e

def encodeState (s : WalletState) : WM String :=
  WM.liftE (fun (e : String) => e) s.encode

def persistState (path : Option System.FilePath) (s : WalletState) : WM Unit := do
  let some p := path | return
  let text ← encodeState s
  WM.io (writeAtomically p text)

def persist (w : Wallet) (candidate : WalletState) : WM Unit := persistState w.storagePath candidate

def state (w : Wallet) : IO WalletState := w.stateRef.get

/-! ### Creation / opening -/

/-- Creates a fresh wallet: a new 12-word mnemonic stored in the key store and an empty state scanning
forward from `creationHeight`. A failed write removes the key-store entry again. -/
def create (network : BitcoinNetwork) (keyStore : KeyStore IO) (storagePath : Option System.FilePath := none)
    (entropy : Option ByteArray := none) (creationHeight : UInt32 := 0) (account : UInt32 := 0)
    (random : Randomness := .system) : WM Wallet := do
  let entropy ← match entropy with | some e => pure e | none => WM.io random.entropy
  let mnemonic ← WM.liftE (·.name) (BIP39.mnemonic entropy)
  let master ← WM.liftE (·.name) (HDKey.ofSeed (BIP39.seed mnemonic))
  let ct := coinType network
  let accountKey ← WM.liftE (·.name) (BIP86.accountKey master ct account)
  let o : Descriptor.KeyOrigin := { fingerprint := master.fingerprint, path := #[86, ct, account].map (· + HDKey.hardenedOffset) }
  let descriptor := makeDescriptor accountKey o network
  let state : WalletState := { descriptor := descriptor.serialized, network := networkName network, creationHeight,
                               nextScanHeight := creationHeight }
  let w ← make network descriptor accountKey.neutered keyStore storagePath random state
  WM.keys (keyStore.store (.mnemonic mnemonic) w.id)
  tryCatchThe WalletFailure (persistState storagePath state) fun e => do
    discard <| WM.io (keyStore.delete w.id).run
    throw e
  return w

/-- `create(accountKey:masterFingerprint:…)`: a wallet from the private key at m/86'/coin'/account' and its
master fingerprint, without a root key or recovery words. The key's shape is checked (private, as deep as
the path, ending at its last step); a child key alone cannot prove the claimed ancestry. -/
def createFromAccountKey (accountKey : HDKey) (masterFingerprint : UInt32) (network : BitcoinNetwork)
    (keyStore : KeyStore IO) (storagePath : Option System.FilePath := none) (creationHeight : UInt32 := 0)
    (account : UInt32 := 0) (random : Randomness := .system) : WM Wallet := do
  unless account < HDKey.hardenedOffset do throw (.named "invalidPath")
  let path := #[86, coinType network, account].map (· + HDKey.hardenedOffset)
  unless accountKey.isPrivate && accountKey.depth.toNat == path.size && some accountKey.childIndex == path.back? do
    throw (.wallet .accountKeyMismatch)
  let o : Descriptor.KeyOrigin := { fingerprint := masterFingerprint, path }
  let descriptor := makeDescriptor accountKey o network
  let state : WalletState := { descriptor := descriptor.serialized, network := networkName network, creationHeight,
                               nextScanHeight := creationHeight }
  let w ← make network descriptor accountKey.neutered keyStore storagePath random state
  WM.keys (keyStore.store (.accountKey (accountKey.serialized (hdNetwork network)) masterFingerprint) w.id)
  tryCatchThe WalletFailure (persistState storagePath state) fun e => do
    discard <| WM.io (keyStore.delete w.id).run
    throw e
  return w

/-- Re-opens a wallet from its persisted state (size ceiling measured before reading). -/
def «open» (storagePath : System.FilePath) (keyStore : KeyStore IO) (random : Randomness := .system) : WM Wallet := do
  let size ← WM.io do return (← storagePath.metadata).byteSize
  if size.toNat > maximumStateBytes then throw (.wallet (.storageTooLarge maximumStateBytes))
  let data ← WM.io (IO.FS.readBinFile storagePath)
  if data.size > maximumStateBytes then throw (.wallet (.storageTooLarge maximumStateBytes))
  let some text := String.fromUTF8? data | throw (.named "dataCorrupted")
  let state ← match WalletState.decode text with
    | .ok s => pure s
    | .error e => throw (if e == "unsupportedWalletData" then .wallet .unsupportedWalletData else .named e)
  let some network := BitcoinNetwork.ofString? state.network
    | throw (.wallet (.invalidBundle s!"unknown network {ImportBundle.excerpt state.network}"))
  let descriptor ← WM.liftE (·.name) (Descriptor.parse state.descriptor)
  discard <| WM.wallet (origin descriptor)
  let .tr key := descriptor.expression | throw (.wallet (.invalidDescriptor state.descriptor))
  let .extended accountKey _ := key.base | throw (.wallet (.invalidDescriptor state.descriptor))
  make network descriptor accountKey.neutered keyStore (some storagePath) random state

/-! ### Reading -/

def nextScanHeight (w : Wallet) : IO UInt32 := return (← w.state).nextScanHeight
def nextReceiveIndex (w : Wallet) : IO UInt32 := return (← w.state).nextReceiveIndex
def nextChangeIndex (w : Wallet) : IO UInt32 := return (← w.state).nextChangeIndex
def utxos (w : Wallet) : IO (Array WalletUTXO) := return (← w.state).utxos
def allUtxos (w : Wallet) : IO (Array WalletUTXO) := return (← w.state).allUtxos
def history (w : Wallet) : IO (Array HistoryEntry) := return (← w.state).history
def observedFeeRates (w : Wallet) : IO (Array Float) := return (← w.state).observedFeeRates
def balance (w : Wallet) : IO Int64 := return (← w.utxos).foldl (fun a u => a + u.amount) 0

/-- Coinbase outputs need 100 confirmations at the last scanned height. -/
def isMature (s : WalletState) (u : WalletUTXO) : Bool :=
  if !u.isCoinbase then true
  else
    let tip := if s.nextScanHeight == 0 then 0 else s.nextScanHeight - 1
    tip ≥ u.height && tip - u.height ≥ coinbaseMaturity - 1

def spendableUtxosOf (s : WalletState) : Array WalletUTXO := s.utxos.filter (isMature s)
def spendableUtxos (w : Wallet) : IO (Array WalletUTXO) := return spendableUtxosOf (← w.state)

def pendingTx (p : PendingSend) : Option Transaction := (Transaction.decode p.rawTransaction).toOption
def pendingTxid (p : PendingSend) : Option ByteArray := (pendingTx p).map (·.txid)

/-- Pending sends a same-input fee bump can act on. -/
def feeBumpableTxids (w : Wallet) : IO (Array ByteArray) := do
  let s ← w.state
  return s.pendingSends.filterMap fun p => do
    let _ ← p.changeIndex
    let txid ← pendingTxid p
    let vout ← p.changeOutputIndex
    if s.utxos.any (fun u => u.txid == txid && u.vout == vout) then some txid else none

/-! ### Addresses -/

def derivedAt (w : Wallet) (chain : AddressChain) (index : UInt32) : WM Descriptor.DerivedOutput := do
  let outs ← match (← w.derivedCache.get)[index]? with
    | some outs => pure outs
    | none =>
      let outs ← WM.liftE (·.name) (w.descriptor.derived index w.network)
      w.derivedCache.modify (·.insert index outs)
      pure outs
  let some o := outs[chain.rawValue]? | throw (.named "indexOutOfRange")
  return o

def scriptPubKey (w : Wallet) (chain : AddressChain) (index : UInt32) : WM ByteArray :=
  return (← w.derivedAt chain index).scriptPubKey

def address (w : Wallet) (chain : AddressChain) (index : UInt32) : WM String :=
  return (← w.derivedAt chain index).address

/-- The next unused receive address; advances (and persists) the index, restoring it on failure. -/
def freshReceiveAddress (w : Wallet) : WM String := do
  let s ← w.state
  let a ← w.address .receive s.nextReceiveIndex
  let previous := s.nextReceiveIndex
  w.stateRef.modify fun s => { s with nextReceiveIndex := s.nextReceiveIndex + 1 }
  tryCatchThe WalletFailure (do w.persist (← w.state)) fun e => do
    w.stateRef.modify fun s => { s with nextReceiveIndex := previous }
    throw e
  return a

/-! ### Cards (issue #94, `Keys/SilentPaymentPairing.lean`) -/

/-- The prefix a card's code is written with on this network (`SilentPaymentPairing.hrp`), which is not a
silent payment address's. The wallet's file and its backups hold the wallet's own two keys under it too (as
version 0), and in that form only. -/
def cardHRP (network : BitcoinNetwork) : String := SilentPaymentPairing.hrp (network == .mainnet)

/-- What a screen says to the two keys out of a 0.9.12 card pasted on their own, where an address or a card is
asked for. -/
def cardAddressAloneText : String :=
  "That is the address from inside a Winnow card. On its own it cannot be paid: paste the whole card."

/-- What Send says to a card's code typed as a destination: a card is paid through its person, who counts its
payments, so that each goes to an address of its own. -/
def cardCodeInSendText : String :=
  "That is a Winnow card. Add it under Saved recipients and pay that person, so each payment gets an address of its own."

/-- The wallet's silent payment address, recorded with its first card (`noSilentPaymentAddress` before). -/
def cardAddress (s : WalletState) : WM SilentPaymentAddress := do
  let some code := s.silentPaymentAddress | throw (.named "noSilentPaymentAddress")
  WM.liftE (·.name) (SilentPaymentAddress.parse code)

/-- A card's shared secret, `x·B_scan`: what its person's code carries where an address has the scan key.
Made from public things, so no key is read. -/
def cardSecret (w : Wallet) (address : SilentPaymentAddress) (c : IssuedCard) : WM ByteArray := do
  let cacheKey := address.scanKey ++ c.tweak
  if let some known := (← w.cardSecretCache.get)[cacheKey]? then return known
  let secret ← WM.liftE (·.name) (SilentPaymentPairing.sharedSecretOf address.scanKey c.tweak)
  w.cardSecretCache.modify (·.insert cacheKey secret)
  return secret

/-- The script of payment `i` to a card under one spend key, or `none` for the one index in 2^128 whose tweak
is refused (the payer is refused the same index, so nothing is paid there). -/
def cardScriptFor (w : Wallet) (address : SilentPaymentAddress) (c : IssuedCard) (spendKey : ByteArray) (i : UInt32) :
    WM (Option ByteArray) := do
  let cacheKey := (address.scanKey ++ spendKey ++ c.tweak, i)
  if let some known := (← w.cardCache.get)[cacheKey]? then return known
  let secret ← w.cardSecret address c
  let script ← match SilentPaymentPairing.codeScript { sharedSecret := secret, spendKey, hrp := address.hrp } i with
    | .ok script => pure (some script)
    | .error .invalidTweak => pure none
    | .error e => throw (.named e.name)
  w.cardCache.modify (·.insert cacheKey script)
  return script

/-- Every script payment `i` to a card may have: one for each spend key the card allows
(`IssuedCard.spendKeys`). -/
def cardScripts (w : Wallet) (address : SilentPaymentAddress) (c : IssuedCard) (i : UInt32) : WM (Array ByteArray) := do
  let mut scripts := #[]
  for key in c.spendKeys address.spendKey do
    if let some script ← w.cardScriptFor address c key i then scripts := scripts.push script
  return scripts

/-- The script of payment `i` as the card's person derives it: under the spend key their code carries. -/
def cardScript (w : Wallet) (address : SilentPaymentAddress) (c : IssuedCard) (i : UInt32) : WM (Option ByteArray) :=
  w.cardScriptFor address c (c.spendKey.getD address.spendKey) i

def cards (w : Wallet) : IO (Array IssuedCard) := return (← w.state).cards

/-- A card this wallet issued, as its person holds it: their shared secret and the spend key made for them,
or the wallet's own for a card 0.9.12 issued (`unknownCard` otherwise). Reads no key. -/
def card (w : Wallet) (index : UInt32) : WM CardCode := do
  let s ← w.state
  let some c := s.cards.find? (·.index == index) | throw (.named "unknownCard")
  let address ← cardAddress s
  let secret ← w.cardSecret address c
  return { sharedSecret := secret, spendKey := c.spendKey.getD address.spendKey, hrp := address.hrp }

/-- An ordinary address at which a card's person can be paid by a wallet that does not read cards, an
exchange say: the card's lowest payment not yet seen paid, as their code derives it, with its index. It is
inside the window the wallet watches, so a payment to it is found and is the card's, like one their own
Winnow made; once it is seen paid the answer is the next. A payer that keeps the address and pays it again
reuses it, and is still found. Reads no key. -/
def nextCardAddress (w : Wallet) (index : UInt32) : WM (String × UInt32) := do
  let s ← w.state
  let some c := s.cards.find? (·.index == index) | throw (.named "unknownCard")
  let address ← cardAddress s
  -- past the one index in 2^128 that has no script
  for offset in [0:gapLimit.toNat] do
    let i := c.nextIndex + offset.toUInt32
    if let some script ← w.cardScript address c i then
      let some text := AddressDecoder.address script w.network | throw (.named "invalidAddress")
      return (text, i)
  throw (.named "invalidTweak")

/-- Watched scriptPubKey ↦ where its key is: used indices plus the gap-limit lookahead on both chains of the
descriptor, and the same window of every issued card. -/
def watchMap (w : Wallet) (s : WalletState) : WM (Std.HashMap ByteArray CoinKey) := do
  let mut map : Std.HashMap ByteArray CoinKey := {}
  for chain in [AddressChain.receive, .change] do
    let next := if chain == .receive then s.nextReceiveIndex else s.nextChangeIndex
    for i in [0:(next + gapLimit).toNat] do
      map := map.insert (← w.scriptPubKey chain i.toUInt32) { chain, index := i.toUInt32 }
  unless s.cards.isEmpty do
    let address ← cardAddress s
    for c in s.cards do
      for i in [0:(c.nextIndex + gapLimit).toNat] do
        for script in ← w.cardScripts address c i.toUInt32 do
          map := map.insert script { chain := .receive, index := i.toUInt32, card := some c.index }
  return map

/-- Every watched scriptPubKey (the lookahead window and every known coin's script, spent rows
included). Order carries no meaning (a `Set` in Swift). -/
def watchScripts (w : Wallet) : WM (Array ByteArray) := do
  let s ← w.state
  let mut set : Std.HashSet ByteArray := {}
  for (k, _) in (← w.watchMap s).toList do set := set.insert k
  for u in s.allUtxos do set := set.insert u.scriptPubKey
  return set.toArray

/-! ### Scanning -/

def pruneSpentCoins (s : WalletState) (nextScanHeight : UInt32) : WalletState :=
  if nextScanHeight ≤ spentCoinHorizon then s
  else
    let cutoff := nextScanHeight - spentCoinHorizon
    { s with allUtxos := s.allUtxos.filter fun u => match u.spent with
        | some { height := some h, .. } => !(h < cutoff)
        | _ => true }

/-- Mirrors FilterSync's frontier into the persisted state (mutates, then persists — as Swift).
`scannedThroughHash` is the hash of block `nextScanHeight - 1`; without it the stored hash is cleared,
never left describing another height. (Swift's precondition — 32 bytes and a positive height — is a
trap there; here such a hash is not recorded.) -/
def recordScanHeight (w : Wallet) (nextScanHeight : UInt32) (scannedThroughHash : Option ByteArray := none) : WM Unit := do
  let hash := scannedThroughHash.filter fun h => h.size == 32 && nextScanHeight > 0
  w.stateRef.modify fun s => pruneSpentCoins { s with nextScanHeight, scannedThroughHash := hash } nextScanHeight
  w.persist (← w.state)

/-- Reserves every address below the supplied cursors (neither moves backwards), persisting both before
the live state changes. Cursors must leave room for the gap-limit lookahead (`invalidPath`). -/
def advanceCursors (w : Wallet) (nextReceiveIndex nextChangeIndex : Option UInt32 := none) : WM Unit :=
  w.cursorLock.atomically (m := WM) do
    let s ← w.state
    let candidate := { s with nextReceiveIndex := max s.nextReceiveIndex (nextReceiveIndex.getD 0),
                              nextChangeIndex := max s.nextChangeIndex (nextChangeIndex.getD 0) }
    let maximum := HDKey.hardenedOffset - gapLimit
    unless candidate.nextReceiveIndex ≤ maximum && candidate.nextChangeIndex ≤ maximum do throw (.named "invalidPath")
    if candidate.nextReceiveIndex == s.nextReceiveIndex && candidate.nextChangeIndex == s.nextChangeIndex then return
    w.persist candidate
    w.stateRef.set candidate

/-- The wallet's history entry index for `txid`. -/
def historyIndex (s : WalletState) (txid : ByteArray) : Option Nat := s.history.findIdx? (·.txid == txid)

/-- A replacement chain's ancestor confirming discards every descendant (coins, pending records, history). -/
def reconcileReplacementDescendants (s : WalletState) (txid : ByteArray) : WalletState × Array ByteArray := Id.run do
  let some root := historyIndex s txid | return (s, #[])
  if s.history[root]!.replacedBy.isNone then return (s, #[])
  let mut descendants : Array ByteArray := #[]
  let mut next := s.history[root]!.replacedBy
  let mut fuel := s.history.size + 1
  while fuel > 0 do
    fuel := fuel - 1
    match next with
    | some t =>
      if descendants.contains t then break
      descendants := descendants.push t
      next := (s.history.find? (·.txid == t)).bind (·.replacedBy)
    | none => break
  let history := s.history.modify root fun e => { e with replacedBy := none }
  let s := { s with
    history := history.filter fun e => !descendants.contains e.txid
    allUtxos := s.allUtxos.filter fun u => !descendants.contains u.txid
    pendingSends := s.pendingSends.filter fun p => !((pendingTxid p).map descendants.contains).getD false }
  return (s, descendants)

/-- The pending sends a confirmed transaction beat, as `MultisigStore.dropLosingSpends`: one sharing any input
with it can never confirm. Their pending outputs go, all their reservations are released (`applySpends` then
takes what the winner spent, as it would any live coin), their history rows are marked replaced, and a pending
send of one of those outputs loses with them. Every send undone. -/
def reconcilePendingConflicts (s : WalletState) (tx : Transaction) : WalletState × Array ByteArray := Id.run do
  let txid := tx.txid
  let spends := tx.inputs.map (·.previousOutput)
  let losers := s.pendingSends.filterMap fun p => do
    let candidate ← pendingTx p
    if candidate.txid != txid && candidate.inputs.any (spends.contains ·.previousOutput) then some candidate.txid else none
  -- a send a fork put back in the mempools (`rollBack`: its history row pending again, its reservations kept)
  -- has no pending record to be found by: the coin it holds, spent by another, names it
  let repended := s.allUtxos.filterMap fun u => do
    let m ← u.spent
    if m.height.isNone && m.spentBy != txid && spends.contains u.outpoint
        && s.history.any (fun e => e.txid == m.spentBy && e.height == 0) then some m.spentBy else none
  let mut queue := (losers ++ repended).toList
  let mut dropped : Array ByteArray := #[]
  let mut coins := s.allUtxos
  repeat
    match queue with
    | [] => break
    | loser :: rest =>
      queue := rest
      if dropped.contains loser then continue
      dropped := dropped.push loser
      let neverExisted := fun (u : WalletUTXO) => u.txid == loser && u.height == 0
      queue := queue ++ (coins.filter neverExisted).toList.filterMap fun u =>
        u.spent.bind fun m => if m.height.isNone then some m.spentBy else none
      coins := (coins.filter (!neverExisted ·)).map fun u =>
        if u.spent.any (fun m => m.spentBy == loser && m.height.isNone) then { u with spent := none } else u
  if dropped.isEmpty then return (s, #[])
  return ({ s with
    allUtxos := coins
    pendingSends := s.pendingSends.filter fun p => !((pendingTxid p).map dropped.contains).getD false
    history := s.history.map fun e => if dropped.contains e.txid then { e with replacedBy := some txid } else e }, dropped)

/-- Bitcoin's output-value rules for every transaction of the block. -/
def checkBlockAmounts (b : Net.Block) : Except WalletError Unit := do
  for tx in b.transactions do
    let mut total : Int := 0
    for o in tx.outputs do
      unless o.value ≥ 0 && o.value ≤ bitcoinAmountMaximum do throw .invalidTransactionAmounts
      total := total + o.value.toInt
      unless total ≤ bitcoinAmountMaximum.toInt do throw .invalidTransactionAmounts

def confirmPendingTombstone (s : WalletState) (input : Transaction.Input) (txid : ByteArray) (height : UInt32) : WalletState :=
  match s.allUtxos.findIdx? (fun u => match u.spent with
      | some m => m.height.isNone && u.txid == input.previousOutput.txid && u.vout == input.previousOutput.vout
      | none => false) with
  | some k => { s with allUtxos := s.allUtxos.modify k fun u => { u with spent := some { spentBy := txid, height := some height } } }
  | none => s

/-- Tombstones every input spending one of our live coins; what left, and whether every input was ours. -/
def applySpends (s : WalletState) (tx : Transaction) (txid : ByteArray) (height : UInt32) (effect : MatchEffect) :
    WalletState × MatchEffect × Int64 × Bool := Id.run do
  let mut s := s
  let mut effect := effect
  let mut spent : Int64 := 0
  let mut allOurs := !tx.inputs.isEmpty
  for input in tx.inputs do
    match s.allUtxos.findIdx? (fun u => !u.isSpent && u.txid == input.previousOutput.txid && u.vout == input.previousOutput.vout) with
    | none =>
      s := confirmPendingTombstone s input txid height
      allOurs := false
    | some k =>
      s := { s with allUtxos := s.allUtxos.modify k fun u => { u with spent := some { spentBy := txid, height := some height } } }
      let u := s.allUtxos[k]!
      spent := spent + u.amount
      effect := { effect with spent := effect.spent.push { txid := u.txid, vout := u.vout, spentBy := txid, height := height } }
  return (s, effect, spent, allOurs)

/-- Admits every watched, positive output as a coin (or re-heights a known one) and advances the
gap-limit bookkeeping: the descriptor's cursors, or the cursor of the card the output paid. -/
def applyOutputs (s : WalletState) (tx : Transaction) (txid : ByteArray) (map : Std.HashMap ByteArray CoinKey)
    (height : UInt32) (isCoinbase : Bool) (effect : MatchEffect) : WalletState × MatchEffect × Int64 := Id.run do
  let mut s := s
  let mut effect := effect
  let mut received : Int64 := 0
  for h : vout in [0:tx.outputs.size] do
    let output := tx.outputs[vout]
    if !(output.value > 0) then continue
    let some coinKey := map[output.scriptPubKey]? | continue
    match s.allUtxos.findIdx? (fun u => u.txid == txid && u.vout == vout.toUInt32) with
    | some k =>
      let refound := s.allUtxos[k]!.height == 0 && !s.history.any (·.txid == txid)
      s := { s with allUtxos := s.allUtxos.modify k fun u => { u with height } }
      if refound then
        received := received + output.value
        effect := { effect with received := effect.received.push s.allUtxos[k]! }
    | none =>
      let u : WalletUTXO := { txid := txid, vout := vout.toUInt32, amount := output.value, scriptPubKey := output.scriptPubKey,
                              chain := coinKey.chain, index := coinKey.index, height := height,
                              isCoinbase := isCoinbase, card := coinKey.card }
      s := { s with allUtxos := s.allUtxos.push u }
      received := received + output.value
      effect := { effect with received := effect.received.push u }
      let index := coinKey.index
      match coinKey.card with
      | some card =>
        -- a card's own cursor: its window moves, the descriptor's does not
        s := { s with cards := s.cards.map fun c =>
          if c.index == card && index ≥ c.nextIndex then { c with nextIndex := index + 1 } else c }
      | none =>
        if coinKey.chain == .receive && index ≥ s.nextReceiveIndex then s := { s with nextReceiveIndex := index + 1 }
        if coinKey.chain == .change && index ≥ s.nextChangeIndex then s := { s with nextChangeIndex := index + 1 }
  return (s, effect, received)

/-- Confirms the transaction into history through `HistoryLedger` (a known pending send confirms in place,
anything else is appended), retires its pending record, and samples the feerate when the fee is exact:
only when every input was ours. -/
def recordConfirmedHistory (s : WalletState) (tx : Transaction) (txid : ByteArray) (height : UInt32) (blockHash : ByteArray)
    (received spent : Int64) (feeIsExact : Bool) : WalletState := Id.run do
  let mut s := s
  let fee := HistoryLedger.exactFee spent tx feeIsExact
  if let some fee := fee then
    let vsize := TransactionBuilder.vsize tx
    if vsize > 0 then
      let rate := Float.ofInt fee.toInt / vsize.toFloat
      -- only a rate the stored state reads back (`WalletState.ofJV`): a spend of the wallet's coins made
      -- elsewhere may pay anything, and one sample above the bound would make the file unreadable
      -- (multisig-test's `anOverpayingSpendLeavesAReadableState`)
      if rate.isFinite && rate > 0 && rate ≤ 10_000 then
        let rates := s.observedFeeRates.push rate
        s := { s with observedFeeRates := if rates.size > 20 then rates.eraseIdx! 0 else rates }
  s := { s with history := (HistoryLedger.record s.history tx txid height blockHash received spent fee).1 }
  return { s with pendingSends := s.pendingSends.filter fun p => pendingTxid p != some txid }

def checkWalletTotalInvariant (s : WalletState) : Except WalletError Unit := do
  let mut total : Int := 0
  for c in s.utxos do
    total := total + c.amount.toInt
    unless c.amount > 0 && c.amount ≤ bitcoinAmountMaximum && total ≤ bitcoinAmountMaximum.toInt do
      throw .invalidTransactionAmounts

def isCoinbaseTx (tx : Transaction) : Bool :=
  match tx.inputs[0]? with
  | some i => i.previousOutput.txid == ByteArray.mk (Array.replicate 32 0) && i.previousOutput.vout == 0xFFFF_FFFF
  | none => false

/-- Consumes one matched block as one state transition (validated first, persisted before adopted). -/
def apply (w : Wallet) (m : Net.BlockMatch) : WM MatchEffect := do
  WM.wallet (checkBlockAmounts m.block)
  let s0 ← w.state
  let map ← w.watchMap s0
  let mut s := s0
  let mut effect : MatchEffect := {}
  for tx in m.block.transactions do
    let txid := tx.txid
    let (s1, discarded) := reconcileReplacementDescendants s txid
    s := s1
    effect := { effect with discardedReplacements := effect.discardedReplacements ++ discarded }
    let (s2, lost) := reconcilePendingConflicts s tx
    s := s2
    effect := { effect with discardedReplacements := effect.discardedReplacements ++ lost }
    let coinbase := isCoinbaseTx tx
    let mut spentAmount : Int64 := 0
    let mut allOurs := !coinbase && !tx.inputs.isEmpty
    if !coinbase then
      let (s3, e3, sp, ao) := applySpends s tx txid m.height effect
      s := s3; effect := e3; spentAmount := sp; allOurs := ao
    let (s4, e4, received) := applyOutputs s tx txid map m.height coinbase effect
    s := s4; effect := e4
    let touches := spentAmount > 0 || received > 0 || !lost.isEmpty || s.history.any (·.txid == txid)
    if !touches then continue
    s := recordConfirmedHistory s tx txid m.height m.blockHash received spentAmount allOurs
  WM.wallet (checkWalletTotalInvariant s)
  w.persist s
  w.stateRef.set s
  return effect

/-- Enrich the receipt `txid` with its transaction, without replaying its effects. The receipt is found by the
txid that was asked for, not by the answer's own, so an answer for another transaction is refused
(`paymentDetailsMismatch`) instead of dropped or stored on another receipt; the stored payment is then checked
as `transaction()` checks it, its error whole. backend-test's `oldPaymentFlow` loads receipts this way and
offers one a wrong transaction. -/
def rememberTransaction (w : Wallet) (txid : ByteArray) (tx : Transaction) : WM Unit := do
  let s ← w.state
  let some k := historyIndex s txid | return
  unless tx.txid == txid do throw (.wallet .paymentDetailsMismatch)
  let updated := { s with history := s.history.modify k fun e =>
    { e with rawTransaction := some (tx.serialized false), fundingScripts := FundingSources.fundingScripts tx } }
  match updated.history[k]!.checkedTransaction with
  | .ok _ => pure ()
  | .error (.inl e) => throw (.wallet e)
  | .error (.inr n) => throw (.named n)
  w.persist updated
  w.stateRef.set updated

/-! ### Keys and signing -/

def taprootKey (w : Wallet) (chain : AddressChain) (index : UInt32) (fingerprint : UInt32) (originPath : Array UInt32) :
    WM PSBT.TaprootKey := do
  let key ← WM.liftE (·.name) (do (← w.accountKey.child chain.rawValue.toUInt32).child index)
  return { internalKey := BIP86.xonlyPublicKey key, masterFingerprint := fingerprint,
           path := originPath ++ #[chain.rawValue.toUInt32, index] }

/-- The wallet's secret as keys, loaded for one signing operation: the account private key (a root secret
walked down the descriptor origin, or an account secret at that origin, not derived again), which must be
private and its public half this wallet's account key (`accountKeyMismatch`); and the master key, when the
secret is a phrase or a master key and not an account key alone. -/
def signingKeysFrom (w : Wallet) (secret : WalletSecret) : WM (HDKey × Option HDKey) := do
  let o ← WM.wallet (origin w.descriptor)
  let (resolved, master) ← match secret with
    | .mnemonic words => do
      let master ← WM.liftE (·.name) (HDKey.ofSeed (BIP39.seed words))
      pure (← WM.liftE (·.name) (master.derivedPath o.path), some master)
    | .masterKey xprv => do
      let master ← WM.liftE (·.name) (HDKey.deserialize xprv)
      pure (← WM.liftE (·.name) (master.derivedPath o.path), some master)
    | .accountKey xprv fingerprint => do
      let key ← WM.liftE (·.name) (HDKey.deserialize xprv)
      unless fingerprint == o.fingerprint && key.depth.toNat == o.path.size && o.path.back? == some key.childIndex do
        throw (.wallet .accountKeyMismatch)
      pure (key, none)
  let neutered := resolved.neutered
  unless resolved.isPrivate && neutered.publicKey == w.accountKey.publicKey && neutered.chainCode == w.accountKey.chainCode &&
      neutered.depth == w.accountKey.depth && neutered.parentFingerprint == w.accountKey.parentFingerprint &&
      neutered.childIndex == w.accountKey.childIndex do
    throw (.wallet .accountKeyMismatch)
  return (resolved, master)

/-- `signingKeysFrom` the wallet's secret as the key store holds it: one read of it. -/
def signingKeys (w : Wallet) : WM (HDKey × Option HDKey) := do
  w.signingKeysFrom (← WM.keys (w.keyStore.load w.id))

/-- The account private key, loaded for one signing operation (`signingKeys`). -/
def accountPrivateKey (w : Wallet) : WM HDKey := return (← w.signingKeys).1

/-- The account private key, checked against this wallet's descriptor, for signing as a multisig signer
(`multisigSigningKey()`): the account xpub is the signer key the wallet shares, so one key signs whether
the wallet holds a seed, a master key or only its account key. -/
def multisigSigningKey (w : Wallet) : WM HDKey := w.accountPrivateKey

/-- BIP86 key-path secret below the account key already checked for this wallet. -/
def tweakedPrivateKey (_w : Wallet) (chain : AddressChain) (index : UInt32) (account : HDKey) : WM ByteArray := do
  let key ← WM.liftE (·.name) (do (← account.child chain.rawValue.toUInt32).child index)
  let some secret := key.privateKey | throw (.wallet (.invalidDescriptor "neutered key in signing path"))
  WM.liftE (·.name) (BIP86.tweakedPrivateKey secret)

/-- The scan and spend private keys of the wallet's silent payment address (BIP352's account 0), which cards
are issued from and their coins spent with. They are below the master key: a wallet that holds only its
account key has none (`cardsNeedThePhrase`). Once the state records the address, the keys must be its own
(`accountKeyMismatch`). -/
def cardSecrets (w : Wallet) (master : Option HDKey) : WM (ByteArray × ByteArray) := do
  let some master := master | throw (.named "cardsNeedThePhrase")
  let (scan, spend) ← WM.liftE (·.name) (SilentPaymentPairing.keys master (coinType w.network))
  let s ← w.state
  if s.silentPaymentAddress.isSome then
    -- by its keys: the text's prefix is the card's own, and says nothing of whose address it is
    let recorded ← cardAddress s
    let derived ← WM.liftE (·.name) (SilentPaymentPairing.address scan spend (cardHRP w.network))
    unless derived.scanKey == recorded.scanKey && derived.spendKey == recorded.spendKey do
      throw (.wallet .accountKeyMismatch)
  return (scan, spend)

/-- The key-store item a restoring wallet keeps the scan private key of its cards in while it searches for
them (`beginCardRestore`): beside the wallet's secret and apart from it. A store may ask for the person before
it gives up the secret (the app's Keychain does), and the search goes on in sync passes, in the background
too, with nobody there to ask. The scan key finds the payments made to this wallet's cards; it signs for
nothing, and the item is removed when the search ends (`endCardRestore`). -/
def cardSearchKeyID (walletID : String) : String := "card-search." ++ walletID

/-- Removes the search key, if one is kept. Never an error. -/
def forgetCardSearchKey (w : Wallet) : IO Unit := do
  try discard (w.keyStore.delete (cardSearchKeyID w.id)).run catch _ => pure ()

/-- Keeps `scan` for the search, in place of one an earlier restore left. Whether it was kept: a store that
keeps no such items (`KeyStore.storeBytes`'s default) keeps none, and the search then reads the wallet's
secret, as it did before there was a search key. -/
def keepCardSearchKey (w : Wallet) (scan : ByteArray) : IO Bool := do
  w.forgetCardSearchKey
  try
    match ← (w.keyStore.storeBytes scan (cardSearchKeyID w.id)).run with
    | .ok () => return true
    | .error _ => return false
  catch _ => return false

/-- What `restoreCards` makes cards from: the scan private key, the spend public key, and the wallet's address
as its file records it. They come from the search key and the recorded address when a restore kept the one,
the file has the other and both are the same scan key, so that no secret is read; otherwise from the wallet's
secret (`cardSecrets`), which also checks them against a recorded address. -/
def cardSearchKeys (w : Wallet) : WM (ByteArray × ByteArray × String) := do
  let s ← w.state
  if let some text := s.silentPaymentAddress then
    let recorded ← cardAddress s
    let kept ← WM.io do
      try
        match ← (w.keyStore.loadBytes (cardSearchKeyID w.id)).run with
        | .ok found => pure found
        | .error _ => pure none
      catch _ => pure none
    if let some scan := kept then
      if (publicKeyOf scan).toOption == some recorded.scanKey then return (scan, recorded.spendKey, text)
  let (scan, spend) ← w.cardSecrets (← w.signingKeys).2
  let address ← WM.liftE (·.name) (SilentPaymentPairing.address scan spend (cardHRP w.network))
  return (scan, address.spendKey, ← WM.liftE (·.name) address.encoded)

/-- The secret that signs a coin's key path: BIP86 below the account key, or, for a card's coin, the silent
payment spend key (`cardKeys`: the scan and spend private keys, loaded once for the transaction) plus the
card's label, when the coin was paid to the card's own spend key, plus the payment's tweak. Which of the
card's spend keys the coin was paid to is read off the coin's script; the label and the tweak are derived
here from the card and the payment index, and none is ever read from a file. -/
def spendSecret (w : Wallet) (u : WalletUTXO) (account : HDKey) (cardKeys : Option (ByteArray × ByteArray)) : WM ByteArray := do
  let some index := u.card | return ← w.tweakedPrivateKey u.chain u.index account
  let s ← w.state
  let some card := s.cards.find? (·.index == index) | throw (.named "unknownCard")
  let some (scan, spend) := cardKeys | throw (.named "cardsNeedThePhrase")
  let address ← cardAddress s
  let secret ← w.cardSecret address card
  for key in card.spendKeys address.spendKey do
    let code : CardCode := { sharedSecret := secret, spendKey := key, hrp := address.hrp }
    if (SilentPaymentPairing.codeScript code u.index).toOption == some u.scriptPubKey then
      let label ← if card.spendKey == some key
        then some <$> WM.liftE (·.name) (SilentPaymentPairing.labelFor scan card.index)
        else pure none
      return ← WM.liftE (·.name) (SilentPaymentPairing.codeSpendSecret spend label code u.index)
  throw (.named "cardScriptMismatch")

/-- The scan and spend keys for a transaction's inputs, when one of them is a card's coin. -/
def cardKeysFor (w : Wallet) (selected : Array WalletUTXO) (master : Option HDKey) :
    WM (Option (ByteArray × ByteArray)) := do
  if selected.any (·.card.isSome) then return some (← w.cardSecrets master) else return none

/-- Issues the next card: a code for one person, which is the shared secret their tweak makes and a spend key
labelled for them, the tweak and the label hashes of the scan private key and the card's index. The card is
recorded, with the wallet's two keys, before it is answered, so no code leaves the wallet that the wallet does
not watch. Card indices are never reused. -/
def issueCard (w : Wallet) : WM (UInt32 × CardCode) :=
  w.cursorLock.atomically (m := WM) do
    let s ← w.state
    unless s.cards.size < maximumCards do throw (.named "tooManyCards")
    let index : UInt32 := s.cards.foldl (fun next c => max next (c.index + 1)) 0
    let (scan, spend) ← w.cardSecrets (← w.signingKeys).2
    let address ← WM.liftE (·.name) (SilentPaymentPairing.address scan spend (cardHRP w.network))
    let tweak ← WM.liftE (·.name) (SilentPaymentPairing.tweakFor scan index)
    let code ← WM.liftE (·.name) (SilentPaymentPairing.codeFor scan spend (cardHRP w.network) index)
    let keys ← WM.liftE (·.name) address.encoded
    let candidate := { s with cards := s.cards.push { index, tweak, spendKey := some code.spendKey },
                              silentPaymentAddress := some keys }
    w.persist candidate
    w.stateRef.set candidate
    return (index, code)

/-- How many cards past the last one paid a wallet rebuilt from its phrase looks for. -/
def cardLookahead : UInt32 := 20

/-- How many cards a restoring wallet wants recorded: `lookahead` past the last one that has been paid. -/
def cardsWanted (s : WalletState) (lookahead : UInt32 := cardLookahead) : Nat :=
  let paid (c : IssuedCard) : Bool := c.nextIndex > 0 || s.allUtxos.any (·.card == some c.index)
  let afterLastPaid : UInt32 := s.cards.foldl (fun next c => if paid c then max next (c.index + 1) else next) 0
  min (afterLastPaid.toNat + lookahead.toNat) maximumCards

/-- Whether `restoreCards` would record another card. Read from the wallet's file alone: no key is loaded
to answer it. -/
def wantsMoreCards (w : Wallet) (lookahead : UInt32 := cardLookahead) : IO Bool := do
  let s ← w.state
  return (List.range (cardsWanted s lookahead)).any fun index =>
    !s.cards.any (·.index == index.toUInt32) && s.cards.size < maximumCards

/-- For a wallet rebuilt from its phrase, which does not know what it issued: records every card up to
`lookahead` past the last one that has been paid (or the first `lookahead`), so a scan back finds their
payments. Whether it added any: the caller scans, and calls again until it adds none. The cards stay
recorded, paid or not, so an index that may have been handed out is never issued to someone else. -/
def restoreCards (w : Wallet) (lookahead : UInt32 := cardLookahead)
    (keys : Option (ByteArray × ByteArray × String) := none) : WM Bool :=
  w.cursorLock.atomically (m := WM) do
    let s ← w.state
    let wanted := cardsWanted s lookahead
    -- `keys`: the scan private key, the spend public key and the address, from a caller that holds the
    -- wallet's secret already (`beginCardRestore`); otherwise the search key, or failing that the secret
    let (scan, spendKey, code) ← match keys with
      | some held => pure held
      | none => w.cardSearchKeys
    let mut cards := s.cards
    for index in [0:wanted] do
      if cards.any (·.index == index.toUInt32) then continue
      if cards.size ≥ maximumCards then break
      -- which form the card was handed out in is not known here, so its payments are looked for in both
      let own ← WM.liftE (·.name) (SilentPaymentPairing.codeForKeys scan spendKey (cardHRP w.network) index.toUInt32)
      cards := cards.push { index := index.toUInt32, spendKey := some own.spendKey, plainToo := true,
                            tweak := ← WM.liftE (·.name) (SilentPaymentPairing.tweakFor scan index.toUInt32) }
    if cards.size == s.cards.size then return false
    let candidate := { s with cards, silentPaymentAddress := some code }
    w.persist candidate
    w.stateRef.set candidate
    return true

/-- Where an unfinished search for cards starts, for a wallet restored from a backup (`beginCardRestore`). -/
def cardRestoreFrom (w : Wallet) : IO (Option UInt32) := return (← w.state).cardRestoreFrom

/-- For a wallet just restored from a backup. Cards made after the backup are not in it, and the wallet
would neither watch for their payments nor keep their indices from the next person. So it records the
cards it could have made (`restoreCards`), before the scan forward from the backup's height, and marks the
search unfinished from that height: a card made after the backup is paid after it. A wallet that holds
only its account key, or no key at all, cannot derive a card, and is left as it is. The secret is read
here, where the person restoring is present; the rounds that follow in sync passes read the search key kept
here instead (`cardSearchKeyID`). Whether the search began. -/
def beginCardRestore (w : Wallet) (secret : Option WalletSecret := none) : WM Bool := do
  let master ← match secret with
    -- the secret the restore has in hand, the one it just stored: the key store is not asked for it again
    | some held => pure (← w.signingKeysFrom held).2
    | none =>
      -- a backup without a secret restores a wallet that only watches
      match ← WM.io (w.keyStore.load w.id).run with
      | .error (.notFound _) => return false
      | _ => pure ()
      pure (← w.signingKeys).2
  if master.isNone then return false
  -- the search goes on after this without the secret: what it needs of it is kept apart, until it ends
  let (scan, spend) ← w.cardSecrets master
  let address ← WM.liftE (·.name) (SilentPaymentPairing.address scan spend (cardHRP w.network))
  discard <| WM.io (w.keepCardSearchKey scan)
  discard <| w.restoreCards (keys := some (scan, address.spendKey, ← WM.liftE (·.name) address.encoded))
  w.cursorLock.atomically (m := WM) do
    let s ← w.state
    let candidate := { s with cardRestoreFrom := some s.nextScanHeight }
    w.persist candidate
    w.stateRef.set candidate
  return true

/-- For a search that has no search key: one begun before there was such a thing, or under a key store that
kept none then. Called where the person is present and the secret can be read; keeps the scan private key so
that the rounds in sync passes go on without it. Whether it kept one. A search that has its key, or no search
under way, reads nothing. -/
def keepCardSearchKeyIfWaiting (w : Wallet) : WM Bool := do
  let s ← w.state
  if s.cardRestoreFrom.isNone then return false
  if s.silentPaymentAddress.isSome then
    let recorded ← cardAddress s
    match ← WM.io (do try (w.keyStore.loadBytes (cardSearchKeyID w.id)).run catch _ => pure (.ok none)) with
    | .ok (some scan) => if (publicKeyOf scan).toOption == some recorded.scanKey then return false
    | _ => pure ()
  let (scan, _) ← w.cardSecrets (← w.signingKeys).2
  WM.io (w.keepCardSearchKey scan)

/-- The search for cards is over: a round of `restoreCards` and a scan of its scripts added nothing. -/
def endCardRestore (w : Wallet) : WM Unit :=
  w.cursorLock.atomically (m := WM) do
    let s ← w.state
    if s.cardRestoreFrom.isNone then return
    let candidate := { s with cardRestoreFrom := none }
    w.persist candidate
    w.stateRef.set candidate
    WM.io w.forgetCardSearchKey

/-- PSBTv2 metadata, a key-path signature per input, finalize, extract. A card's coin carries no BIP371
origin: its key is not a BIP32 child of the account key. -/
def sign (w : Wallet) (tx : Transaction) (selected : Array WalletUTXO) (changeIndex : Option UInt32)
    (changeOutputIndex : Option Nat) : WM (PSBT × Transaction) := do
  let o ← WM.wallet (origin w.descriptor)
  let inputInfo ← selected.mapM fun u => do
    let key ← if u.card.isSome then pure none else some <$> w.taprootKey u.chain u.index o.fingerprint o.path
    return ({ spentOutput := u.spentOutput, key } : PSBT.InputInfo)
  let mut outputInfo : Array PSBT.OutputInfo := #[]
  for i in [0:tx.outputs.size] do
    if let some ci := changeIndex then
      if changeOutputIndex == some i then
        let k ← w.taprootKey .change ci o.fingerprint o.path
        outputInfo := outputInfo.push { key := some k }
        continue
    outputInfo := outputInfo.push {}
  let mut psbt ← WM.liftE (·.name) (PSBT.create tx inputInfo outputInfo)
  let (signingAccount, master) ← w.signingKeys
  let cardKeys ← w.cardKeysFor selected master
  for h : k in [0:selected.size] do
    let u := selected[k]
    let secret ← w.spendSecret u signingAccount cardKeys
    let aux ← WM.io w.random.auxRand
    psbt ← WM.liftE (·.name) (psbt.signKeyPath k secret aux)
  psbt ← WM.liftE (·.name) psbt.finalize
  let signed ← WM.liftE (·.name) psbt.extractedTransaction
  return (psbt, signed)

/-- The anti-fee-sniping locktime, drawing a second value only when the first takes the lookback branch. -/
def locktime (tip : UInt32) (draw : IO Float) : WM UInt32 := do
  let first ← WM.io draw
  if !(TransactionBuilder.draw first < 0.1) then return tip
  let second ← WM.io draw
  return TransactionBuilder.antiFeeSnipingLocktime tip first second

/-! ### Sending -/

/-- `SilentPayment(amount:address:network:)`: the code must carry the network's HRP (`sp` on mainnet,
`tsp` on the test networks). -/
def _root_.Winnow.Keys.SilentPayment.ofCode (amount : Int64) (code : String) (network : Tx.BitcoinNetwork) :
    Except SilentPaymentAddressError SilentPayment := do
  return { amount, address := ← SilentPaymentAddress.decode code (some (SilentPayment.hrp (network == .mainnet))) }

/-- The P2TR scripts of a send's silent payments, in order (`resolveSilentPayments`): BIP352 commits them to
the selected inputs, so this runs after coin selection, with the inputs' key-path secrets (every coin the
wallet spends is a P2TR key path, BIP86's or a card's, the case where all inputs count). -/
def resolveSilentPayments (w : Wallet) (silentPayments : Array SilentPayment) (selected : Array WalletUTXO) :
    WM (Array Payment) := do
  if silentPayments.isEmpty then return #[]
  let (account, master) ← w.signingKeys
  let cardKeys ← w.cardKeysFor selected master
  let inputs ← selected.toList.mapM fun u => do
    return ({ txid := u.txid, vout := u.vout, prevoutScriptPubKey := u.scriptPubKey,
              privateKey := ← w.spendSecret u account cardKeys } : SilentPaymentSending.Input)
  let scripts ← WM.liftE (·.name) (SilentPaymentSending.outputScripts inputs (silentPayments.toList.map (·.address)))
  return (silentPayments.zip scripts.toArray).map fun (p, script) => { amount := p.amount, scriptPubKey := script }

/-- Builds, signs and finalizes a send (mutation-free); change goes to the next unused internal address.
Silent payments are sized with a P2TR placeholder, and their scripts derived once coin selection has fixed
the inputs. -/
def buildSend (w : Wallet) (payments : Array Payment) (feeRateSatPerVByte : Float) (chainTip : UInt32)
    (draw : Option (IO Float) := none) (silentPayments : Array SilentPayment := #[]) : WM PreparedSend := do
  if payments.isEmpty && silentPayments.isEmpty then throw (.wallet .noPayments)
  let s ← w.state
  let changeIndex := s.nextChangeIndex
  let changeScript ← w.scriptPubKey .change changeIndex
  let sizing := payments ++ silentPayments.map fun p => { amount := p.amount, scriptPubKey := SilentPayment.sizingScriptPubKey }
  let selection ← WM.liftE (·.name) (CoinSelection.select (spendableUtxosOf s) sizing changeScript feeRateSatPerVByte)
  let resolved ← w.resolveSilentPayments silentPayments selection.selected
  let all := payments ++ resolved
  let change : Option Payment := selection.changeAmount.map fun a => { amount := a, scriptPubKey := changeScript }
  let lt ← locktime chainTip (draw.getD w.random.draw)
  let position ← match change with
    | some _ => some <$> WM.io (w.random.changePosition all.size)
    | none => pure none
  let tx ← WM.liftE (·.name) (TransactionBuilder.build (selection.selected.map (·.outpoint)) all change
    (changePosition := position.map Int.ofNat) (locktime := lt))
  let changeOutputIndex := change.bind fun c => tx.outputs.findIdx? fun o => o.scriptPubKey == c.scriptPubKey && o.value == c.amount
  let (psbt, signed) ← w.sign tx selection.selected (changeOutputIndex.map fun _ => changeIndex) changeOutputIndex
  WM.wallet (checkStandardSize signed)
  let codes ← silentPayments.mapM fun p => WM.liftE (·.name) p.address.encoded
  return { built := { psbt, transaction := signed, fee := selection.fee, changeAmount := selection.changeAmount },
           resolvedSilentPayments := resolved, silentPaymentAddresses := codes,
           selected := selection.selected, change, changeIndex,
           changeOutputIndex := changeOutputIndex.map (·.toUInt32), fee := selection.fee }

/-- The send's positive outputs by the watch map: change vouts, and every unwatched output as a recipient
(outputs to the wallet's own receive addresses are neither). -/
def classifyOutputs (w : Wallet) (s : WalletState) (tx : Transaction) : WM HistoryEntry.Outputs := do
  let map ← w.watchMap s
  return HistoryLedger.classifyOutputs tx fun script => map[script]?.map (·.chain)

def tombstonePending (selected : Array WalletUTXO) (txid : ByteArray) (u : WalletUTXO) : WalletUTXO :=
  if selected.any (fun c => c.outpoint == u.outpoint) then { u with spent := some { spentBy := txid, height := none } } else u

/-- Commits a broadcast send: inputs tombstoned (no height), change pending at height 0. -/
def commit (w : Wallet) (prepared : PreparedSend) : WM Unit := do
  let signed := prepared.built.transaction
  let txid := signed.txid
  let s ← w.state
  let mut updated := { s with allUtxos := s.allUtxos.map (tombstonePending prepared.selected txid) }
  if let some change := prepared.change then
    let some vout := prepared.changeOutputIndex | throw (.wallet .changeOutputMissing)
    let some o := signed.outputs[vout.toNat]? | throw (.wallet .changeOutputMissing)
    unless o.scriptPubKey == change.scriptPubKey && o.value == change.amount do throw (.wallet .changeOutputMissing)
    updated := { updated with
      allUtxos := updated.allUtxos.push { txid := txid, vout := vout, amount := change.amount, scriptPubKey := change.scriptPubKey,
                                          chain := .change, index := prepared.changeIndex, height := 0 }
      nextChangeIndex := updated.nextChangeIndex + 1 }
  let outputs := (← w.classifyOutputs updated signed).annotateSilentPayments
    (prepared.resolvedSilentPayments.map fun p => (p.amount, p.scriptPubKey)) prepared.silentPaymentAddresses
  updated := { updated with
    history := updated.history.push {
      txid := txid, height := 0, received := (prepared.change.map (·.amount)).getD 0,
      spent := prepared.selected.foldl (fun a u => a + u.amount) 0, fee := some prepared.fee,
      rawTransaction := some (signed.serialized false), fundingScripts := FundingSources.fundingScripts signed,
      outputs := some outputs }
    pendingSends := updated.pendingSends.push {
      rawTransaction := signed.serialized true, selected := prepared.selected,
      changeIndex := if prepared.change.isNone then none else some prepared.changeIndex,
      changeOutputIndex := prepared.changeOutputIndex, fee := prepared.fee } }
  w.persist updated
  w.stateRef.set updated

/-! ### Fee bumping -/

structure FeeBumpCandidate where
  pending : PendingSend
  originalTxid : ByteArray
  transaction : Transaction
  fee : Int64
  change : Option Payment
  changeIndex : UInt32
  originalChangeOutputIndex : UInt32
  changeOutputIndex : Option UInt32
  currentFeeRate : Float
  replacementFeeRate : Float

def pendingFeeRate (w : Wallet) (txid : ByteArray) : WM Float := do
  let s ← w.state
  let some p := s.pendingSends.find? (pendingTxid · == some txid) | throw (.feeBump .transactionNotPending)
  let some tx := pendingTx p | throw (.feeBump .transactionNotPending)
  let vsize := TransactionBuilder.vsize tx
  if vsize == 0 then throw (.feeBump .transactionNotPending)
  return Float.ofInt p.fee.toInt / vsize.toFloat

def bumpablePendingSend (s : WalletState) (txid : ByteArray) (rate : Float) :
    Except FeeBumpError (PendingSend × Transaction × UInt32 × UInt32) := do
  let found := s.pendingSends.find? (pendingTxid · == some txid)
  let r : Option (PendingSend × Transaction × UInt32 × UInt32) := do
    let p ← found
    let original ← pendingTx p
    let ci ← p.changeIndex
    let coi ← p.changeOutputIndex
    if coi.toNat < original.outputs.size then some (p, original, ci, coi) else none
  let some (pending, original, changeIndex, coi) := r
    | throw (if found.isSome then .noChangeOutput else .transactionNotPending)
  unless s.utxos.any (fun u => u.txid == txid && u.vout == coi) do throw .changeAlreadySpent
  let oldVSize := TransactionBuilder.vsize original
  if oldVSize == 0 then throw .transactionNotPending
  let currentRate := Float.ofInt pending.fee.toInt / oldVSize.toFloat
  unless rate > currentRate do throw (.feeRateNotHigher currentRate rate)
  return (pending, original, changeIndex, coi)

/-- `Int64((x).rounded(.up))`. -/
def ceilI64 (x : Float) : Int64 := Int64.ofInt (x.ceil.toInt64.toInt)

def feeBumpCandidate (s : WalletState) (txid : ByteArray) (rate : Float) : WM FeeBumpCandidate := do
  unless rate.isFinite && rate > 0 && rate ≤ 10_000 do throw (.feeBump (.invalidFeeRate rate))
  let (pending, original, changeIndex, coi) ← match bumpablePendingSend s txid rate with
    | .ok r => pure r
    | .error e => throw (.feeBump e)
  let currentRate := Float.ofInt pending.fee.toInt / (TransactionBuilder.vsize original).toFloat
  let changeOutput := original.outputs[coi.toNat]!
  let mut payments : Array Payment := #[]
  for h : i in [0:original.outputs.size] do
    if i != coi.toNat then
      let o := original.outputs[i]
      payments := payments.push { amount := o.value, scriptPubKey := o.scriptPubKey }
  let inputTotal := pending.selected.foldl (fun a u => a + u.amount) (0 : Int64)
  let paymentTotal := payments.foldl (fun a p => a + p.amount) (0 : Int64)
  let maximumFee := inputTotal - paymentTotal
  let requiredFee (vsize : Int) : Int64 :=
    let requested := ceilI64 (Float.ofInt vsize * rate)
    let incremental := ceilI64 (Float.ofInt vsize * incrementalRelayFeeSatPerVByte)
    max requested (pending.fee + incremental)
  let paymentOutputs : Array Transaction.Output := payments.map fun p => { value := p.amount, scriptPubKey := p.scriptPubKey }
  let withChangeVSize := TransactionBuilder.signedVSize pending.selected.size (paymentOutputs.push changeOutput)
  let feeWithChange := requiredFee withChangeVSize
  let candidateChange := inputTotal - paymentTotal - feeWithChange
  let dust := CoinSelection.dustThreshold changeOutput.scriptPubKey
  let inputs := original.inputs.map (·.previousOutput)
  let (transaction, fee, change, replacementIndex) ←
    if candidateChange.toInt ≥ dust then do
      let change : Payment := { amount := candidateChange, scriptPubKey := changeOutput.scriptPubKey }
      let tx ← WM.liftE (·.name) (TransactionBuilder.build inputs payments (some change) (changePosition := some (Int.ofNat coi.toNat))
        (sequence := TransactionBuilder.defaultSequence) (locktime := original.locktime))
      pure (tx, feeWithChange, some change, some coi)
    else do
      let noChangeVSize := TransactionBuilder.signedVSize pending.selected.size paymentOutputs
      let minimum := requiredFee noChangeVSize
      unless maximumFee ≥ minimum do throw (.feeBump (.insufficientChange minimum maximumFee))
      let tx ← WM.liftE (·.name) (TransactionBuilder.build inputs payments none
        (sequence := TransactionBuilder.defaultSequence) (locktime := original.locktime))
      pure (tx, maximumFee, none, none)
  let replacementVSize := TransactionBuilder.signedVSize pending.selected.size transaction.outputs
  let actualRate := Float.ofInt fee.toInt / Float.ofInt replacementVSize
  unless fee > pending.fee && actualRate > currentRate do
    throw (.feeBump (.insufficientChange (pending.fee + 1) maximumFee))
  return { pending, originalTxid := txid, transaction, fee, change, changeIndex, originalChangeOutputIndex := coi,
           changeOutputIndex := replacementIndex, currentFeeRate := currentRate, replacementFeeRate := actualRate }

/-- The replacement's economics, without keys or mutation. -/
def previewFeeBump (w : Wallet) (txid : ByteArray) (rate : Float) : WM FeeBumpPreview := do
  let c ← feeBumpCandidate (← w.state) txid rate
  return { originalTxid := txid, currentFeeRateSatPerVByte := c.currentFeeRate, feeRateSatPerVByte := c.replacementFeeRate,
           fee := c.fee, changeAmount := c.change.map (·.amount), replacementTransaction := c.transaction }

/-- Rebuilds and signs the same-input replacement (mutation-free). -/
def buildFeeBump (w : Wallet) (txid : ByteArray) (rate : Float) : WM PreparedFeeBump := do
  let c ← feeBumpCandidate (← w.state) txid rate
  let (psbt, signed) ← w.sign c.transaction c.pending.selected (c.change.map fun _ => c.changeIndex)
    (c.changeOutputIndex.map (·.toNat))
  WM.wallet (checkStandardSize signed)
  return { originalTxid := txid, built := { psbt, transaction := signed, fee := c.fee, changeAmount := c.change.map (·.amount) },
           selected := c.pending.selected, originalChangeOutputIndex := c.originalChangeOutputIndex, change := c.change,
           changeIndex := c.changeIndex, changeOutputIndex := c.changeOutputIndex }

/-- Applies a broadcast replacement: the original row becomes replaced and its change is swapped. -/
def commitFeeBump (w : Wallet) (prepared : PreparedFeeBump) : WM Unit := do
  let s ← w.state
  let some pendingIndex := s.pendingSends.findIdx? (pendingTxid · == some prepared.originalTxid)
    | throw (.feeBump .transactionNotPending)
  let some historyIdx := s.history.findIdx? (fun e => e.txid == prepared.originalTxid && e.height == 0 && e.replacedBy.isNone)
    | throw (.feeBump .transactionNotPending)
  let signed := prepared.built.transaction
  let txid := signed.txid
  -- the replacement spends the original's coins: their reservations are its own from here, so that when it
  -- loses to another spend of one of them (`reconcilePendingConflicts` releases by the loser's txid) the others
  -- come back, and do not stay reserved by a transaction no pending send names any more
  let reservedByOriginal (u : WalletUTXO) : Bool :=
    u.spent.any fun m => m.spentBy == prepared.originalTxid && m.height.isNone
  let withoutOldChange := s.allUtxos.filter fun u =>
    !(u.txid == prepared.originalTxid && u.vout == prepared.originalChangeOutputIndex)
  let taken : Array WalletUTXO := withoutOldChange.map fun u =>
    if reservedByOriginal u then { u with spent := some ⟨txid, none⟩ } else u
  let mut updated := { s with allUtxos := taken }
  if let some change := prepared.change then
    let some vout := prepared.changeOutputIndex | throw (.wallet .changeOutputMissing)
    let some o := signed.outputs[vout.toNat]? | throw (.wallet .changeOutputMissing)
    unless o.scriptPubKey == change.scriptPubKey && o.value == change.amount do throw (.wallet .changeOutputMissing)
    updated := { updated with allUtxos := updated.allUtxos.push {
      txid := txid, vout := vout, amount := change.amount,
      scriptPubKey := change.scriptPubKey, chain := .change, index := prepared.changeIndex, height := 0 } }
  updated := { updated with history := updated.history.modify historyIdx fun e => { e with replacedBy := some txid } }
  let mut outputs ← w.classifyOutputs updated signed
  if let some previous := updated.history[historyIdx]!.outputs then outputs := outputs.inheritSilentPayments previous
  updated := { updated with
    history := updated.history.push {
      txid := txid, height := 0, received := (prepared.change.map (·.amount)).getD 0,
      spent := prepared.selected.foldl (fun a u => a + u.amount) 0, fee := some prepared.built.fee,
      rawTransaction := some (signed.serialized false), fundingScripts := FundingSources.fundingScripts signed,
      outputs := some outputs }
    pendingSends := (updated.pendingSends.eraseIdx! pendingIndex).push {
      rawTransaction := signed.serialized true,
      selected := prepared.selected, changeIndex := if prepared.change.isNone then none else some prepared.changeIndex,
      changeOutputIndex := prepared.changeOutputIndex, fee := prepared.built.fee } }
  w.persist updated
  w.stateRef.set updated

/-! ### Export -/

/-- Live wallet → import bundle (watch-only unless `includeMnemonic`), payments no block has taken
included: unconfirmed coins among the UTXOs, and each pending send with the coins it reserves. -/
def exportBundle (w : Wallet) (includeMnemonic : Bool := false) : WM ImportBundle := do
  let s ← w.state
  let lastKnownHeight := if s.nextScanHeight == 0 then 0 else s.nextScanHeight - 1
  let mnemonic ← if includeMnemonic then do
      match ← WM.io (w.keyStore.load w.id).run with
      | .ok (.mnemonic words) => pure (some words)
      | .ok (.masterKey _) | .ok (.accountKey ..) => throw (.wallet .mnemonicUnavailable)
      | .error (.notFound _) => throw (.wallet .mnemonicUnavailable)
      | .error e => throw (.keys e)
    else pure none
  return ImportBundle.«export» w.descriptor.serialized (networkName w.network) lastKnownHeight s.utxos s.history
    s.nextReceiveIndex s.nextChangeIndex mnemonic s.scannedThroughHash s.pendingSends s.cards s.silentPaymentAddress

/-! ### Rollback -/

/-- The re-pended sends (`HistoryLedger.rewind`) that still stand on this side of the fork: every coin one spent
is confirmed at or below it, or is the output of another that stands. One that spent a coin the fork took (a
payment received above it, which this chain may never confirm) is pending on a coin nobody holds: its outputs
are no coins of the wallet's until a block has it again (multisig-test's `aReorgedSendOfAFallenCoin`). -/
def standingRepended (forkHeight : UInt32) (coins : Array WalletUTXO) (repended : Array ByteArray) :
    Array ByteArray := Id.run do
  let mut standing := repended
  for _ in [0:repended.size] do
    let next := standing.filter fun t => coins.all fun c =>
      !c.spent.any (·.spentBy == t) || (c.height != 0 && c.height ≤ forkHeight) || standing.contains c.txid
    if next.size == standing.size then break
    standing := next
  return standing

/-- The coin rows a fork takes away (reserved rows stay, re-heighted to 0, and so do the outputs of the wallet's own
spends that `HistoryLedger.rewind` re-pended and that still stand, `standingRepended`: multisig-test's
`aReorgKeepsASendsChange`). -/
def rewindCoins (forkHeight : UInt32) (coins : Array WalletUTXO) (standing : Array ByteArray := #[])
    (fallen : Array ByteArray := #[]) : Array WalletUTXO :=
  let kept := coins.filter fun c =>
    let reserved := c.spent.isSome && (c.spent.bind (·.height)).isNone
    -- made by a spend of the wallet's that the fork put back in the mempools (`HistoryLedger.rewind`): the coin
    -- is pending again, as before a block took the spend, and not gone with the block
    !(c.height > forkHeight && !reserved && !standing.contains c.txid) &&
    -- made by a spend that was pending already and has now lost a coin it spent (`fallen`): no coin of the
    -- wallet's until a block has that spend, as for one this fork re-pended
    -- (multisig-test's `aPendingSendOfAFallenCoin`)
    !(c.height == 0 && !reserved && fallen.contains c.txid)
  kept.map fun c => if c.height > forkHeight then { c with height := 0 } else c

/-- A disconnected spender is still live in mempools (`HistoryLedger.rewind` re-pended its entry): its input
reservations are retained before the coins rewind. Spent by something that fell with the fork entirely:
restored. -/
def keepReservations (repended : Array ByteArray) (forkHeight : UInt32) (coins : Array WalletUTXO) : Array WalletUTXO :=
  coins.map fun u => match u.spent with
    | some m => match m.height with
      | some h => if h > forkHeight then
          { u with spent := if repended.contains m.spentBy then some { spentBy := m.spentBy, height := none } else none }
        else u
      | none => u
    | none => u

/-- Rewinds every chain-derived fact to `forkHeight` (idempotent; address indices untouched). -/
def rollBack (w : Wallet) (forkHeight : UInt32) : WM Unit := do
  let s ← w.state
  let (history, repended) := HistoryLedger.rewind s.history forkHeight
  -- every spend of the wallet's coins that is pending on this side of the fork: the ones this fork put back,
  -- and the ones no block had yet or an earlier fork put back. Each stands or falls by the same rule.
  let pending := (history.filter fun e => e.height == 0 && e.spent > 0 && e.replacedBy.isNone).map (·.txid)
  let standing := standingRepended forkHeight s.allUtxos pending
  let mut candidate := { s with
    allUtxos := rewindCoins forkHeight (keepReservations repended forkHeight s.allUtxos) standing
      (pending.filter (!standing.contains ·))
    history
    nextScanHeight := min s.nextScanHeight (if forkHeight == 0xFFFF_FFFF then forkHeight else forkHeight + 1) }
  -- A frontier that moved back names a block this rewind just doubted.
  if candidate.nextScanHeight != s.nextScanHeight then candidate := { candidate with scannedThroughHash := none }
  if candidate == s then return
  w.persist candidate
  w.stateRef.set candidate

/-! ### Import -/

/-- The id of the wallet a bundle restores, with nothing stored or read: the fingerprint its descriptor names,
or, for a bundle of a phrase alone, that of the phrase's master key. A caller that keeps several wallets asks
this before it writes one. -/
def importedWalletID (bundle : ImportBundle) : WM String := do
  if let some text := bundle.descriptor then
    let parsed ← WM.liftE (·.name) (Descriptor.parse text)
    return hex8 (← WM.wallet (origin parsed)).fingerprint
  let some mnemonic := bundle.mnemonic | throw (.wallet (.invalidBundle "no usable descriptor"))
  WM.liftE (·.name) (BIP39.validate mnemonic)
  return hex8 (← WM.liftE (·.name) (HDKey.ofSeed (BIP39.seed mnemonic))).fingerprint

/-- The descriptor and the neutered account key a bundle restores, and, when the bundle carries the recovery
phrase, the master key (which nothing else here has, and the bundle's cards are checked against). -/
def importedKeyMaterial (bundle : ImportBundle) (network : BitcoinNetwork) (keyStore : KeyStore IO) :
    WM (Descriptor × HDKey × Option HDKey) := do
  if let some mnemonic := bundle.mnemonic then
    WM.liftE (·.name) (BIP39.validate mnemonic)
    let master ← WM.liftE (·.name) (HDKey.ofSeed (BIP39.seed mnemonic))
    let ct := coinType network
    let account ← WM.liftE (·.name) (BIP86.accountKey master ct 0)
    let o : Descriptor.KeyOrigin := { fingerprint := master.fingerprint, path := #[86, ct, 0].map (· + HDKey.hardenedOffset) }
    let derived := makeDescriptor account o network
    if let some text := bundle.descriptor then
      let parsed ← WM.liftE (·.name) (Descriptor.parse text)
      if parsed.serialized != derived.serialized then throw (.wallet .descriptorMismatch)
    let walletID := hex8 master.fingerprint
    match ← WM.io (keyStore.store (.mnemonic mnemonic) walletID).run with
    | .ok () => pure ()
    | .error (.alreadyExists _) =>
      let existing ← WM.keys (keyStore.load walletID)
      unless existing == .mnemonic mnemonic do throw (.keys (.alreadyExists walletID))
    | .error e => throw (.keys e)
    return (derived, account.neutered, some master)
  let some text := bundle.descriptor | throw (.wallet (.invalidBundle "no usable descriptor"))
  let parsed ← WM.liftE (·.name) (Descriptor.parse text)
  discard <| WM.wallet (origin parsed)
  let .tr key := parsed.expression | throw (.wallet (.invalidDescriptor text))
  let .extended account _ := key.base | throw (.wallet (.invalidDescriptor text))
  return (parsed, account.neutered, none)

/-- The bundle's cards and the silent payment address they pay, checked: the cards well-formed and none
twice, the address one of this network's, and present when a card is. When the master key is at hand (the
bundle carries the phrase) the address must be the one it derives, and each card's tweak the one it derives
at the card's index. Without it they are claims, as the descriptor is. -/
def validatedCards (bundle : ImportBundle) (network : BitcoinNetwork) (master : Option HDKey) :
    WM (Array IssuedCard × Option SilentPaymentAddress) := do
  let refuse {α} (reason : String) : WM α := throw (.wallet (.invalidBundle reason))
  unless IssuedCard.validate bundle.cards do refuse "the bundle's cards are malformed or repeat"
  let address ← match bundle.silentPaymentAddress with
    | some code => match SilentPaymentAddress.decode code (some (cardHRP network)) with
      | .ok a => pure (some a)
      | .error _ => refuse "the bundle's silent payment address is not a card address of this network"
    | none => if bundle.cards.isEmpty then pure none else refuse "the bundle's cards have no silent payment address"
  if let (some master, some address) := (master, address) then
    let (scan, spend) ← match SilentPaymentPairing.keys master (coinType network) with
      | .ok keys => pure keys
      | .error _ => refuse "the silent payment address cannot be derived"
    unless (SilentPaymentPairing.address scan spend (cardHRP network)).toOption == some address do
      refuse "the silent payment address is not this wallet's"
    for c in bundle.cards do
      unless (SilentPaymentPairing.tweakFor scan c.index).toOption == some c.tweak do
        refuse s!"card {c.index} is not this wallet's"
      if let some key := c.spendKey then
        let derived := (SilentPaymentPairing.labelFor scan c.index).toOption.bind fun label =>
          (SilentPaymentPairing.labelledSpendKey address.spendKey label).toOption
        unless derived == some key do refuse s!"card {c.index}'s spend key is not this wallet's"
  return (bundle.cards, address)

/-- A coin's script is the descriptor's at its chain and index, or its card's at its payment index. An
output's tweak is never read from the bundle: it is derived from the card. -/
def requireOwned (descriptor : Descriptor) (network : BitcoinNetwork) (cards : Array IssuedCard)
    (address : Option SilentPaymentAddress) (u : WalletUTXO) : WM Unit := do
  if let some index := u.card then
    let mismatch : WalletFailure :=
      .wallet (.invalidBundle s!"utxo {displayHex u.txid}:{u.vout} scriptPubKey does not match its card")
    let unlisted : WalletFailure :=
      .wallet (.invalidBundle s!"utxo {displayHex u.txid}:{u.vout} names a card the bundle does not list")
    let some card := cards.find? (·.index == index) | throw unlisted
    let some address := address | throw unlisted
    unless u.chain == .receive do throw mismatch
    let secret ← match SilentPaymentPairing.sharedSecretOf address.scanKey card.tweak with
      | .ok secret => pure secret
      | .error _ => throw mismatch
    -- under any spend key the card allows
    unless (card.spendKeys address.spendKey).any (fun key =>
        (SilentPaymentPairing.codeScript { sharedSecret := secret, spendKey := key, hrp := address.hrp } u.index).toOption
          == some u.scriptPubKey) do
      throw mismatch
    return
  let outs ← WM.liftE (·.name) (descriptor.derived u.index network)
  let some o := outs[u.chain.rawValue]? | throw (.named "indexOutOfRange")
  unless o.scriptPubKey == u.scriptPubKey do
    throw (.wallet (.invalidBundle s!"utxo {displayHex u.txid}:{u.vout} scriptPubKey does not match the descriptor"))

def validatedClaimedUTXOs (bundle : ImportBundle) (descriptor : Descriptor) (network : BitcoinNetwork)
    (cards : Array IssuedCard) (address : Option SilentPaymentAddress) : WM (Array WalletUTXO) := do
  let utxos ← WM.wallet bundle.claimedUTXOs
  for u in utxos do requireOwned descriptor network cards address u
  return utxos

/-- The bundle's pending sends, checked: each transaction decodes, spends exactly its selected coins (the
wallet's own, none also claimed unspent or spent by another pending send), and names a change output it
has. The coins come back reserved by the payment, as `send` left them. -/
def validatedPendingSends (bundle : ImportBundle) (descriptor : Descriptor) (network : BitcoinNetwork)
    (cards : Array IssuedCard) (address : Option SilentPaymentAddress) (claimed : Array WalletUTXO) :
    WM (Array PendingSend × Array WalletUTXO) := do
  let invalid (reason : String) : WM Unit := throw (.wallet (.invalidBundle s!"pending payment: {reason}"))
  let mut seen : Std.HashSet (ByteArray × UInt32) := claimed.foldl (fun s u => s.insert (u.txid, u.vout)) {}
  let mut reserved : Array WalletUTXO := #[]
  for p in bundle.pendingSends do
    let .ok tx := Transaction.decode p.rawTransaction | throw (.wallet (.invalidBundle "pending payment: the transaction does not decode"))
    unless WalletState.inMoney p.fee do invalid "invalid fee"
    unless p.selected.size == tx.inputs.size && tx.inputs.all (fun i => p.selected.any (·.outpoint == i.previousOutput)) do
      invalid "its coins are not its inputs"
    -- and in its inputs' order: a fee bump signs input k with coin k's key and amount, so another order would
    -- make a replacement no node takes
    unless (p.selected.zip tx.inputs).all (fun (c, i) => c.outpoint == i.previousOutput) do
      invalid "its coins are not in its inputs' order"
    let spent := p.selected.foldl (fun a c => a + c.amount.toInt) (0 : Int)
    let paid := tx.outputs.foldl (fun a o => a + o.value.toInt) (0 : Int)
    unless spent - paid == p.fee.toInt do invalid "its fee is not what its coins and outputs leave"
    if let some k := p.changeOutputIndex then unless k.toNat < tx.outputs.size do invalid "no such change output"
    for c in p.selected do
      unless c.amount > 0 && c.amount ≤ bitcoinAmountMaximum && c.txid.size == 32 do invalid "invalid coin"
      requireOwned descriptor network cards address c
      if seen.contains (c.txid, c.vout) then invalid "a coin is spent twice"
      seen := seen.insert (c.txid, c.vout)
      reserved := reserved.push { c with spent := some { spentBy := tx.txid, height := none } }
  return (bundle.pendingSends, reserved)

/-- A claimed block hash in internal byte order, or `none` when the bundle names none; a pending entry
has no block to name. -/
def claimedBlockHash (hex? : Option String) (confirmed : Bool) : Except WalletError (Option ByteArray) := do
  let some text := hex? | return none
  let bad : WalletError := .invalidBundle s!"bad block hash {ImportBundle.excerpt text}"
  unless confirmed do throw bad
  let some hash := Wire.dataOfHex? text | throw bad
  unless hash.size == 32 do throw bad
  return some (ByteArray.reverse hash)

def validatedHistory (bundle : ImportBundle) : WM (Array HistoryEntry) :=
  bundle.transactions.mapM fun known => do
    let some txid := Wire.dataOfHex? known.txid | throw (.wallet (.invalidBundle s!"bad txid {known.txid}"))
    unless txid.size == 32 do throw (.wallet (.invalidBundle s!"bad txid {known.txid}"))
    let replacedBy ← match known.replacedBy with
      | some r => match Wire.dataOfHex? r with
        | some b => if b.size == 32 then pure (some (ByteArray.reverse b)) else throw (.wallet (.invalidBundle s!"bad replacement txid {r}"))
        | none => throw (.wallet (.invalidBundle s!"bad replacement txid {r}"))
      | none => pure none
    unless WalletState.inMoney known.received && WalletState.inMoney known.spent && (known.fee.map WalletState.inMoney).getD true do
      throw (.wallet (.invalidBundle "transaction history has invalid amounts"))
    let blockHash ← WM.wallet (claimedBlockHash known.blockHash (known.height > 0))
    let entry : HistoryEntry := {
      txid := ByteArray.reverse txid, height := known.height, received := known.received,
      spent := known.spent, fee := known.fee, replacedBy := replacedBy, rawTransaction := known.rawTransaction,
      blockHash, outputs := known.outputs }
    match entry.checkedTransaction with
    | .ok _ => pure entry
    | .error (.inl e) => throw (.wallet e)
    | .error (.inr e) => throw (.named e)

/-- `max(index) + 1` over the descriptor's coins on `chain`, or 0 (a card's coins count under their card). -/
def nextIndexAfter (utxos : Array WalletUTXO) (chain : AddressChain) : UInt32 :=
  match (utxos.filter (fun u => u.chain == chain && u.card.isNone)).map (·.index) with
  | #[] => 0
  | xs => xs.foldl max 0 + 1

/-- Seeds a wallet from an import bundle; scanning resumes after its `lastKnownHeight`. -/
def importing (bundle : ImportBundle) (keyStore : KeyStore IO) (storagePath : Option System.FilePath := none)
    (random : Randomness := .system) : WM Wallet := do
  unless ImportBundle.supportedVersions bundle.version do
    throw (.wallet (.invalidBundle s!"unsupported version {bundle.version}"))
  let some network := BitcoinNetwork.ofString? bundle.network
    | throw (.wallet (.invalidBundle s!"unknown network {ImportBundle.excerpt bundle.network}"))
  if bundle.descriptor.isNone && bundle.mnemonic.isNone then
    throw (.wallet (.invalidBundle "need a descriptor or a mnemonic"))
  let (descriptor, accountKey, master) ← importedKeyMaterial bundle network keyStore
  let (listed, cardAddress) ← validatedCards bundle network master
  let utxos ← validatedClaimedUTXOs bundle descriptor network listed cardAddress
  let history ← validatedHistory bundle
  let (pendingSends, reserved) ← validatedPendingSends bundle descriptor network listed cardAddress utxos
  -- each card's cursor is past every coin the bundle claims under it
  let cards := listed.map fun c =>
    let paid := ((utxos ++ reserved).filter (·.card == some c.index)).map (·.index)
    { c with nextIndex := paid.foldl (fun next i => max next (i + 1)) c.nextIndex }
  unless IssuedCard.validate cards do
    throw (.wallet (.invalidBundle "a card's payments leave no room for the gap-limit window"))
  let maxIndex (chain : AddressChain) : UInt32 := nextIndexAfter (utxos ++ reserved) chain
  let receive := max (bundle.nextReceiveIndex.getD 0) (maxIndex .receive)
  let change := max (bundle.nextChangeIndex.getD 0) (maxIndex .change)
  let maximum := HDKey.hardenedOffset - gapLimit
  unless receive ≤ maximum && change ≤ maximum do
    throw (.wallet (.invalidBundle "address cursors leave no room for the gap-limit window"))
  unless bundle.lastKnownHeight < 0xFFFF_FFFF do
    throw (.wallet (.invalidBundle s!"last known height {bundle.lastKnownHeight} is out of range"))
  let scannedThroughHash ← WM.wallet (claimedBlockHash bundle.lastKnownBlockHash true)
  let state : WalletState := {
    descriptor := descriptor.serialized, network := networkName network,
    creationHeight := bundle.lastKnownHeight,
    nextReceiveIndex := receive, nextChangeIndex := change,
    nextScanHeight := bundle.lastKnownHeight + 1, scannedThroughHash, allUtxos := utxos ++ reserved, history,
    pendingSends, cards, silentPaymentAddress := cardAddress.bind (·.encoded.toOption) }
  let w ← make network descriptor accountKey keyStore storagePath random state
  persistState storagePath state
  return w

/-- Verifies an imported bundle by scanning forward and comparing the outcome with its claims. -/
def verifyImport (w : Wallet) (bundle : ImportBundle) (source : ScanSource) (additionalScripts : Array ByteArray := #[])
    (onMatch : Net.BlockMatch → WM Unit := fun _ => pure ()) : WM ImportReport := do
  let fromHeight ← WM.io source.nextScanHeight
  let effects ← WM.io (IO.mkRef (#[] : Array MatchEffect))
  source.sync ((← w.watchScripts) ++ additionalScripts) fun m => do
    let e ← w.apply m
    WM.io (effects.modify (·.push e))
    onMatch m
  let toHeight ← WM.io source.lastScannedHeight
  WM.wallet (ImportReport.make bundle (← WM.io effects.get) (← w.utxos) fromHeight toHeight)

end Wallet

end Winnow
