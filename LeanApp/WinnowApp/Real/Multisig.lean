import WinnowApp.Real.Send
import WinnowApp.Real.Records
import WinnowApp.Real.MultisigStore
import WinnowApp.Real.SignerStore
import WinnowApp.Real.LedgerTransport

/-! # Multisig accounts in the app (AppModel.swift at upstream 1cf93fb, "Multisig accounts (Advanced mode)", here Settings → Security → Multisig accounts)

AppModel's multisig operations over the core (`Env`: the wallet, the chain tip, the broadcaster and the
spending gate) and the account store (`MultisigHost`): `multisigKeyExpression`,
`multisigAccount(validating:)`, `addMultisigAccount`, `removeMultisigAccount`,
`newMultisigReceiveAddress`, `multisigOwnedCoordinates`, `reviewMultisigSpend`,
`multisigOwnSignerPositions`, `multisigSigningScreen` (+ its progress), `multisigApprovals`,
`createMultisigSpend`, `signMultisigSpend`, `combineMultisigSpend`, `broadcastMultisigSpend` (+ `feeRate(of:
spending:)`), `createMultisigAccount` without its Ledger branch, and `journalPSBT`. Also the `Hooks` the core
reads the store through (the combined scan, rollbacks, import, export, history ownership).

The Model holds no PSBT: a PSBT travels as its v2 Base64 (`MultisigPSBT.psbt`), and every operation
answers with the PSBT in hand reviewed again (`present`), as the screen's `install` does.

Left for the Ledger phase: `pairLedger`, `includeLedger`, `verifyLedgerAddress`,
`signMultisigSpendWithLedger`, `setLedger`; the progress already reads a paired Ledger's position from a
record's `ledger`, so its texts are Swift's once one exists. -/

namespace WinnowApp.Real
open Winnow Winnow.IO Winnow.Net WinnowApp.RecordsReal
open MultisigAccount (OutputCoordinate SpendPath)

/-- `MultisigActionError`. -/
def notASignerText : String :=
  "No key of this descriptor is this wallet's key. Put this phone's key among the signers or the recovery keys."
def accountHoldsCoinsText : String :=
  "This account still holds coins or a pending payment. Spend them first: a removed account is not scanned, and adding it again does not find coins it already had."
def spendNotRecordedText (txid reason : String) : String :=
  s!"Sent as {txid}, but the account could not be updated: {reason} Do not spend from it again until it syncs."

/-- What a SegWit v0 account, `wsh(sortedmulti(…))`, is not asked to do: build a payment (whoever holds its
fixed key does that, and this phone reviews and signs the PSBT), or have a Ledger sign for it from here. -/
def paymentsMadeElsewhereText : String :=
  "Winnow does not build payments from this kind of account. Whoever holds its fixed key makes the payment: paste its PSBT here to check and sign it."
def noLedgerForAccountText : String :=
  "Winnow cannot have a Ledger sign for this kind of account."

/-- `LedgerActionError` (the cases the account builder throws without a Ledger). -/
def invalidNameText : String :=
  "Use a name of 1 to 64 plain letters, digits and punctuation: the Ledger shows it on its screen."

/-- `PSBTError.errorDescription`: what the PSBT screen says of pasted text that is none, one cut short, another
account's and a disagreeing copy (multisig-app-test `testRefusedAddressesAndPSBTsFromAnAccount`). -/
def psbtErrorText : PSBTError → String
  | .invalidMagic => "That text is not a valid PSBT."
  | .truncated => "The PSBT ended before all of its data could be read."
  | .duplicateKey _ => "The PSBT repeats a field that must appear only once."
  | .unsupportedVersion v => s!"This PSBT uses unsupported version {v}. Use PSBTv0 or PSBTv2."
  | .missingField f => s!"The PSBT is missing required data ({f})."
  | .malformed r => s!"The PSBT is malformed ({r})."
  | .inconsistentCounts => "The PSBT's input or output count does not match its transaction."
  | .conflict _ => "The PSBTs disagree about a field and cannot be combined safely."
  | .wire _ => "The PSBT contains invalid transaction data."

/-- A `MultisigAccount` failure as the screens show it (another module's error is known by its case name
only, so it reads as `namedText` does). -/
def multisigFailureText : MultisigFailure → String
  | .account e => e.description
  | .named n => namedText n

def runMAM {α} (x : MAM α) : IO α :=
  match x with
  | .ok a => pure a
  | .error e => failText (multisigFailureText e)

/-- An account's draft as the screens and the Transactions row read it: the review's summary, and the
unsigned spend as a pending entry of the account (none when the draft no longer reviews). -/
structure DraftDetails where
  info : MultisigDraftInfo
  entry : Option HistoryEntry := none
  deriving Inhabited

/-- Which wallet is open and which others are kept here, as serials that move with either. A review reads
both, and a switch leaves no wallet open for a moment: what is reviewed then must not be shown once one is. -/
def openSerials (env : Env) : IO (Nat × Nat) := do
  let c ← env.get
  return (c.walletSerial, c.riderSerial)

/-- What the overview is a function of: the wallet open, the accounts, the signers, their notices, this
phone's key and the chain tip (a review's maturity and recovery checks). -/
structure OverviewKey where
  /-- `openSerials`. -/
  serials : Nat × Nat
  records : Array MultisigAccountRecord
  signers : Array SignerRecord
  notice : Option String
  signerNotice : Option String
  key : Option String
  tip : UInt32
  arriving : Array ArrivingAccount := #[]
  elsewhere : Array UInt32 := #[]
  /-- The wallets kept on this device for the network (their ids): an account is only watched when none of
  them holds one of its keys. -/
  held : Array String := #[]
  deriving BEq

/-- The store and a cache of the overview the screens poll (each address costs a derivation). -/
structure MultisigApp where
  host : MultisigHost
  /-- The signer list (`signerStore`): paired Ledgers and keys other people sent. -/
  signers : SignerHost
  overviewCache : IO.Ref (Option (OverviewKey × MultisigOverview))
  /-- The core this store serves, once it exists (the hooks are made before it). -/
  env : IO.Ref (Option Env)
  /-- Each account's draft as reviewed, by (account, draft text, tip, coins): the review is the cost. -/
  draftCache : IO.Ref (Array (String × DraftDetails))
  /-- `ledgerConnector`: opens one Ledger connection (Bluetooth through the shell, or test mode's
  simulated device); swappable, as Swift's `var ledgerConnector` is. -/
  ledger : IO.Ref (IO LedgerSession)
  /-- Ledgers (master fingerprints) that came from another of the person's devices and have not answered on
  this one, as the list under Settings says of them; and those that have answered since that was last filed
  (`SyncApp` keeps both). -/
  elsewhere : IO.Ref (Array UInt32)
  answered : IO.Ref (Array UInt32)
  /-- The firmware a Ledger's home screen last gave this phone, and when (seconds since 2001): what
  `pairLedger` needs before it reads a key from the Bitcoin app, which cannot say what OS it runs on. -/
  firmwareChecked : IO.Ref (Option (Ledger.DeviceFirmware × Float))

/-- Without a connector, every Ledger operation fails as a Ledger the phone cannot reach. -/
def noLedger : IO LedgerSession :=
  throw (IO.userError (LedgerError.transport "this device has no Bluetooth Low Energy").description)

def MultisigApp.new (keys : StoreKeyVault) (ledger : IO LedgerSession := noLedger) : IO MultisigApp := do
  return { host := ← MultisigHost.new keys, signers := ← SignerHost.new keys, overviewCache := ← IO.mkRef none,
           env := ← IO.mkRef none, draftCache := ← IO.mkRef #[], ledger := ← IO.mkRef ledger,
           elsewhere := ← IO.mkRef #[], answered := ← IO.mkRef #[], firmwareChecked := ← IO.mkRef none }

namespace MultisigApp

/-! ## The store's hooks into the core -/

def withStore {α} (a : MultisigApp) (f : MultisigStore → RM (MultisigStore × α)) : IO α := RM.toIO (a.host.modify f)

def withSigners {α} (a : MultisigApp) (f : SignerStore → RM (SignerStore × α)) : IO α := do
  a.signers.readAgainIfUnavailable
  RM.toIO (a.signers.modify f)

/-- `mergeRestoredSigners(_:)`: the signer list is not the wallet's, so a bundle's joins the phone's own;
a damaged local list is already reported under Settings → Security → Hardware wallets and keys and must not stop the wallet from
restoring. Records that fail individual validation (e.g. a repeated-key record from an earlier build) are skipped. -/
def mergeSigners (a : MultisigApp) (restored : Array SignerRecord) : IO Unit := do
  a.signers.readAgainIfUnavailable
  let network := (← a.signers.read).network
  let (kept, _) ← SignerStore.filterValidBackup restored network
  let r ← (a.signers.modify fun s => do
    let merged ← s.planRestore kept
    return (← s.restore a.signers.keys a.signers.writeData merged, ())).run
  match r with
  | .ok () => pure ()
  | .error e => if e.isDamaged then pure () else throw (IO.userError e.description)

def watchScripts (a : MultisigApp) (network : Tx.BitcoinNetwork) : IO (Except WatchScriptsError (Array ByteArray)) := do
  a.host.readAgainIfUnavailable
  match ← (a.host.modify fun s => do
      let (scripts, s') ← s.watchScripts network
      return (s', scripts)).run with
  | .ok scripts => return .ok scripts
  | .error (.multisig .unavailable) => return .error (.locked multisigUnavailableText)
  | .error e => return .error (.failed e.description)

def watchScriptsIO (a : MultisigApp) (network : Tx.BitcoinNetwork) : IO (Array ByteArray) := do
  match ← a.watchScripts network with
  | .ok scripts => pure scripts
  | .error e => throw (IO.userError e.message)

def applyMatch (a : MultisigApp) (m : Net.BlockMatch) (network : Tx.BitcoinNetwork) : IO (Array ByteArray) :=
  a.withStore fun s => s.apply a.host.keys a.host.writeData m network

/-- `apply` and the people the block's confirmed drafts paid (fixed upstream bug 3): each person's address
index moves past the one the draft paid, whoever broadcast it. -/
def applyMatchPaying (a : MultisigApp) (advance : String → UInt32 → IO Unit) (m : Net.BlockMatch)
    (network : Tx.BitcoinNetwork) : IO (Array ByteArray) := do
  let (discarded, paid) ← a.withStore fun s => do
    let (next, discarded, paid) ← s.applyPaying a.host.keys a.host.writeData m network
    return (next, (discarded, paid))
  for (person, index) in paid do
    advance person index
    if let some env ← a.env.get then
      env.journal "person.paid" [("personID", person), ("paymentIndex", toString index), ("confirmedAt", toString m.height)]
  return discarded

def rollBack (a : MultisigApp) (fork : UInt32) : IO Unit := do
  a.withStore fun s => do return (← s.rollBack a.host.keys a.host.writeData fork, ())
  -- the accounts on their way from another device hold blocks too
  RM.toIO (a.host.modifyArriving fun all => pure (all.map (·.rollBack fork), ()))

def restore (a : MultisigApp) (records : Array MultisigAccountRecord) : IO Unit :=
  a.withStore fun s => do return (← s.restore a.host.keys a.host.writeData records, ())

def backup (a : MultisigApp) : IO (Array MultisigAccountRecord) := do RM.toIO (← a.host.read).backupRecords

/-- Updates the arriving account `id` in place if it is still present. -/
private def updateArriving (a : MultisigApp) (id : String) (f : ArrivingAccount → RM ArrivingAccount) : IO Unit :=
  RM.toIO (a.host.modifyArriving fun all => do
    let some i := all.findIdx? (·.record.id == id) | return (all, ())
    return (all.set! i (← f all[i]!), ()))

/-- Checks an arriving account's block anchor against this chain: rolls back on a mismatch, clears the anchor
when this chain agrees (returning `true` to continue), or pauses when this chain has no hash there yet
(returning `false`). -/
private def resolveCatchUpAnchor (a : MultisigApp) (id : String) (entry : ArrivingAccount) (anchor : ByteArray)
    (blockHash : ChainHashes) : IO Bool := do
  match ← anchorFork blockHash entry.scannedThrough anchor entry.record.history with
  | some fork =>
    a.updateArriving id fun e => pure (if e.scannedThrough == entry.scannedThrough then { e.rollBack fork with anchor := none } else e)
    if let some env ← a.env.get then
      env.journal "multisig.anchorMismatch" [("id", id), ("from", toString entry.scannedThrough), ("fork", toString fork)]
    return true
  | none =>
    -- agreed, or this chain does not reach that block yet (it does: `scannedThrough ≤ target`)
    if (← blockHash entry.scannedThrough).isNone then return false
    a.updateArriving id fun e => pure (if e.scannedThrough == entry.scannedThrough then { e with anchor := none } else e)
    return true

/-- When a pass reaches `target`: rewinds to `passFrom - 1` if the watch frontier grew during the pass
(returning `true` to scan again), or admits the account and clears its arriving entry (returning `false`). -/
private def finishOrRewindCatchUp (a : MultisigApp) (id : String) (target : UInt32) (entry : ArrivingAccount) : IO Bool := do
  let watch := MultisigStore.watchCount entry.record
  if watch > entry.passWatch && entry.passFrom ≤ target then
    a.updateArriving id fun e => pure { e with scannedThrough := e.passFrom - 1, passWatch := watch }
    return true
  -- (one already among the kept accounts only leaves the arriving ones)
  unless (← a.host.read).records.any (·.id == id) do
    a.withStore fun s => do return (← s.admit a.host.keys a.host.writeData entry.record, ())
  RM.toIO (a.host.modifyArriving fun all => pure (all.filter (·.record.id != id), ()))
  if let some env ← a.env.get then
    env.journal "multisig.accountArrived" [("id", id), ("height", toString target)]
  return false

/-- Runs one range-scan pass for `entry` through `target` and advances `scannedThrough` only if the entry was
not replaced mid-scan. Returns `true` when the pass completed on the same entry. -/
private def scanCatchUpStep (a : MultisigApp) (id : String) (target : UInt32) (entry : ArrivingAccount)
    (caches : IO.Ref MultisigStore) (scan : RangeScanner) : IO Bool := do
  let (scripts, next) ← RM.toIO (entry.scripts (← caches.get))
  caches.set next
  let (through, complete) ← scan (entry.scannedThrough + 1) target scripts fun m => do
    let (applied, next) ← RM.toIO do
      let some e := (← a.host.arrivingAccounts).find? (·.record.id == id)
        | throw (.multisig (.invalidState "the arriving account is gone"))
      e.applyBlock m (← caches.get)
    caches.set next
    a.updateArriving id fun _ => pure applied
  -- only the copy this run began with is current to where the run got: one replaced meanwhile (a later copy
  -- from the other device, a reorg) starts from its own block
  let same ← IO.mkRef false
  a.updateArriving id fun e => do
    if e.scannedThrough == entry.scannedThrough && e.passFrom == entry.passFrom then
      same.set true
      pure { e with scannedThrough := max e.scannedThrough (through.getD e.scannedThrough), note := none }
    else pure e
  return complete && (← same.get)

/-- One iteration of `catchUpOne`: returns `true` to continue looping or `false` when done or paused. -/
private def catchUpIteration (a : MultisigApp) (id : String) (target : UInt32) (caches : IO.Ref MultisigStore)
    (scan : RangeScanner) (blockHash : ChainHashes) : IO Bool := do
  let some entry := (← a.host.arrivingAccounts).find? (·.record.id == id) | return false
  -- this phone's own scan has not reached the block the account is current to
  if entry.scannedThrough > target then return false
  -- the block the other device had it current to must be this chain's: one that is not is a reorg that
  -- device saw, and the account goes back far enough for this chain's blocks to be scanned for it
  if let some anchor := entry.anchor then
    return ← a.resolveCatchUpAnchor id entry anchor blockHash
  if entry.scannedThrough == target then
    return ← a.finishOrRewindCatchUp id target entry
  a.scanCatchUpStep id target entry caches scan

/-- One arriving account brought toward block `target`, the last one this phone's forward scan has done: the
blocks after the one the account is current to are scanned for its scripts and applied to it; a pass that
moved its frontier is followed by another from where the first began; and once a pass ends at `target` having
found no new address, the account joins the kept ones. A run that stops early (its minute, its bytes, a peer)
leaves the account current to where it got. -/
def catchUpOne (a : MultisigApp) (id : String) (target : UInt32) (scan : RangeScanner) (blockHash : ChainHashes) : IO Unit := do
  let caches ← IO.mkRef ({ network := (← a.host.read).network } : MultisigStore)
  for _ in [0:8] do
    unless ← a.catchUpIteration id target caches scan blockHash do return

/-- The `multisigCatchUp` hook: every arriving account, one after another; one that cannot go on says why in
its note and waits for the next pass. -/
def catchUp (a : MultisigApp) (_network : Tx.BitcoinNetwork) (frontier : UInt32) (scan : RangeScanner)
    (blockHash : ChainHashes) : IO Unit := do
  if frontier == 0 then return
  for entry in ← a.host.arrivingAccounts do
    try a.catchUpOne entry.record.id (frontier - 1) scan blockHash
    catch e =>
      let note := toString e
      discard <| (a.host.modifyArriving fun all =>
        pure (all.map fun e => if e.record.id == entry.record.id then { e with note := some note } else e, ())).run

/-- `ownedMultisigScripts`: the scripts the accounts watch, on the store's network. -/
def ownedScripts (a : MultisigApp) : IO (Array ByteArray) := do
  a.watchScriptsIO (← a.host.read).network

/-- `ProfileMultisig.headStart`: each account takes the coins, history and address counters another device
had for it, which its backup names the block of; its name, draft and Ledger stay this device's. Nothing changes
unless every account here is among them, none is on its way from another device, and none has a spend of this
device's in flight. -/
def headStart (a : MultisigApp) (theirs : Array MultisigAccountRecord) : IO Bool := do
  unless (← a.host.arrivingAccounts).isEmpty do return false
  a.withStore fun s => do
    if s.records.isEmpty then return (s, true)
    let mut next : Array MultisigAccountRecord := #[]
    for r in s.records do
      let some o := theirs.find? (·.id == r.id) | return (s, false)
      unless r.inFlight.isEmpty do return (s, false)
      next := next.push { r with allUtxos := o.allUtxos, history := o.history,
                                 nextReceiveIndex := max r.nextReceiveIndex o.nextReceiveIndex,
                                 nextChangeIndex := max r.nextChangeIndex o.nextChangeIndex }
    return (← s.restore a.host.keys a.host.writeData next, true)

/-- `Hooks.multisigAt`: another held wallet's account store, read from its directory into a store of its own.
Each call refuses once that directory is the open wallet's, whose store is then the one that writes the file. -/
def at' (a : MultisigApp) (n : WinnowApp.Network) (dir : String) : IO ProfileMultisig := do
  let host ← MultisigHost.new a.host.keys a.host.writeData
  host.configure (Network.tx n) (some (System.FilePath.mk dir))
  let other : MultisigApp := { a with host }
  let file := System.FilePath.mk dir / MultisigStore.fileName
  let guard {α} (x : IO α) : IO α := do
    if (← a.host.read).path == some file then throw (IO.userError "this wallet is the open one now")
    x
  return {
    watchScripts := fun network => do
      if (← a.host.read).path == some file then return .error (.failed "this wallet is the open one now")
      other.watchScripts network
    -- a person's payment index is the open wallet's records'; another wallet's people are told when it is opened
    apply := fun m network => guard (other.applyMatchPaying (fun _ _ => pure ()) m network)
    rollBack := fun fork => guard (other.rollBack fork)
    catchUp := fun network frontier scan hashes => guard (other.catchUp network frontier scan hashes)
    headStart := fun theirs => guard (other.headStart theirs)
    backup := guard other.backup
    handOver := fun r => guard (other.withStore fun s => do
      if s.records.any (·.id == r.id) then return (← s.setDraft other.host.keys other.host.writeData r.id r.draft, ())
      return (← s.admit other.host.keys other.host.writeData r, ())) }

def hooks (a : MultisigApp) (base : Hooks) : Hooks :=
  { base with
    configure := fun n dir => do
      let r ← base.configure n dir
      -- what was reviewed was for the wallet open then: which keys are this phone's changes with it
      a.draftCache.set #[]
      a.overviewCache.set none
      a.host.configure (Network.tx n) (some (System.FilePath.mk dir))
      a.signers.configure (Network.tx n) (some (System.FilePath.mk dir))
      return r
    multisigWatchScripts := a.watchScripts
    multisigApply := a.applyMatchPaying base.advancePersonIndex
    multisigCatchUp := a.catchUp
    multisigRollBack := a.rollBack
    multisigAt := a.at'
    multisigHeadStart := a.headStart
    multisigValidate := fun rs n => RM.toIO (MultisigStore.validate rs n)
    multisigRestore := a.restore
    multisigBackup := a.backup
    multisigOwnedScripts := a.ownedScripts
    signerValidate := fun rs n => do
      let (kept, _) ← SignerStore.filterValidBackup rs n
      RM.toIO (SignerStore.validateBackup kept n)
    signerMerge := a.mergeSigners
    signerBackup := do
      a.signers.readAgainIfUnavailable
      RM.toIO (← a.signers.read).backup }

end MultisigApp

/-! ## AppModel's multisig operations -/

def currentNetwork (env : Env) : IO Tx.BitcoinNetwork := do
  match (← env.get).network with
  | some n => return Network.tx n
  | none => failWith .noWallet

def needWallet (env : Env) : IO Wallet := do
  let some w := (← env.get).wallet | failWith .noWallet
  return w

/-- `status.tipHeight`: the validated header tip (0 without a stack). -/
def chainTip (env : Env) : IO UInt32 := do
  match (← env.get).stack with
  | some s => s.chain.height
  | none => return 0

/-- The wallet's BIP86 account key (the `tr(KEY)` of its descriptor): this phone's key in every multisig
account it is in, of either kind. In a Taproot account its children sign with BIP340, in a SegWit v0 account
with ECDSA; a key may sign both ways because the two signatures' nonces are made under different tags
(`Lean/Secp/Signing.lean`), so no nonce is ever shared between them. A key of its own for SegWit v0 accounts
(BIP48's `m/48'/coin'/0'/2'`) would need the wallet to keep and back up a second account key. -/
def walletAccountKey? (w : Wallet) : Option Keys.HDKey :=
  match w.descriptor.expression with
  | .tr key => match key.base with
    | .extended k _ => some k
    | _ => none
  | _ => none

/-- `multisigKeyExpression()`: the BIP86 account xpub with its origin and `/<0;1>/*`. -/
def multisigKeyExpression (env : Env) : IO String := do
  RM.toIO (ownKeyExpression (← needWallet env) true)

/-- `multisigAccount(validating:)`: the supported shape, this network, and one key that is this wallet's. -/
def multisigAccountValidating (w : Wallet) (text : String) : IO AnyMultisigAccount := do
  let account ← runMAM (AnyMultisigAccount.parse (Wire.trimWhitespace text) w.network)
  let some key := walletAccountKey? w | failText notASignerText
  unless account.includes key do failText notASignerText
  return account

def accountOf (r : MultisigAccountRecord) (network : Tx.BitcoinNetwork) : IO AnyMultisigAccount :=
  runMAM (AnyMultisigAccount.parse r.descriptor network)

/-- The account as the Taproot one it must be for what only that kind does, else `refusal`. -/
def taprootAccount (account : AnyMultisigAccount) (refusal : String) : IO MultisigAccount :=
  match account.taproot? with
  | some taproot => pure taproot
  | none => failText refusal

def record (a : MultisigApp) (id : String) : IO MultisigAccountRecord := do
  let some r := (← a.host.read).record? id | failText "This multisig account is no longer on this phone."
  return r

/-- `addMultisigAccount(name:descriptor:)`: watched from the next block scanned. -/
def addMultisigAccount (env : Env) (a : MultisigApp) (name descriptor : String) : IO MultisigAccountRecord := do
  let w ← needWallet env
  let account ← multisigAccountValidating w descriptor
  let height ← match (← env.get).stack.bind (·.filters) with
    | some f => f.nextScanHeight
    | none => w.nextScanHeight
  let record ← a.withStore fun s => s.add a.host.keys a.host.writeData ((DisplayName.normalized name).getD "") account height
  env.journal "multisig.accountAdded"
    [("id", record.id), ("descriptor", record.descriptor), ("height", toString height),
     ("firstAddress", (account.address 0).toOption.getD "")]
  return record

/-- `removeMultisigAccount(id:)`: only an account whose every coin is spent in a block. -/
def removeMultisigAccount (a : MultisigApp) (id : String) : IO Unit := do
  let some r := (← a.host.read).record? id | return
  unless r.allUtxos.all (fun u => u.spent.any (·.height.isSome)) do failText accountHoldsCoinsText
  a.withStore fun s => do return (← s.remove a.host.keys a.host.writeData id, ())

/-- The damaged account file set aside, so the wallet syncs again (`MultisigHost.setAsideDamaged`). -/
def setAsideDamagedMultisig (a : MultisigApp) : IO Unit := do
  a.host.setAsideDamaged (← unixNow)

/-- The damaged signer file set aside, so Ledger operations and pairing can resume (`SignerHost.setAsideDamaged`). -/
def setAsideDamagedSigners (a : MultisigApp) : IO Unit := do
  a.signers.setAsideDamaged (← unixNow)

def newMultisigReceiveAddress (a : MultisigApp) (id : String) : IO Unit :=
  a.withStore fun s => do return (← s.advanceReceiveIndex a.host.keys a.host.writeData id, ())

/-- How many addresses past each frontier a spend someone else built may pay back to: a SegWit v0 account's
payments are built by whoever holds its fixed key, whose wallet chooses the change address, and it need not
be this phone's next one. The addresses the scan already watches past the frontier (`Wallet.gapLimit`). A
Taproot account's spends are built here, to the next slot. -/
def returnWindow (r : MultisigAccountRecord) : Nat :=
  if SegwitMultisigAccount.isDescriptor r.descriptor then Wallet.gapLimit.toNat else 1

/-- `multisigOwnedCoordinates(for:)`: every coin's own, plus the next receive and change slots (for a SegWit v0
account, `returnWindow` of each). -/
def ownedCoordinates (r : MultisigAccountRecord) : Array OutputCoordinate :=
  r.utxos.map (fun u => { choice := u.chain.rawValue, index := u.index }) ++
    (Array.range (returnWindow r)).flatMap fun offset =>
      #[{ choice := AddressChain.receive.rawValue, index := r.nextReceiveIndex + offset.toUInt32 },
        { choice := AddressChain.change.rawValue, index := r.nextChangeIndex + offset.toUInt32 }]

/-- The change address a spend pays, among the account's next ones (`returnWindow`): its index. -/
def changeIndexOf (account : AnyMultisigAccount) (r : MultisigAccountRecord) (tx : Transaction) : IO (Option UInt32) := do
  for offset in [0:returnWindow r] do
    let index := r.nextChangeIndex + offset.toUInt32
    let script ← runMAM (account.scriptPubKey index AddressChain.change.rawValue)
    if tx.outputs.any (·.scriptPubKey == script) then return some index
  return none

/-- `reviewMultisigSpend(_:record:)`. -/
def reviewSpend (env : Env) (r : MultisigAccountRecord) (account : AnyMultisigAccount) (psbt : PSBT) :
    IO MultisigAccount.SpendReview := do
  runMAM (account.reviewSpend psbt r.utxos (ownedCoordinates r) (← chainTip env))

/-- Where on `path` an account key (a wallet's, public) is one of the account's signers. -/
def positionsOf (key : Keys.HDKey) (account : AnyMultisigAccount) (path : SpendPath) : Array Nat :=
  let keys := account.keysOn path
  (List.range keys.size).toArray.filter fun i => match MultisigAccount.extendedKey? keys[i]! with
    | some (base, _) => base.publicKey == key.publicKey
    | none => false

/-- `multisigOwnSignerPositions(_:path:)`. -/
def ownSignerPositions (w : Wallet) (account : AnyMultisigAccount) (path : SpendPath) : Array Nat :=
  match walletAccountKey? w with
  | none => #[]
  | some key => positionsOf key account path

/-- The other wallets kept on this device for the network: not the one that is open. -/
def otherHeld (env : Env) : IO (Array HeldWallet) := do
  let c ← env.get
  return c.held.filter fun h => some h.dir != c.dir && some h.id != c.wallet.map (·.id)

/-- `multisigApprovals(_:record:path:)`. -/
def approvals (r : MultisigAccountRecord) (account : AnyMultisigAccount) (psbt : PSBT) (path : SpendPath) : Array Nat :=
  (account.approvals psbt r.utxos path).toOption.getD #[]

/-- `multisigLedgerPosition`: the paired Ledger among `keys`, by its origin. -/
def ledgerPosition (r : MultisigAccountRecord) (keys : Array Descriptor.SingleKey) : Option Nat := do
  let l ← r.ledger
  keys.findIdx? fun k => match k.origin with
    | some o => o.fingerprint == l.masterFingerprint && o.path == l.keyPath
    | none => false

/-- `MultisigSigningScreen.signaturesTitle`: a nested account names its groups, on the recovery path too
when that has a leaf per group. -/
def signaturesTitle (path : SpendPath) (account : AnyMultisigAccount) : String :=
  match path.recoveryLeaf with
  | some leaf => if account.recoveryPaths.size > 1 then s!"Recovery group {leaf + 1} signatures" else "Recovery signatures"
  | none => if account.isNested then s!"Group {path.signersLeaf.getD 0 + 1} signatures" else "Signatures"

/-- `MultisigSigningScreen.signatureCountIdentifier`. -/
def signatureCountIdentifier (path : SpendPath) : String :=
  match path.recoveryLeaf with
  | some leaf => if leaf == 0 then "multisigRecoverySignatureCount" else s!"multisigRecoverySignatureCount-{leaf}"
  | none =>
    let leaf := path.signersLeaf.getD 0
    if leaf == 0 then "multisigSignatureCount" else s!"multisigSignatureCount-{leaf}"

/-- `multisigSigningScreen(_:record:)`: the review (fails closed), the verified signatures on each leaf
that can finish the spend, and what this phone and its Ledger still need to add. -/
def signingScreen (env : Env) (r : MultisigAccountRecord) (psbt : PSBT) : IO MultisigScreen := do
  let w ← needWallet env
  let network ← currentNetwork env
  let account ← accountOf r network
  let review ← reviewSpend env r account psbt
  -- every signers' leaf always, the recovery leaves too when every input's sequence meets their lock
  let paths : List SpendPath := account.signersPaths.toList ++ (if review.path.isRecovery then account.recoveryPaths.toList else [])
  let mut progress : MultisigProgress := {}
  let mut signatures : List (Bool × Nat × Nat) := []
  let mut titles : List (String × String) := []
  for path in paths do
    let approved := approvals r account psbt path
    let threshold := (account.thresholdOn path).toNat
    signatures := signatures ++ [(path.isRecovery, approved.size, threshold)]
    titles := titles ++ [(signaturesTitle path account, signatureCountIdentifier path)]
    if approved.size ≥ threshold then progress := { progress with complete := true }
    let own := ownSignerPositions w account path
    progress := { progress with phoneHolds := progress.phoneHolds || !own.isEmpty,
                                phoneUnsigned := progress.phoneUnsigned || !own.all approved.contains }
    if let some ledger := ledgerPosition r (account.keysOn path) then
      progress := { progress with ledgerHolds := true, ledgerUnsigned := progress.ledgerUnsigned || !approved.contains ledger }
  -- the other wallets kept here that hold one of the account's keys, each with whether it has signed
  let mut heldKeys : List HeldKey := []
  for h in ← otherHeld env do
    let places := paths.map fun path => (positionsOf h.accountKey account path, approvals r account psbt path)
    if places.any (!·.1.isEmpty) then
      heldKeys := heldKeys ++ [{ walletID := h.id, unsigned := places.any fun (own, approved) => !own.all approved.contains,
                                 slot := h.slot, name := if h.name.isEmpty then s!"Wallet {h.id}" else h.name }]
  let outputs := review.outputs.toList.map fun o =>
    { owned := o.isAccountOwned, amount := natOf o.amount,
      address := (AddressDecoder.address o.scriptPubKey network).getD (hex o.scriptPubKey) : MultisigOutputLine }
  return { outputs, inputTotal := natOf review.inputTotal, fee := natOf review.fee, signatures, signatureTitles := titles,
           progress, heldKeys }

/-- The screen's `install` + `refreshReview`: the PSBT in hand, its v0 text to share, and its review. -/
def present (env : Env) (r : MultisigAccountRecord) (psbt : PSBT) : IO MultisigPSBT := do
  let output := psbt.base64V0.toOption
  try
    return { psbt := psbt.base64, output, screen := some (← signingScreen env r psbt) }
  catch e =>
    return { psbt := psbt.base64, output, screen := none, reviewError := some (toString e) }

/-- `journalPSBT(stage:psbt:)`: only the public PSBT exchanged with other signers. -/
def journalPSBT (env : Env) (stage : String) (psbt : PSBT) : IO Unit :=
  env.journal "psbt.generated"
    [("stage", stage), ("base64", psbt.base64), ("inputCount", toString psbt.inputs.size),
     ("outputCount", toString psbt.outputs.size)]

def parsePSBT (text : String) : IO PSBT :=
  match PSBT.ofBase64 (Wire.trimWhitespace text) with
  | .ok p => pure p
  | .error e => failText (psbtErrorText e)

/-- `createMultisigSpend(record:address:amount:feeRateSatPerVByte:path:)`: one payment, change to the next
change address, on the signers' path or (old enough coins) the recovery path. -/
def createMultisigSpend (env : Env) (a : MultisigApp) (id address : String) (amount : Int) (feeRate : Float)
    (recovery : Bool) : IO MultisigPSBT := do
  let r ← record a id
  let network ← currentNetwork env
  if amount > maximumMoney then failText amountTooLargeText
  let payment ← match Payment.ofAddress (Int64.ofInt amount) (Wire.trimWhitespace address) network with
    | .ok p => pure p
    | .error e => failText (addressErrorText e)
  -- the first thing coin selection refuses (its other errors reach here by name only)
  unless amount > 0 do failText (CoinSelectionError.invalidAmount (Int64.ofInt amount)).description
  let account ← taprootAccount (← accountOf r network) paymentsMadeElsewhereText
  let draws := (← env.deps.random.draw, ← env.deps.random.draw)
  let position ← env.deps.random.changePosition 1
  let psbt ← runMAM (account.createSpend r.utxos #[payment] r.nextChangeIndex feeRate (← chainTip env)
    (if recovery then .recovery else .signers) draws (fun _ => position))
  journalPSBT env "multisig-created" psbt
  present env r psbt

/-- The screen's `refreshReview` for a PSBT already in hand (the account's coins or frontiers moved). -/
def reviewMultisigPSBT (env : Env) (a : MultisigApp) (id text : String) : IO MultisigPSBT := do
  present env (← record a id) (← parsePSBT text)

/-- `combineMultisigSpend(_:with:record:)`: another signer's copy merged (BIP174 combiner), then reviewed. -/
def combine (env : Env) (r : MultisigAccountRecord) (psbt other : PSBT) : IO PSBT := do
  let combined ← match psbt.combined #[other] with
    | .ok c => pure c
    | .error e => failText (psbtErrorText e)
  discard <| reviewSpend env r (← accountOf r (← currentNetwork env)) combined
  return combined

/-- MultisigPSBTView's `addPasted`: a pasted PSBT is combined with the one in hand, or (none in hand) used
once it reviews. -/
def addPastedPSBT (env : Env) (a : MultisigApp) (id : String) (working : Option String) (pasted : String) :
    IO MultisigPSBT := do
  let r ← record a id
  let incoming ← parsePSBT pasted
  let candidate ← match working with
    | some text => combine env r (← parsePSBT text) incoming
    | none =>
      discard <| reviewSpend env r (← accountOf r (← currentNetwork env)) incoming
      pure incoming
  let shown ← present env r candidate
  journalPSBT env "multisig-combined" candidate
  return shown

/-- `signMultisigSpend(_:record:)` (after device authentication, in `perform`): this wallet's script-path
signature on every input. -/
def signMultisigSpend (env : Env) (a : MultisigApp) (id text : String) : IO MultisigPSBT := do
  let r ← record a id
  let w ← needWallet env
  let account ← accountOf r w.network
  let psbt ← parsePSBT text
  let key ← runWM w.multisigSigningKey
  let signed ← runMAM (account.sign psbt key r.utxos (ownedCoordinates r) (← chainTip env) (← env.deps.random.auxRand))
  journalPSBT env "multisig-signed" signed
  present env r signed

/-- `AppModel.feeRate(of:spending:)`: the rate of a spend of known coins; none when an input is not one. -/
def feeRateOf (tx : Transaction) (coins : Array WalletUTXO) : Option Float := do
  let mut inputs : Int := 0
  for input in tx.inputs do
    let coin ← coins.find? (·.outpoint == input.previousOutput)
    inputs := inputs + coin.amount.toInt
  let fee := inputs - tx.outputs.foldl (fun t o => t + o.value.toInt) 0
  let vsize := TransactionBuilder.vsize tx
  guard (fee > 0 && vsize > 0)
  return Float.ofInt fee / vsize.toFloat

/-- `broadcastMultisigSpend(_:record:)`: finalize once enough signatures verify, broadcast, then move the
spent coins in flight and the change to pending, under the spending gate. The txid (display hex). -/
def broadcastMultisigSpend (env : Env) (a : MultisigApp) (id text : String) : IO String := exclusively env do
  let r ← record a id
  let network ← currentNetwork env
  let account ← accountOf r network
  let psbt ← parsePSBT text
  let (_, tx) ← runMAM (account.finalizeSpend psbt r.utxos (ownedCoordinates r) (← chainTip env))
  let txid ← broadcastTx env tx (feeRateOf tx r.utxos)
  let changeIndex ← changeIndexOf account r tx
  try
    a.withStore fun s => do
      let (s', _) ← s.recordSpend a.host.keys a.host.writeData r.id tx changeIndex
        (← RM.io (chainTip env))
      return (s', ())
  catch e =>
    failText (spendNotRecordedText (Winnow.displayHex txid) (toString e))
  env.journal "multisig.spendBroadcast" [("id", r.id), ("txid", Winnow.displayHex txid)]
  return Winnow.displayHex txid

def recoveryPlan : MultisigRecovery → MultisigAccount.RecoveryPlan
  | .fewerSigners t b => .fewerSigners t b.toUInt32
  | .separateKey key b => .separateKeys 1 #[Wire.trimWhitespace key] b.toUInt32

/-- `LedgerActionError.notPaired`. -/
def notPairedText : String := "No Ledger is paired with this account."

def wrongConnectedLedgerText (connected expected : UInt32) : String :=
  s!"The connected Ledger ({Wallet.hex8 connected}) is not the Ledger registered for this account ({Wallet.hex8 expected}). Connect {Wallet.hex8 expected} and try again."

def ledgerQuarantinedText (name : String) (reason : String) : String :=
  s!"Winnow stopped using {name} after a hardware integrity fault ({reason}). Do not approve anything on that Ledger or enter its 24 words into any phone, computer or website. Open Settings → Security → Hardware wallets and keys for recovery steps."

def ledgerIntegrityStopText (reason : String) (quarantined : Bool) (persistFailed : Bool := false) : String :=
  s!"Winnow stopped immediately because the Ledger failed an integrity check ({reason}). " ++
    (if quarantined then "This Ledger has been blocked from further signing in this profile. "
     else if persistFailed then "Winnow could not save the block in this profile, so do not reconnect this Ledger until the signer store issue is resolved. "
     else "") ++
    "Do not approve anything on that Ledger or enter its 24 words into any phone, computer or website."

/-- Refuses to talk to a paired Ledger that Winnow previously quarantined after an integrity fault,
when the phone was locked on launch (`unavailable`), or when `signers.json` is damaged so quarantine
status cannot be verified. -/
def requireUntamperedLedger (a : MultisigApp) (fingerprint : UInt32) : IO Unit := do
  a.signers.readAgainIfUnavailable
  let store ← a.signers.read
  if store.unavailable then
    failText "Unlock Winnow first, then try again."
  if store.isDamaged then
    failText "Your saved signer list could not be read, so Winnow cannot verify whether this Ledger is blocked. Open Settings → Security → Hardware wallets and keys and set the list aside, then pair the Ledger again. A Ledger that Winnow had blocked will no longer be blocked."
  if let some r := store.records.find? (fun r => r.isLedger && r.masterFingerprint == some fingerprint && r.tampered.isSome) then
    if let some reason := r.tampered then
      failText (ledgerQuarantinedText r.name reason)

/-- Handles a `LedgerError`: operational errors surface as `e.description`; active cryptographic or
protocol faults quarantine the paired Ledger (when known), journal the incident, and stop immediately. -/
def stopOnIntegrityFault {α} (env : Env) (a : MultisigApp) (fingerprint? : Option UInt32) (e : LedgerError) : IO α := do
  match e.integrityFault? with
  | none => failText e.description
  | some reason =>
    let (quarantined, persistFailed) ← match fingerprint? with
      | some fp =>
        try
          let ok ← a.withSigners (fun s => s.markTampered a.signers.keys a.signers.writeData fp reason)
          pure (ok, false)
        catch _ => pure (false, true)
      | none => pure (false, false)
    env.journal "ledger.integrityFault"
      ([("reason", reason), ("quarantined", toString quarantined), ("persistFailed", toString persistFailed)] ++
        (fingerprint?.toList.map fun fp => ("fingerprint", Wallet.hex8 fp)))
    failText (ledgerIntegrityStopText reason quarantined persistFailed)

/-- One Ledger connection for `body` (`ledgerConnector.connect()` … `session.close()`). -/
def MultisigApp.withSession {α} (a : MultisigApp) (body : LedgerSession → IO α) : IO α := do
  let session ← (← a.ledger.get)
  try body session finally session.close

/-- One step of a Ledger operation on an open connection; its failure as the Ledger error's text. -/
def runOn {α} (session : LedgerSession) (p : Ledger.Program α) : IO α := do
  match ← (Ledger.Program.runIO session.exchange p).run with
  | .ok v => pure v
  | .error e => failText e.description

/-- One step of a Ledger operation with active hardware-integrity fault detection and quarantine. -/
def runChecked {α} (env : Env) (a : MultisigApp) (fingerprint? : Option UInt32) (session : LedgerSession)
    (p : Ledger.Program α) : IO α := do
  match ← (Ledger.Program.runIO session.exchange p).run with
  | .ok v => pure v
  | .error e => stopOnIntegrityFault env a fingerprint? e

/-- The Ledger with this master fingerprint answered on this device. -/
def MultisigApp.ledgerAnswered (a : MultisigApp) (fingerprint : UInt32) : IO Unit :=
  a.answered.modify fun seen => if seen.contains fingerprint then seen else seen.push fingerprint

/-- `setLedger(id:registration:)` through the store. -/
def setLedger (a : MultisigApp) (id : String) (registration : LedgerRegistration) : IO Unit :=
  a.withStore fun s => do return (← s.setLedger a.host.keys a.host.writeData id registration, ())

/-- `existingOrNewMultisigAccount(name:descriptor:)`. -/
def existingOrNew (env : Env) (a : MultisigApp) (name text : String) : IO MultisigAccountRecord := do
  let id := String.ofList (text.toList.drop (text.length - 8))
  if let some existing := (← a.host.read).record? id then return existing
  addMultisigAccount env a name text

/-! ## Signers (Settings → Security → Hardware wallets and keys) -/

/-- `SignerLabel.fingerprint(of:network:)`: "6824f543", or "?" for text that is not a signer key. -/
def signerFingerprint (key : String) (network : Tx.BitcoinNetwork) : String :=
  match MultisigAccount.signerKey key network with
  | .ok single => match single.origin with
    | some o => Wallet.hex8 o.fingerprint
    | none => "?"
  | .error _ => "?"

/-- `SignerLabel.keysText(_:network:)`. -/
def signerKeysText (r : SignerRecord) (network : Tx.BitcoinNetwork) : String :=
  " · ".intercalate (r.keys.toList.map (signerFingerprint · network))

/-- How a Ledger's key stands, from any active tamper quarantine and the firmware/Bitcoin app on its record
judged by today's floors (a floor raised since the key was read makes the record outdated). -/
def ledgerStanding (firmware : Option SignerFirmware) (tampered : Option String := none) : LedgerStanding :=
  if let some reason := tampered then .tampered reason else
  match firmware with
  | none => .unchecked
  | some f =>
    match Ledger.Firmware.verdictOf f.targetID f.os with
    | .outdated floor => .outdated floor.text
    | osVerdict =>
      let appOutdated := match f.bitcoinApp with
        | some app => !(Ledger.Firmware.bitcoinAppVerdict app).allowsBitcoinApp
        | none => false
      if appOutdated then .appOutdated Ledger.Firmware.bitcoinAppFloor.text
      else match osVerdict with
        | .unlisted | .unreadable => .unjudged
        | .current => if f.keyPredates then .predates else .checked
        | .outdated floor => .outdated floor.text

def firmwareText (f : SignerFirmware) : String :=
  Ledger.Firmware.describeWithApp { targetID := f.targetID, os := f.os } f.bitcoinApp

def signerInfo (r : SignerRecord) (network : Tx.BitcoinNetwork) (elsewhere : Array UInt32 := #[]) : SignerInfo :=
  { id := r.id, isLedger := r.isLedger, name := r.name, keys := r.keys.toList, keysText := signerKeysText r network,
    elsewhere := r.isLedger && r.masterFingerprint.any elsewhere.contains
    standing := ledgerStanding r.firmware r.tampered, firmware := r.firmware.map firmwareText }

/-- `text.split(whereSeparator: \.isWhitespace)`: the keys of a pasted share. -/
def splitKeys (text : String) : List String :=
  let isSpace (c : Char) := Keys.Unicode.isWhitespaceOrNewline c && c.toNat != 0x200B
  (text.split isSpace).toList.map (·.toString) |>.filter (!·.isEmpty)

/-- How long a home screen's firmware answer stands for the key read after it: long enough to open the
Bitcoin app and tap Pair again, short enough that it is the same sitting. The phone cannot tell that the
Ledger that then gives the key is the one that gave the firmware; the person holding both can. -/
def firmwareCheckSeconds : Float := 900

/-- The Bitcoin app is open and no home screen has answered lately. -/
def firmwareFirstText : String :=
  "Winnow reads the Ledger's firmware version before its key. Close the Bitcoin app so the Ledger shows its home screen, then tap Pair."

/-- The firmware passed; the key needs the Bitcoin app. -/
def firmwareCheckedOpenAppText (f : Ledger.DeviceFirmware) : String :=
  s!"{(Ledger.Firmware.verdict f).sentence f} Now open the Bitcoin app (version {Ledger.Firmware.bitcoinAppFloor.text} or later; Bitcoin Test on signet) on the Ledger and tap Pair again."

/-- Checks an already-read Bitcoin app's network match and version against `Firmware.bitcoinAppFloor` (2.6.0). -/
private def checkBitcoinApp (env : Env) (network : Tx.BitcoinNetwork) (app : Ledger.BitcoinApp) :
    IO Ledger.BitcoinApp := do
  let isMainnet := network == .mainnet
  unless Ledger.Firmware.isBitcoinAppForNetwork app.name isMainnet do
    let want := if isMainnet then "Bitcoin" else "Bitcoin Test"
    failText s!"Open the {want} app on the Ledger and try again."
  let verdict := Ledger.Firmware.bitcoinAppVerdict app.version
  env.journal "ledger.bitcoinAppRead"
    [("app", app.name), ("version", app.version), ("accepted", toString verdict.allowsBitcoinApp)]
  unless verdict.allowsBitcoinApp do failText (verdict.bitcoinAppSentence app)
  return app

/-- Reads and checks the Ledger's open Bitcoin app (`0xB0 0x01`) for `network` and version `>= 2.6.0`
before registering a policy, verifying an address, or signing a PSBT. -/
private def requireBitcoinApp (env : Env) (a : MultisigApp) (fingerprint? : Option UInt32)
    (network : Tx.BitcoinNetwork) (session : LedgerSession) : IO Ledger.BitcoinApp := do
  let app ← runChecked env a fingerprint? session Ledger.Client.readBitcoinApp
  checkBitcoinApp env network app

/-- `pairLedger(name:)`: reads the Ledger's signer key over Bluetooth and files it under `name` among this
phone's signers, for the account builder and the Join screen's member share. Nothing is registered on
the Ledger until an account uses it. Pairing the same Ledger again renames it.

Not from upstream: the OS firmware is read first from the Ledger's home screen (`Winnow.Ledger.Firmware`),
then the open Bitcoin app version (`>= 2.6.0`) is checked before filing the key. A Ledger whose OS or
Bitcoin app is too old gives no key. On a real Ledger this is two taps: the home screen answers the
first, the Bitcoin app the second. -/
def pairLedger (env : Env) (a : MultisigApp) (name : String) : IO SignerRecord := do
  unless (DisplayName.normalized name).isSome do
    failText (SignerStorageError.invalidState "a signer needs a short, single-line name").description
  a.signers.readAgainIfUnavailable
  let preStore ← a.signers.read
  if preStore.unavailable then
    failText "Unlock Winnow first, then try again."
  if preStore.isDamaged then
    failText "Your saved signer list could not be read, so Winnow cannot verify whether this Ledger is blocked. Open Settings → Security → Hardware wallets and keys and set the list aside, then pair the Ledger again. A Ledger that Winnow had blocked will no longer be blocked."
  let network ← currentNetwork env
  let now ← referenceDateNow
  let (firmware, bitcoinApp, expression, fingerprint) ← a.withSession fun session => do
    -- the firmware first: from the home screen now, or as the home screen gave it a little while ago
    let (firmware, appFromRead) ← match ← runChecked env a none session Ledger.Client.readFirmware with
      | .home f =>
        let verdict := Ledger.Firmware.verdict f
        env.journal "ledger.firmwareRead" [("firmware", Ledger.Firmware.describe f), ("accepted", toString verdict.allowsPairing)]
        unless verdict.allowsPairing do failText (verdict.sentence f)
        a.firmwareChecked.set (some (f, now))
        pure (f, none)
      | .inApp appName appVersion =>
        match ← a.firmwareChecked.get with
        | some (f, checkedAt) =>
          if checkedAt ≤ now && now - checkedAt ≤ firmwareCheckSeconds then
            unless Ledger.Firmware.isBitcoinAppName appName do failText (firmwareCheckedOpenAppText f)
            let app ← checkBitcoinApp env network { name := appName, version := appVersion }
            pure (f, some app)
          else failText firmwareFirstText
        | none => failText firmwareFirstText
    -- then the key, which only the Bitcoin app gives
    let (expression, fingerprint) ← match ← (Ledger.Program.runIO session.exchange (Ledger.Multisig.signerExpression network)).run with
      | .ok r => pure r
      | .error .appNotOpen => failText (firmwareCheckedOpenAppText firmware)
      | .error e => stopOnIntegrityFault env a none e
    -- when the home screen answered first and the simulator opened the Bitcoin app automatically,
    -- check the Bitcoin app version now before filing the key (fingerprint is still unverified here)
    let app ← match appFromRead with
      | some app => pure app
      | none => requireBitcoinApp env a none network session
    pure (firmware, app, expression, fingerprint)
  requireUntamperedLedger a fingerprint
  let id ← uuidString
  a.ledgerAnswered fingerprint
  let read : SignerFirmware :=
    { targetID := firmware.targetID, os := firmware.os, bitcoinApp := some bitcoinApp.version, checkedAt := now }
  let record ← a.withSigners fun s =>
    s.addLedger a.signers.keys a.signers.writeData name expression fingerprint id now (some read)
  env.journal "signer.ledgerPaired" [("id", record.id), ("fingerprint", Wallet.hex8 fingerprint)]
  return record

/-- `addSignerKeys(name:text:)`: keys someone sent as one signer: a single key, or a phone's pasted
together with its Ledger's, which then count as one member. -/
def addSignerKeys (env : Env) (a : MultisigApp) (name text : String) : IO SignerRecord := do
  let keys := splitKeys text
  if keys.isEmpty then failText (SignerStorageError.invalidState "paste at least one key").description
  let network ← currentNetwork env
  for key in keys do discard <| runMAM (MultisigAccount.signerKey key network)
  let id ← uuidString
  let addedAt ← referenceDateNow
  a.withSigners fun s => s.addKeys a.signers.keys a.signers.writeData name keys.toArray id addedAt

def renameSigner (a : MultisigApp) (id name : String) : IO Unit :=
  a.withSigners fun s => do return (← s.rename a.signers.keys a.signers.writeData id name, ())

def removeSigner (a : MultisigApp) (id : String) : IO Unit :=
  a.withSigners fun s => do return (← s.remove a.signers.keys a.signers.writeData id, ())

/-- `pairedLedgers(in:)`: the paired Ledgers holding a key of `account`. -/
def pairedLedgers (signers : Array SignerRecord) (account : MultisigAccount) : Array SignerRecord :=
  signers.filter fun r => r.isLedger && (r.masterFingerprint.any (Ledger.Multisig.hasLedgerSigner account ·))

/-- `pairedLedgers` for an account of either kind: none for a SegWit v0 account, which no Ledger signs for
from here. -/
def pairedLedgersOf (signers : Array SignerRecord) (account : AnyMultisigAccount) : Array SignerRecord :=
  match account.taproot? with
  | some taproot => pairedLedgers signers taproot
  | none => #[]

/-- `signerNames(for:)`: what to call each key of an account, by fingerprint: a paired Ledger's or a saved
signer's name, or "Ledger" for the registered device when it is not in the list. -/
def signerNames (signers : Array SignerRecord) (r : MultisigAccountRecord) (network : Tx.BitcoinNetwork) :
    List (UInt32 × String) := Id.run do
  let mut names : List (UInt32 × String) := []
  let put (names : List (UInt32 × String)) (fp : UInt32) (n : String) := (fp, n) :: names.filter (·.1 != fp)
  if let some l := r.ledger then names := put names l.masterFingerprint "Ledger"
  for signer in signers do
    for key in signer.keys do
      if let .ok single := MultisigAccount.signerKey key network then
        if let some o := single.origin then names := put names o.fingerprint signer.name
  return names

/-- `LedgerActionError.oneLedgerPerAccount`. -/
def oneLedgerPerAccountText : String :=
  "Winnow registers one of this phone's Ledgers per account. Put one Ledger in it, or build the account from another phone."

/-- The builder's members as `MultisigAccount.Member`s: keys trimmed, empty members dropped, each member's
threshold at most its key count (all of them when none is given). -/
def builderMembers (members : List (List String × Option Nat)) : Array MultisigAccount.Member :=
  members.toArray.filterMap fun (keys, t) =>
    let keys := (keys.map Wire.trimWhitespace).filter (!·.isEmpty)
    if keys.isEmpty then none else some { keys := keys.toArray, threshold := (min (t.getD keys.length) keys.length : Nat) }

/-- `createMultisigAccount(name:threshold:members:recovery:)`: the account builder over members, each one
signer's keys (this phone's own wherever the user put it, a Ledger's, a key someone sent, or several keys
that sign together); a member of more than one key makes the account nested. An account naming a Ledger
key must fit a Ledger's policy and carry a name a Ledger can show; at most one of this phone's paired
Ledgers per account. The paired Ledger registers it afterwards (`registerPairedLedger`). -/
def createMultisigAccount (env : Env) (a : MultisigApp) (name : String) (threshold : Nat)
    (members : List (List String × Option Nat)) (recovery : Option MultisigRecovery) : IO MultisigAccountRecord := do
  let some name := DisplayName.normalized name | failText invalidNameText
  let w ← needWallet env
  let descriptor ← runMAM (MultisigAccount.makeNestedDescriptor (builderMembers members) threshold
    (recovery.map recoveryPlan) w.network)
  -- the builder makes Taproot accounts only
  let account ← taprootAccount (← multisigAccountValidating w descriptor.serialized) noLedgerForAccountText
  -- a Ledger shows the name and registers the policy, whoever's Ledger it is
  if Ledger.Multisig.namesALedgerKey account then
    unless Ledger.WalletPolicy.isValidName name do failText invalidNameText
    if let .error e := Ledger.WalletPolicy.ofAccount name account then failText e.description
  let matchedLedgers := pairedLedgers (← a.signers.all) account
  unless matchedLedgers.size ≤ 1 do failText oneLedgerPerAccountText
  for l in matchedLedgers do
    if let some reason := l.tampered then
      failText (ledgerQuarantinedText l.name reason)
  existingOrNew env a name descriptor.serialized

/-- `registerLedger(record:)`: registers the account on the Ledger connected now, which must hold one of
its keys: the Ledger shows the policy, the user approves it there, and it must derive the phone's first
address. -/
def registerLedger (env : Env) (a : MultisigApp) (id : String) : IO MultisigAccountRecord := do
  let r ← record a id
  unless Ledger.WalletPolicy.isValidName r.name do failText invalidNameText
  let network ← currentNetwork env
  let account ← taprootAccount (← accountOf r network) noLedgerForAccountText
  let registration ← a.withSession fun session => do
    discard <| requireBitcoinApp env a none network session
    let fingerprint ← runChecked env a none session Ledger.Client.masterFingerprint
    requireUntamperedLedger a fingerprint
    runChecked env a (some fingerprint) session (Ledger.Multisig.register account r.name fingerprint)
  a.ledgerAnswered registration.masterFingerprint
  setLedger a r.id registration
  env.journal "multisig.ledgerRegistered" [("id", r.id)]
  record a id

/-- `registerPairedLedger(record:)`: an account just built or joined, registered on this phone's paired
Ledger when one holds a key of it; none when no paired Ledger is in the account (or it is registered). -/
def registerPairedLedger (env : Env) (a : MultisigApp) (id : String) : IO (Option MultisigAccountRecord) := do
  let r ← record a id
  let account ← accountOf r (← currentNetwork env)
  if r.ledger.isSome || (pairedLedgersOf (← a.signers.all) account).isEmpty then return none
  return some (← registerLedger env a id)

/-- The builder's and Join's Ledger step: the paired Ledger's name and the registration's outcome (its
failure as the text the screen shows); none when no paired Ledger holds a key of the account. -/
def registerAfterSaving (env : Env) (a : MultisigApp) (r : MultisigAccountRecord) :
    IO (Option (Except String String)) := do
  let account ← accountOf r (← currentNetwork env)
  let some ledger := (pairedLedgersOf (← a.signers.all) account)[0]? | return none
  if r.ledger.isSome then return none
  try
    discard <| registerPairedLedger env a r.id
    return some (.ok ledger.name)
  catch e => return some (.error (toString e))

/-- `verifyLedgerAddress(record:index:)`: shows the address at `index` on the Ledger, which must be the
one this phone derives. -/
def verifyLedgerAddress (env : Env) (a : MultisigApp) (id : String) (index : Nat) : IO String := do
  let r ← record a id
  let some registration := r.ledger | failText notPairedText
  requireUntamperedLedger a registration.masterFingerprint
  let network ← currentNetwork env
  let account ← taprootAccount (← accountOf r network) noLedgerForAccountText
  let address ← a.withSession fun session => do
    discard <| requireBitcoinApp env a none network session
    let fp ← runChecked env a none session Ledger.Client.masterFingerprint
    unless fp == registration.masterFingerprint do
      failText (wrongConnectedLedgerText fp registration.masterFingerprint)
    runChecked env a (some registration.masterFingerprint) session
      (Ledger.Multisig.displayAddress account registration 0 index.toUInt32)
  a.ledgerAnswered registration.masterFingerprint
  return address

def signErrorText : Ledger.SignError → String
  | .ledger e => e.description
  | .psbt e => psbtErrorText e
  | .signing e => namedText e.name

/-- `signMultisigSpendWithLedger(_:record:)`: the phone reviews the spend first; the Ledger then shows it
on its own screen and adds a signature this phone keeps only once it verifies. -/
def signMultisigSpendWithLedger (env : Env) (a : MultisigApp) (id text : String) : IO MultisigPSBT := do
  let r ← record a id
  let some registration := r.ledger | failText notPairedText
  requireUntamperedLedger a registration.masterFingerprint
  let network ← currentNetwork env
  let account ← accountOf r network
  let taproot ← taprootAccount account noLedgerForAccountText
  let psbt ← parsePSBT text
  discard <| reviewSpend env r account psbt
  let signed ← a.withSession fun session => do
    discard <| requireBitcoinApp env a none network session
    let fp ← runChecked env a none session Ledger.Client.masterFingerprint
    unless fp == registration.masterFingerprint do
      failText (wrongConnectedLedgerText fp registration.masterFingerprint)
    match ← runChecked env a (some registration.masterFingerprint) session
        (Ledger.Multisig.sign psbt taproot registration) with
    | .ok (signed, _) => pure signed
    | .error (.ledger e) => stopOnIntegrityFault env a (some registration.masterFingerprint) e
    | .error e => failText (signErrorText e)
  a.ledgerAnswered registration.masterFingerprint
  discard <| reviewSpend env r account signed
  journalPSBT env "multisig-ledger-signed" signed
  present env r signed

/-- `MultisigAccountView.recoveryText`: "after 4320 blocks: any 1 of the signers", or "… the recovery key";
"… any 2 of the members" in the count of the policy line above it, or, for several leaves that are not a
group of those members, "… any of 2 recovery groups", the groups the signing screen shows. -/
def recoveryText (r : MultisigAccount.Recovery) (account : MultisigAccount) : String :=
  if let some count := account.recoveryMemberCount then s!"after {r.blocks} blocks: any {count} of the members" else
  if account.recoveryLeaves.size > 1 then s!"after {r.blocks} blocks: any of {account.recoveryLeaves.size} recovery groups" else
  let signerKeys := account.signers.filterMap fun s => (MultisigAccount.extendedKey? s).map (·.1.publicKey)
  let reused := r.keys.all fun k => match MultisigAccount.extendedKey? k with
    | some (x, _) => signerKeys.contains x.publicKey
    | none => false
  let who := if reused then s!"any {r.threshold} of the signers"
    else if r.keys.size == 1 then "the recovery key" else s!"{r.threshold} of {r.keys.size} recovery keys"
  s!"after {r.blocks} blocks: {who}"

def recoveryOnlyText : String :=
  "This phone is not one of the signers. Its key is only on the recovery path, so it cannot spend until the delay has passed."

/-- MultisigAddView's `validation`: the pasted text read as an account for this phone. The policy line is the
signers' alone, so the recovery path is said beside it (who can spend after how long: a key of someone else's
after one block is not "2 of 3"), and so is a phone that is on that path only. -/
def checkMultisigDescriptor (env : Env) (a : MultisigApp) (text : String) : IO MultisigCheck := do
  let w ← needWallet env
  let account ← multisigAccountValidating w text
  let signs := (walletAccountKey? w).any account.signs
  return { policy := account.policySummary, firstAddress := (account.address 0).toOption,
           ledgerName := (pairedLedgersOf (← a.signers.all) account)[0]?.map (·.name),
           recovery := account.taproot?.bind fun taproot => taproot.recovery.map (recoveryText · taproot),
           warning := if signs then none else some recoveryOnlyText }

/-! ## Drafts: a spend collecting signatures (AppModel.swift d2ca878, "Drafts") -/

/-- `MultisigActionError` cases of #259. -/
def draftInProgressText : String :=
  "This account has a payment awaiting signatures. Finish or discard it under Activity before starting another."
def noDraftText : String := "This account has no payment awaiting signatures."
def draftMismatchText : String := "That PSBT is for a different payment than the one awaiting signatures."
def silentPaymentUnsupportedText : String :=
  "A silent payment code cannot be paid from a multisig account. Pay it from the wallet, or ask for an address."
def notInFlightText : String := "This payment is not waiting to be confirmed."

def draftError {α} (e : WalletError ⊕ PSBTError) : IO α :=
  match e with
  | .inl w => failText w.description
  | .inr p => failText (psbtErrorText p)

/-- The account's draft as a PSBT (`multisigDraft(for:)`). -/
def draftPSBT (r : MultisigAccountRecord) : IO (MultisigSpendDraft × PSBT) := do
  let some d := r.draft | failText noDraftText
  match d.psbt with
  | .ok p => return (d, p)
  | .error e => draftError e

/-- `setDraft` through the store. -/
def fileDraft (a : MultisigApp) (id : String) (draft : Option MultisigSpendDraft) : IO Unit :=
  a.withStore fun s => do return (← s.setDraft a.host.keys a.host.writeData id draft, ())

/-- A draft of `psbt` in the BIP174 v0 envelope (`MultisigSpendDraft.ofPSBT`; upstream wrote v2, fixed
upstream bug 1), keeping who it pays and when it started. -/
def draftOf (psbt : PSBT) (createdAtHeight : UInt32) (personID : Option String) (paymentIndex : Option UInt32) :
    IO MultisigSpendDraft :=
  match MultisigSpendDraft.ofPSBT psbt createdAtHeight personID paymentIndex with
  | .ok d => pure d
  | .error e => failText (psbtErrorText e)

/-- `updateMultisigDraft(_:record:)`: the draft's PSBT replaced by a copy that gained signatures. -/
def updateDraft (env : Env) (a : MultisigApp) (r : MultisigAccountRecord) (psbt : PSBT) : IO Unit := do
  let previous := r.draft
  let height := (previous.map (·.createdAtHeight)).getD (← chainTip env)
  let d ← draftOf psbt height (previous.bind (·.personID)) (previous.bind (·.paymentIndex))
  fileDraft a r.id (some d)

/-- The PSBT of a new spend from the account (`createMultisigSpend(record:address:amount:feeRateSatPerVByte:path:)`),
refused while the account already has a draft: a second spend would take the same coins. -/
def newSpendPSBT (env : Env) (r : MultisigAccountRecord) (address : String) (amount : Int) (feeRate : Float)
    (recovery : Bool) : IO PSBT := do
  if r.draft.isSome then failText draftInProgressText
  let network ← currentNetwork env
  if amount > maximumMoney then failText amountTooLargeText
  let payment ← match Payment.ofAddress (Int64.ofInt amount) (Wire.trimWhitespace address) network with
    | .ok p => pure p
    | .error e => failText (addressErrorText e)
  unless amount > 0 do failText (CoinSelectionError.invalidAmount (Int64.ofInt amount)).description
  let account ← taprootAccount (← accountOf r network) paymentsMadeElsewhereText
  let draws := (← env.deps.random.draw, ← env.deps.random.draw)
  let position ← env.deps.random.changePosition 1
  let psbt ← runMAM (account.createSpend r.utxos #[payment] r.nextChangeIndex feeRate (← chainTip env)
    (if recovery then .recovery else .signers) draws (fun _ => position))
  journalPSBT env "multisig-created" psbt
  return psbt

/-- `previewSend(from:destination:amount:priority:override:)` (and `previewSend(to:…from:)`): a payment from
a multisig account, reviewed like a wallet send through the same gate (override band, relay fee, the live
floors): the PSBT this phone builds fixes the inputs, outputs and fee, and the review shows them. Refused
while the account has a draft, and for a silent payment code, which no account can pay. -/
def previewAccountSend (env : Env) (a : MultisigApp) (inputs : SendInputs) : IO Preview := do
  let some id := inputs.accountID | failWith .sendReviewChanged
  let r ← record a id
  if r.draft.isSome then failText draftInProgressText
  if let some o := parseRateMilli inputs.override then
    unless FeePolicy.acceptsRate (rateOfMilli o) do failText (CoinSelectionError.invalidFeeRate (rateOfMilli o)).description
  let resolution ← resolveFee env inputs.priority (parseRateMilli inputs.override)
  requireRelayFee resolution.rate resolution.clampedFloor
  requireRelayFloors env resolution.rate
  let (destination, recipient) ← match inputs.personID with
    | some pid => do
      let (address, index, rec) ← env.hooks.personPayment pid
      pure (address, some (pid, index, rec))
    | none => pure (inputs.destination.trimAscii.copy, none)
  if SilentPaymentAddress.looksLikeCode destination then failText silentPaymentUnsupportedText
  if Keys.SilentPaymentPairing.looksLikeCardCode destination then failText Wallet.cardCodeInSendText
  if Keys.SilentPaymentPairing.looksLikeCardAddress destination then failText Wallet.cardAddressAloneText
  let network ← currentNetwork env
  let amount := inputs.amount.trimAscii.copy.toNat?.getD 0
  let payment ← match Payment.ofAddress (← satsOf amount) destination network with
    | .ok p => pure p
    | .error e => failText (addressErrorText e)
  let psbt ← newSpendPSBT env r destination amount resolution.rate inputs.recovery
  let account ← accountOf r network
  let review ← reviewSpend env r account psbt
  let unsigned ← match psbt.unsignedTransaction with
    | .ok t => pure t
    | .error e => failText (psbtErrorText e)
  let changeScript ← runMAM (account.scriptPubKey r.nextChangeIndex AddressChain.change.rawValue)
  let change : Option Payment := (unsigned.outputs.find? (·.scriptPubKey == changeScript)).map fun o =>
    { amount := o.value, scriptPubKey := o.scriptPubKey }
  let phase ← updateSyncPhase env
  let summary : Preview :=
    { destination, amount, fee := natOf review.fee, feeRateMilli := milliOf resolution.rate,
      inputCount := unsigned.inputs.size, change := change.map (natOf ·.amount),
      locktimeLagsTip := phase.headerTipMayLagNetwork, recipient := recipient.map fun (_, _, rec) => rec,
      account := some { id := r.id, name := r.name, threshold := account.threshold.toNat,
                        signerCount := account.signers.size, psbt := psbt.base64,
                        recovery := inputs.recovery } }
  let sendReview : SendReview :=
    { inputs, summary, payments := #[payment], feeRate := resolution.rate, fee := review.fee,
      changeAmount := change.map (·.amount), selected := unsigned.inputs.map (·.previousOutput), change,
      recipient := recipient.map fun (pid, index, rec) => (pid, if rec.derivesFreshAddresses then some index else none) }
  env.modify fun c => { c with reviews := ((c.reviews.filter (·.inputs != inputs)).push sendReview).extract 0 16 }
  return summary

/-- `signMultisigSpend(_:record:)` on a PSBT in hand: this wallet's script-path signature on every input. -/
def signWithPhone (env : Env) (r : MultisigAccountRecord) (psbt : PSBT) : IO PSBT := do
  let w ← needWallet env
  let account ← accountOf r w.network
  let key ← runWM w.multisigSigningKey
  let signed ← runMAM (account.sign psbt key r.utxos (ownedCoordinates r) (← chainTip env) (← env.deps.random.auxRand))
  journalPSBT env "multisig-signed" signed
  return signed

/-- `signAndDraftMultisigSpend(preview:)` after device authentication ("Sign and continue"): the PSBT in hand
must be the one reviewed (same inputs, outputs and fee: the `authorizes` gate on the unsigned
transaction); this phone signs it and files it as the account's draft, where the other signatures are
collected. The account's id. -/
def signAndDraft (env : Env) (a : MultisigApp) (inputs : SendInputs) (p : Preview) : IO String := do
  let some source := p.account | failWith .sendReviewChanged
  let c ← env.get
  let some review := c.reviews.find? (fun rv => rv.inputs == inputs && sameSummary rv.summary p) | failWith .sendReviewChanged
  let r ← record a source.id
  if r.draft.isSome then failText draftInProgressText
  let psbt ← parsePSBT source.psbt
  let unsigned ← match psbt.unsignedTransaction with
    | .ok t => pure t
    | .error e => failText (psbtErrorText e)
  unless review.authorizesTransaction unsigned review.fee review.changeAmount do failWith .sendReviewChanged
  -- the open wallet signs when one of the account's keys is its own; where none is (an account another
  -- wallet's key is in), the payment is filed as it is and signed on its page, by whichever wallet holds a key
  let w ← needWallet env
  let account ← accountOf r w.network
  let signed ← if (walletAccountKey? w).any account.includes then signWithPhone env r psbt else pure psbt
  let d ← draftOf signed (← chainTip env) (review.recipient.map (·.1)) (review.recipient.bind (·.2))
  fileDraft a r.id (some d)
  env.modify fun c => { c with reviews := c.reviews.filter (·.inputs != inputs) }
  env.journal "multisig.draftStarted" [("id", r.id), ("txid", Winnow.displayHex unsigned.txid)]
  return r.id

/-- The draft signed by this phone (after device authentication). -/
def signDraft (env : Env) (a : MultisigApp) (id : String) : IO Unit := do
  let r ← record a id
  let (_, psbt) ← draftPSBT r
  updateDraft env a r (← signWithPhone env r psbt)

def notHeldText : String := "That wallet is not kept on this device."

/-- `Backend.handOverDraft`: the payment being collected goes, as it is, to the same account in another wallet
kept on this device, which holds one of its keys: switched to, that wallet adds its own signature with its own
key. Whether the wallet is kept here and its key is one of the account's is checked first; no key is read. -/
def handOverDraft (env : Env) (a : MultisigApp) (id slot : String) : IO Unit := do
  let w ← needWallet env
  let r ← record a id
  unless r.draft.isSome do failText "There is no payment to hand over."
  let some h := (← otherHeld env).find? (·.slot == slot) | failText notHeldText
  let account ← accountOf r w.network
  unless account.includes h.accountKey do failText notASignerText
  let some n := (← env.get).network | failWith .noWallet
  let other ← env.hooks.multisigAt n h.dir
  other.handOver r
  env.journal "multisig.handedOver" [("id", r.id), ("walletID", h.id)]

/-- The draft signed by the Ledger (`signMultisigSpendWithLedger` then `updateMultisigDraft`). -/
def signDraftWithLedger (env : Env) (a : MultisigApp) (id : String) : IO Unit := do
  let r ← record a id
  let (_, psbt) ← draftPSBT r
  let signed ← signMultisigSpendWithLedger env a id psbt.base64
  updateDraft env a r (← parsePSBT signed.psbt)

/-- `adoptMultisigDraft(_:record:)`: a pasted co-signer's PSBT, combined into the draft when the account has
one (it must be the same transaction), adopted as the draft when it has none. -/
def adoptDraft (env : Env) (a : MultisigApp) (id text : String) : IO Unit := do
  let r ← record a id
  let pasted ← parsePSBT text
  let combined ← match r.draft with
    | some _ =>
      let (_, current) ← draftPSBT r
      let same := match current.unsignedTransaction, pasted.unsignedTransaction with
        | .ok x, .ok y => x.txid == y.txid
        | _, _ => false
      unless same do failText draftMismatchText
      combine env r current pasted
    | none =>
      discard <| reviewSpend env r (← accountOf r (← currentNetwork env)) pasted
      pure pasted
  updateDraft env a r combined
  journalPSBT env "multisig-combined" combined

/-- `discardMultisigDraft(record:)`. -/
def discardDraft (env : Env) (a : MultisigApp) (id : String) : IO Unit := do
  fileDraft a id none
  env.journal "multisig.draftDiscarded" [("id", id)]

/-- A new unsigned spend filed as the draft (the backend test's Ledger-first leg; the app spends from Send). -/
def createDraft (env : Env) (a : MultisigApp) (id address : String) (amount : Int) (feeRate : Float) (recovery : Bool) :
    IO Unit := do
  let r ← record a id
  let psbt ← newSpendPSBT env r address amount feeRate recovery
  updateDraft env a r psbt

/-- `broadcastMultisigDraft(record:)`: finalizes and broadcasts the draft once enough signatures verify, then
moves the person's address index past the one it paid. The txid (display hex). -/
def broadcastDraft (env : Env) (a : MultisigApp) (id : String) : IO String := do
  let r ← record a id
  let (d, psbt) ← draftPSBT r
  let txid ← broadcastMultisigSpend env a id psbt.base64
  if let (some person, some index) := (d.personID, d.paymentIndex) then
    env.hooks.advancePersonIndex person index
    env.journal "person.paid" [("personID", person), ("paymentIndex", toString index), ("txid", txid)]
  return txid

/-- `rebroadcastMultisigSpend(record:txid:)`: announces again a spend no block has taken, from the bytes the
account kept (after a restore the broadcaster has none of its own). -/
def rebroadcastSpend (env : Env) (a : MultisigApp) (id txid : String) : IO Unit := do
  let r ← record a id
  let raw := ofDisplayHex! txid
  let some spend := r.inFlight.find? (·.txid == raw) | failText notInFlightText
  let tx ← match spend.transaction with
    | .ok t => pure t
    | .error (.inl e) => failText e.description
    | .error (.inr n) => failText (namedText n)
  discard <| broadcastTx env tx (feeRateOf tx r.allUtxos)
  env.journal "multisig.rebroadcast" [("id", id), ("txid", txid)]

/-- `abandonMultisigSpend(record:txid:)`: its coins are the account's again and the broadcaster stops
announcing it. -/
def abandonSpend (env : Env) (a : MultisigApp) (id txid : String) : IO Unit := do
  let raw := ofDisplayHex! txid
  a.withStore fun s => do return (← s.abandonSpend a.host.keys a.host.writeData id raw, ())
  if let some s := (← env.get).stack then
    try runNet (s.broadcaster.cancel raw) catch _ => pure ()
  env.journal "multisig.spendAbandoned" [("id", id), ("txid", txid)]

/-- An account's draft reviewed (`draftRow(for:)` and the collection screen's review), cached until the
draft, the tip, the coins or the wallets (`openSerials`) change. -/
def draftDetails (env : Env) (a : MultisigApp) (r : MultisigAccountRecord) : IO (Option DraftDetails) := do
  let some d := r.draft | return none
  let serials ← openSerials env
  let tip ← chainTip env
  let key := s!"{r.id}|{serials}|{d.psbtBase64}|{tip}|{r.nextChangeIndex}|" ++
    ",".intercalate (r.utxos.toList.map fun u => s!"{hex u.txid}:{u.vout}@{u.height}")
  if let some (_, cached) := (← a.draftCache.get).find? (·.1 == key) then return some cached
  let details ← compute d
  a.draftCache.modify fun c => ((c.filter fun (k, _) => !k.startsWith s!"{r.id}|").push (key, details)).extract 0 64
  return some details
where
  compute (d : MultisigSpendDraft) : IO DraftDetails := do
    let base : MultisigDraftInfo := { psbt := d.psbtBase64, txid := "" }
    let psbt ← match d.psbt with
      | .ok p => pure p
      | .error (.inl e) => return { info := { base with reviewError := some e.description } }
      | .error (.inr e) => return { info := { base with reviewError := some (psbtErrorText e) } }
    let unsigned ← match psbt.unsignedTransaction with
      | .ok t => pure t
      | .error e => return { info := { base with reviewError := some (psbtErrorText e) } }
    let base := { base with txid := Winnow.displayHex unsigned.txid }
    try
      let screen ← signingScreen env r psbt
      let account ← accountOf r (← currentNetwork env)
      let review ← reviewSpend env r account psbt
      -- the leaf to show: the one needing the fewest further signatures (fixed upstream bug 2)
      let best := bestLeafSignatures (screen.signatures.map fun (_, approved, threshold) => (approved, threshold))
      let signatures := match best with
        | some (approved, threshold) => s!"{approved} of {threshold}"
        | none => s!"0 of {account.threshold}"
      let mut outputs : HistoryEntry.Outputs := {}
      let mut change : Int64 := 0
      for h : vout in [0:unsigned.outputs.size] do
        let o := unsigned.outputs[vout]
        if !(o.value > 0) then continue
        if (review.outputs[vout]?.map (·.isAccountOwned)) == some true then
          outputs := { outputs with change := outputs.change.push vout.toUInt32 }
          change := change + o.value
        else
          outputs := { outputs with external := outputs.external.push { vout := vout.toUInt32, amount := o.value, scriptPubKey := o.scriptPubKey } }
      let entry : HistoryEntry :=
        { txid := unsigned.txid, height := 0, received := change, spent := review.inputTotal, fee := some review.fee,
          rawTransaction := some (unsigned.serialized false), outputs := some outputs }
      return { info := { base with screen := some screen, signatures }, entry := some entry }
    catch e =>
      return { info := { base with reviewError := some (toString e) } }

/-- `refresh()`'s account half (the `multisigSnapshot` hook): the accounts' live balance and the one
Transactions list over the wallet's rows, each account's history and each reviewable draft. -/
def snapshotPayments (a : MultisigApp) (owned : Std.HashSet ByteArray) (net : Tx.BitcoinNetwork)
    (wallet : List HistoryItem) : IO (Int × List DisplayedPayment) := do
  let store ← a.host.read
  -- the open wallet's money: the accounts its key is in (another wallet's are that wallet's)
  let own ← match (← a.env.get) with
    | some env => pure ((← env.get).wallet.bind walletAccountKey?)
    | none => pure none
  let counts (r : MultisigAccountRecord) : Bool := match own, AnyMultisigAccount.parse r.descriptor store.network with
    | some k, .ok account => account.includes k
    | _, _ => true
  let balance := store.records.foldl (fun t r => if counts r then t + r.balance.toInt else t) 0
  let accounts := store.records.toList.map fun r => (r.id, r.name, r.history.toList.map (historyItem · owned net))
  let mut drafts : List DisplayedPayment := []
  if let some env ← a.env.get then
    for r in store.records do
      if let some dd ← draftDetails env a r then
        if let some e := dd.entry then
          drafts := drafts ++ [{ item := historyItem e owned net, source := .draft r.name dd.info.signatures, accountID := some r.id }]
  return (balance, payments wallet accounts drafts)

/-- The store's hooks into the core, the Transactions list among them. -/
def MultisigApp.allHooks (a : MultisigApp) (base : Hooks) : Hooks :=
  { a.hooks base with multisigSnapshot := snapshotPayments a }

/-! ## What the screens show -/

def coinLine (u : WalletUTXO) : String :=
  let txid := String.ofList ((Winnow.displayHex u.txid).toList.take 16)
  s!"{txid}…:{u.vout} · {if u.chain == .change then "change" else "receive"} {u.index} · " ++
    (if u.height == 0 then "pending" else s!"block {u.height}")

/-- `MultisigAccountView.groupText`: "6824f543 (this phone) · 5992698d (Nano X) · 1a2b3c4d (Bob)". -/
def groupText (keys : Array Descriptor.SingleKey) (ownKey : Option ByteArray) (names : List (UInt32 × String)) : String :=
  " · ".intercalate (keys.toList.map fun key =>
    match key.origin with
    | none => "no origin"
    | some o =>
      let fp := Wallet.hex8 o.fingerprint
      let own := match key.base, ownKey with
        | .extended xpub _, some k => xpub.publicKey == k
        | _, _ => false
      if own then fp ++ " (this phone)"
      else match names.lookup o.fingerprint with
        | some n => fp ++ s!" ({n})"
        | none => fp)

/-- `MultisigAccountView.memberText`: a member's keys, "any 2 of: " first when it signs with fewer than all. -/
def memberText (members : MultisigAccount.Members) (i : Nat) (ownKey : Option ByteArray) (names : List (UInt32 × String)) :
    String :=
  let keys := members.groups[i]!
  let prefix_ := if members.thresholds[i]! < keys.size then s!"any {members.thresholds[i]!} of: " else ""
  prefix_ ++ groupText keys ownKey names

/-- A nested account's members section (`groupsSection`): its header and lines. -/
def groupsSection (account : MultisigAccount) (ownKey : Option ByteArray) (names : List (UInt32 × String)) :
    Option String × List String :=
  if !account.isNested then (none, []) else
  match account.members with
  | some members =>
    (some s!"Members · any {members.threshold} of {members.groups.size}",
     (List.range members.groups.size).map (memberText members · ownKey names))
  | none =>
    (some "Ways to spend", account.signersLeaves.toList.map fun l => s!"{l.threshold} of: " ++ groupText l.keys ownKey names)

def info (r : MultisigAccountRecord) (network : Tx.BitcoinNetwork) (signers : Array SignerRecord := #[])
    (ownKey : Option ByteArray := none) : MultisigInfo :=
  let base : MultisigInfo :=
    { id := r.id, name := r.name, descriptor := r.descriptor, balance := r.balance.toInt,
      nextReceiveIndex := r.nextReceiveIndex.toNat,
      trusted := ",".intercalate (r.utxos.toList.map fun u => s!"{hex u.txid}:{u.vout}@{u.height}") ++
        s!"|{r.nextReceiveIndex}|{r.nextChangeIndex}" }
  match AnyMultisigAccount.parse r.descriptor network with
  | .error _ => base
  | .ok account =>
    let names := signerNames signers r network
    let taproot := account.taproot?
    let (membersHeader, memberLines) := match taproot with
      | some taproot => groupsSection taproot ownKey names
      | none => (none, [])
    -- the receive address shown: at the counter, or past an index where the account has no address
    let shown := (MultisigStore.shownReceiveIndex account r).toOption
    { base with
      nextReceiveIndex := (shown.getD r.nextReceiveIndex).toNat
      policy := some account.policySummary
      recovery := taproot.bind fun taproot => taproot.recovery.map (recoveryText · taproot)
      buildsPayments := taproot.isSome
      ledgerFingerprint := r.ledger.map (Wallet.hex8 ·.masterFingerprint)
      ledgerName := r.ledger.map fun l =>
        let fp := Wallet.hex8 l.masterFingerprint
        match names.lookup l.masterFingerprint with
        | some n => s!"{n} · {fp}"
        | none => fp
      needsLedgerRegistration := r.ledger.isNone && taproot.any Ledger.Multisig.namesALedgerKey
      ledgerCaution :=
        let paired : Option SignerRecord := match r.ledger with
          | some l => signers.find? fun s => s.isLedger && s.masterFingerprint == some l.masterFingerprint
          | none => taproot.bind fun t => (pairedLedgers signers t).find? (·.tampered.isSome)
        match r.ledger, paired with
        | some _, _ =>
          let firmware := paired.bind (·.firmware)
          let standing := ledgerStanding firmware (paired.bind (·.tampered))
          if standing.needsAttention then some (standing.caption (firmware.map firmwareText)) else none
        | none, some s =>
          let standing := ledgerStanding s.firmware s.tampered
          if standing.needsAttention then some (standing.caption (s.firmware.map firmwareText)) else none
        | none, none => none
      ledgerTampered :=
        r.ledger.any (fun l =>
          (signers.find? fun s => s.isLedger && s.masterFingerprint == some l.masterFingerprint).any (·.tampered.isSome)) ||
        taproot.any (fun t => (pairedLedgers signers t).any (·.tampered.isSome))
      ledgerAlone := taproot.bind fun taproot =>
        let paired : Option SignerRecord := match r.ledger with
          | some l => signers.find? fun s => s.isLedger && s.masterFingerprint == some l.masterFingerprint
          | none => (pairedLedgers signers taproot)[0]?
        let fp? := (r.ledger.map (·.masterFingerprint)) <|> paired.bind (·.masterFingerprint)
        fp?.bind fun fp =>
          let standing := ledgerStanding (paired.bind (·.firmware)) (paired.bind (·.tampered))
          let urgent := standing.needsAttention
          match Ledger.Multisig.singleDeviceSpend? taproot fp with
          | some none =>
            some (if urgent then
              "One key spends from this account, so the Ledger's key can by itself. Move this account first."
            else
              "The Ledger's key alone can spend from this account without this phone. Require at least 2 keys so a compromised Ledger or hardware implant cannot move funds alone.")
          | some (some blocks) =>
            some (if urgent then
              s!"On the recovery path the Ledger's key alone can spend a coin that has not moved for {blocks} blocks. Move this account first."
            else
              s!"On the recovery path the Ledger's key alone can spend a coin that has not moved for {blocks} blocks, without this phone.")
          | none => none
      isNested := account.isNested, membersHeader, memberLines
      signerExpressions := (taproot.map (·.signerExpressions.toList)).getD []
      threshold := account.threshold.toNat, signerCount := account.signers.size
      receiveAddress := shown.bind fun index => (account.address index).toOption
      coins := r.utxos.toList.map fun u =>
        { amount := natOf u.amount, line := coinLine u,
          recoveryFrom := (taproot.bind (·.recoveryUnlockHeight u)).map (·.toNat) } }

/-- `multisigAccounts`, `multisigStorageNotice` and `multisigKeyExpression()`, recomputed only when they
changed (every account's receive address is a derivation). -/
def overview (env : Env) (a : MultisigApp) : IO MultisigOverview := do
  a.signers.readAgainIfUnavailable
  let serials ← openSerials env
  let store ← a.host.read
  let signers ← a.signers.read
  let key ← match (← env.get).wallet with
    | some w => pure (((← (ownKeyExpression w true).run).toOption))
    | none => pure none
  let ownKey := (← env.get).wallet.bind walletAccountKey? |>.map (·.publicKey)
  let walletKey := (← env.get).wallet.bind walletAccountKey?
  let held ← otherHeld env
  let answered ← a.answered.get
  let k : OverviewKey :=
    { serials, records := store.records, signers := signers.records, notice := ← a.host.notice.get,
      signerNotice := ← a.signers.notice.get, key, tip := ← chainTip env, arriving := ← a.host.arrivingAccounts,
      elsewhere := (← a.elsewhere.get).filter (!answered.contains ·), held := held.map (·.id) }
  -- an account none of whose keys is a wallet's kept on this device: it came from another device, and is
  -- only watched here. One whose key another wallet here holds is signed from its page, with that wallet's key
  let watchOnly (r : MultisigAccountRecord) : Bool :=
    match walletKey, AnyMultisigAccount.parse r.descriptor store.network with
    | some own, .ok account => !account.includes own && !held.any fun h => account.includes h.accountKey
    | _, _ => false
  -- whose key the account holds: the open wallet's (its account, its money), or another's kept here
  let signsHere (r : MultisigAccountRecord) : Bool :=
    match walletKey, AnyMultisigAccount.parse r.descriptor store.network with
    | some own, .ok account => account.includes own
    | _, _ => true
  let signsIn (r : MultisigAccountRecord) : Option String :=
    match AnyMultisigAccount.parse r.descriptor store.network with
    | .ok account => (held.find? fun h => account.includes h.accountKey).map fun h =>
        if h.name.isEmpty then s!"Wallet {h.id}" else h.name
    | .error _ => none
  if let some (k', o) ← a.overviewCache.get then
    if k' == k then return o
  let o : MultisigOverview :=
    { accounts := ← store.records.toList.mapM fun r => do
        return { info r store.network signers.records ownKey with
                 draft := (← draftDetails env a r).map (·.info),
                 inFlight := r.inFlight.toList.map (Winnow.displayHex ·.txid),
                 watchOnly := watchOnly r, signsHere := signsHere r, signsIn := if signsHere r then none else signsIn r },
      notice := k.notice, keyExpression := key,
      ownFingerprint := key.map (signerFingerprint · store.network),
      signers := signers.records.toList.map (signerInfo · store.network k.elsewhere), signerNotice := k.signerNotice,
      arriving := k.arriving.toList.map fun e => { id := e.record.id, name := e.record.name, note := e.note } }
  a.overviewCache.set (some (k, o))
  return o

end WinnowApp.Real
