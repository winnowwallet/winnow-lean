import Std.Sync.Mutex
import Std.Time
import Winnow.IO
import Winnow.Wallet.Wallet
import Winnow.Wallet.FeePolicy
import WinnowApp.Backend
import WinnowApp.Pure
import WinnowApp.Payments

/-! # The real backend: shared state, injected capabilities, error texts

The Swift `AppModel` is a `@MainActor` class whose async methods interleave at every `await`. Here the
backend's own state (wallet, stack, generation, in-flight flags, the reviewed previews) is one `Core`
value behind one `Std.Mutex`; every operation takes the lock only for short reads and claims (copy out,
unlock, do the I/O, lock again and re-check the generation before writing back), which is the actor's
reentrancy. The lock is never held across wallet, pool or file I/O, and never taken twice on a thread.

The `Wallet` actor's own isolation is a second lock (`walletLock`) around each wallet mutation (apply,
commit, record scan height, roll back, remember, receive index); wallet reads are atomic `IO.Ref` reads.

Platform dependencies come in as `Deps`: the secret store (`KeyStore IO`, the Keychain capability on
iOS), the HTTPS fetch (`http.get`), randomness, the wall clock, and the loop intervals. `Hooks` is the
seam for the records half (people, labels), which another module fills in; its defaults are
"nothing stored" or `notPorted`. -/

namespace WinnowApp.Real
open Winnow Winnow.IO Winnow.Net

/-- Network-name bridges between the app's `Network` and WalletCore's. -/
def Network.tx : WinnowApp.Network → Tx.BitcoinNetwork
  | .mainnet => .mainnet | .signet => .signet | .regtest => .regtest

def Network.net : WinnowApp.Network → Net.BitcoinNetwork
  | .mainnet => .mainnet | .signet => .signet | .regtest => .regtest

/-! ## The seam for the records half -/

/-- What an arriving account's row says while the blocks it needs are older than the headers this phone holds:
no scan from here reaches them, and only a later copy from the other device can be caught up from. -/
def waitingForNewerCopyText : String :=
  "Waiting for a newer copy from your other device. Open Winnow there and let it sync."

/-- One run of a bounded scan of blocks `fromHeight … toHeight` for `scripts`, each matched block handed over in
order (`FilterSyncIO.scanRange`, which never moves the forward scan): the last block it reached, and whether
that was the range's end. -/
abbrev RangeScanner := (fromHeight toHeight : UInt32) → Array ByteArray → (Net.BlockMatch → IO Unit) → IO (Option UInt32 × Bool)

/-- This device's header chain, read: the hash of the block at a height, none past its tip or below its start. -/
abbrev ChainHashes := UInt32 → IO (Option ByteArray)

/-- How far below a handed-over height a disagreeing anchor sends the scan back when nothing in the history
names an earlier block: a day of blocks. -/
def anchorRewind : UInt32 := 144

/-- `anchorFork`: the height to roll back to when state that came from elsewhere (a restore, an import, an
account from another device) names a block at `height` that is not this chain's: the lower of
`anchorRewind` below the anchor and the lowest confirmed history entry whose own block is not this chain's
(less one). None when the anchor is this chain's, or cannot be checked yet (the chain is shorter). -/
def anchorFork (blockHash : ChainHashes) (height : UInt32) (anchor : ByteArray) (history : Array HistoryEntry) :
    IO (Option UInt32) := do
  let some ours ← blockHash height | return none
  if ours == anchor then return none
  let mut fork := if height > anchorRewind then height - anchorRewind else 0
  for h in history do
    let some theirs := h.blockHash | continue
    if h.height == 0 || h.height > fork then continue
    if (← blockHash h.height) != some theirs then fork := h.height - 1
  return some fork

/-- Why a wallet's multisig account scripts could not be loaded for a sync pass. -/
inductive WatchScriptsError where
  /-- The account store's key is unavailable right now (e.g. a locked phone during a background launch); retry next pass. -/
  | locked (message : String)
  /-- The account store is damaged or otherwise unreadable until the person intervenes. -/
  | failed (message : String)
  deriving Repr, BEq, Inhabited

def WatchScriptsError.message : WatchScriptsError → String
  | .locked m | .failed m => m

/-- The multisig store of one wallet kept on this device, as a sync pass uses it: the open wallet's through the
hooks below, another's through `Hooks.multisigAt` (its own copy of its directory's file, which refuses once
that wallet is the open one, whose store is then the only one that writes it). -/
structure ProfileMultisig where
  watchScripts : Tx.BitcoinNetwork → IO (Except WatchScriptsError (Array ByteArray)) := fun _ => pure (.ok #[])
  apply : Net.BlockMatch → Tx.BitcoinNetwork → IO (Array ByteArray) := fun _ _ => pure #[]
  rollBack : UInt32 → IO Unit := fun _ => pure ()
  catchUp : Tx.BitcoinNetwork → (frontier : UInt32) → RangeScanner → ChainHashes → IO Unit := fun _ _ _ _ => pure ()
  /-- The accounts as another device had them, taken for what the chain gave them (`headStart`): false, and
  nothing changed, unless every account here is among them and none has a spend of this device's in flight. -/
  headStart : Array MultisigAccountRecord → IO Bool := fun _ => pure false
  /-- The accounts as a backup carries them. -/
  backup : IO (Array MultisigAccountRecord) := pure #[]
  /-- An account with the payment being collected (`handOverDraft`): its draft put in place, or the account
  filed whole where it is not yet (the scan the two wallets share has it as current). -/
  handOver : MultisigAccountRecord → IO Unit := fun _ => pure ()
  deriving Inhabited

/-- What the core needs from people and labels (the records half plugs these in). -/
structure Hooks where
  /-- `configurePeople` (and the receive labels) for the network's directory: `some message` when a
  store is damaged. -/
  configure : WinnowApp.Network → (dir : String) → IO (Option String) := fun _ _ => pure none
  /-- `nextPaymentAddress(for:)` of a saved person: address, index, the review's recipient. -/
  personPayment : (personID : String) → IO (String × UInt32 × PreviewRecipient) :=
    fun _ => notPorted "Paying a saved person"
  /-- `advancePersonPaymentIndex(id:past:)` after a send to a person commits. -/
  advancePersonIndex : (personID : String) → UInt32 → IO Unit := fun _ _ => pure ()
  /-- A block paid an issued card (`IssuedCard.index`) in the transaction `txid` (display hex): the payment
  is named as the person's the card was issued for. -/
  cardPayment : (card : UInt32) → (txid : String) → IO Unit := fun _ _ => pure ()
  -- The multisig account store (`MultisigStore`), which the scan, rollbacks, import, export and the
  -- history's ownership read. Without it no account is watched, and a bundle carrying accounts is refused
  -- rather than restored without them.
  /-- `multisigStore.watchScripts(network:)`: every account's receive and change scripts. -/
  multisigWatchScripts : Tx.BitcoinNetwork → IO (Except WatchScriptsError (Array ByteArray)) := fun _ => pure (.ok #[])
  /-- `multisigStore.apply(match:network:)`: the in-flight spends a conflict in the block beat. -/
  multisigApply : Net.BlockMatch → Tx.BitcoinNetwork → IO (Array ByteArray) := fun _ _ => pure #[]
  /-- Before a forward pass from block `frontier`: accounts that arrived from another of the person's devices
  are brought from the block that device had scanned to this phone's own, and then join the watched ones. The
  chain's hashes check the block each came anchored to. -/
  multisigCatchUp : Tx.BitcoinNetwork → (frontier : UInt32) → RangeScanner → ChainHashes → IO Unit := fun _ _ _ _ => pure ()
  /-- `multisigStore.rollBack(to:)`. -/
  multisigRollBack : UInt32 → IO Unit := fun _ => pure ()
  /-- The multisig store of another wallet kept on this network, in its directory, for the sync pass that
  scans for every wallet on the device. -/
  multisigAt : WinnowApp.Network → (dir : String) → IO ProfileMultisig := fun _ _ => pure {}
  /-- What another of the person's devices scanned further, taken by each wallet here (`SyncApp.headStart`),
once the chain has the block it names. -/
  headStart : IO Unit := pure ()
  /-- `ProfileMultisig.headStart` of the open wallet's accounts. -/
  multisigHeadStart : Array MultisigAccountRecord → IO Bool := fun _ => pure false
  /-- `MultisigStore.validate(_:network:)` of a bundle's accounts, before anything is written. -/
  multisigValidate : Array MultisigAccountRecord → Tx.BitcoinNetwork → IO Unit := fun rs _ => do
    unless rs.isEmpty do notPorted "Restoring multisig accounts"
  /-- `multisigStore.restore(_:)`. -/
  multisigRestore : Array MultisigAccountRecord → IO Unit := fun _ => pure ()
  /-- `multisigStore.backupRecords()`. -/
  multisigBackup : IO (Array MultisigAccountRecord) := pure #[]
  /-- `ownedMultisigScripts`: the scripts the accounts watch (a payment to one is not a recipient). -/
  multisigOwnedScripts : IO (Array ByteArray) := pure #[]
  -- The signer list (`SignerStore`), which a bundle carries and an import merges.
  /-- `SignerStore.validateBackup(_:network:)` of a bundle's signers, before anything is written. -/
  signerValidate : Array SignerRecord → Tx.BitcoinNetwork → IO Unit := fun _ _ => pure ()
  /-- `mergeRestoredSigners(_:)`: the phone's own list stays, the bundle's adds what it lacks. -/
  signerMerge : Array SignerRecord → IO Unit := fun _ => pure ()
  /-- `signerStore.backup()`. -/
  signerBackup : IO (Array SignerRecord) := pure #[]
  -- The wallet's quantum-safe locks (`PqsbStore`), which a bundle carries and an import merges into.
  /-- The open wallet's lock records, for a bundle. -/
  locksBackup : IO (Array PqsbLockRecord) := pure #[]
  /-- A bundle's lock records merged into the wallet's own (`PqsbLockRecord.mergeAll`): never written over
  them. Without the lock layer a bundle that carries locks is refused rather than restored without them. -/
  locksRestore : Array PqsbLockRecord → IO Unit := fun rs => do
    unless rs.isEmpty do notPorted "Restoring quantum-safe locks"
  /-- A pass the open wallet was in has scanned as far as it will and recorded where: the locks it watched
  are current to there, and one that is not is looked for by a range scan (`PqsbApp.catchUp`). -/
  locksAfterPass : RangeScanner → IO Unit := fun _ => pure ()
  /-- The open wallet changed or went (`adopt`, `destroyWallet`, a network switch): the iCloud backup
  controller lets go of the old one (`cloudBackups.configure(directory: nil, walletID: nil)`). -/
  walletChanged : IO Unit := pure ()
  /-- `refresh()`'s account half: the accounts' live balance and the one Transactions list
  (`AppModel.payments`) over the wallet's rows, rendered with the scripts the wallet and accounts own. -/
  multisigSnapshot : Std.HashSet ByteArray → Tx.BitcoinNetwork → List HistoryItem → IO (Int × List DisplayedPayment) :=
    fun _ _ wallet => pure (0, payments wallet [] [])

/-- Platform capabilities and tunables, injected (the real backend builds nothing platform-specific). -/
structure Deps where
  keyStore : Keys.KeyStore IO
  fetch : HttpFetch
  random : Randomness := .system
  /-- `PeerPool(peerCount:)` (3 in the app). -/
  peerCount : Nat := 3
  /-- The sync loop's interval (45 s in the app). -/
  syncIntervalMs : Nat := 45_000
  /-- The phase ticker's interval (1 s). -/
  phaseIntervalMs : Nat := 1_000
  /-- How long an import or restore waits for a peer before it reports "public peers unavailable" (60 s in
  the app; cloud-backup-test's offline phones wait 1 s). -/
  importPeerWaitMs : Nat := 60_000
  /-- `CensusCatalog.bundled`: the census list this build ships (mainnet only). -/
  census : IO (Option CensusCatalog) := CensusCatalog.bundled
  /-- The sync stack's parameters in place of the network's (test mode's custom signet). -/
  networkParams : Option NetworkParams := none
  /-- Pinned wallet entropy (test mode); none draws it from `random`. -/
  entropy : Option ByteArray := none
  /-- `e2e?.journal(_:fields:)`: test mode's event journal; a no-op otherwise. -/
  journal : String → List (String × String) → IO Unit := fun _ _ => pure ()
  /-- `TailnetGatewayDiscovery().discover()` for Automatic routing. None never probes and resolves to
  clearnet: tests, and test mode unless `WINNOW_E2E_LIVE_GATEWAYS=1` (a UI journey never depends on the
  developer's tailnet). -/
  discoverGateways : Option (IO PeerGatewayConfiguration) := none
  /-- Runs once `loadPaymentDetails` has the payment's transaction, before it checks that the wallet it asked
  for is still the one open; nothing in the app. backend-test's `paymentRaceFlow` changes the wallet here. -/
  paymentFetched : (txid : String) → IO Unit := fun _ => pure ()
  /-- Runs inside `loadPaymentDetails`'s one locked step, after that check and before the write; nothing in the
  app. backend-test's `paymentRaceFlow` tries a wallet change here, which must wait for the write. -/
  paymentChecked : (txid : String) → IO Unit := fun _ => pure ()
  /-- A sync pass has chosen the scripts it scans for and has not yet scanned (a test's moment: an account
  made here is one the pass does not know of). -/
  syncScriptsChosen : IO Unit := pure ()
  /-- Runs as a write through a wallet (`Env.walletWrite`, named by `what`, such as "sync.apply") is about to
  take the wallet lock; nothing in the app. backend-test's `oldWalletWritesFlow` erases or replaces the wallet
  here, which the write must not outlive. -/
  walletWriting : (what : String) → IO Unit := fun _ => pure ()
  hooks : Hooks := {}

/-! ## AppModel's errors and the texts the app shows -/

/-- `AppModel.AppError` (AppModel.swift:52–96), the cases the core throws. -/
inductive AppError where
  | noWallet | noStack | noPeers | mnemonicUnavailable
  | invalidPeer (text : String)
  | wrongNetwork (network : String)
  | sendReviewChanged
  | storageDamaged (message : String)
  | spendAlreadyInFlight
  | noStorage
  | paymentDetailsUnavailable
  | feeDecisionRequired (rate floor : Float)
  /-- Not in Swift, whose actor writes through whichever wallet it was handed: a write through a wallet that
  was erased or replaced since it was read (`Env.walletWrite`). -/
  | walletReplaced
  /-- Not in Swift, which kept one wallet: a new wallet asked for where one is kept. Creating never replaces. -/
  | walletAlreadyHere
  /-- Not in Swift: the wallet a backup or a file holds is one this device already keeps on this network. -/
  | walletAlreadyHeld

def AppError.text : AppError → String
  | .noWallet => "No wallet is open."
  | .walletReplaced => "The wallet changed before this finished, so nothing was saved to it."
  | .walletAlreadyHere => "A wallet is already kept here, and nothing was changed. Add another wallet beside it from Settings."
  | .walletAlreadyHeld => "This wallet is already on this device. Choose it under Settings → Wallets."
  | .paymentDetailsUnavailable => "Payment details aren’t available on this phone."
  | .feeDecisionRequired rate floor =>
    s!"Connected peers require at least {SwiftDouble.description floor} sat/vB to relay this payment, above the selected {SwiftDouble.description rate} sat/vB. " ++
    s!"Enter an explicit rate of at least {SwiftDouble.description floor} sat/vB, or wait for the floor to change. " ++
    "Winnow will not raise an automatic rate that far on its own."
  | .noStack => "The sync stack is not running."
  | .noPeers => "No peers reachable. Check the network connection or add a manual peer in Settings."
  | .mnemonicUnavailable => "The new wallet's mnemonic could not be read back from the Keychain."
  | .invalidPeer t => s!"Invalid peer “{t}” — use host:port."
  | .wrongNetwork n => s!"This bundle is for {n}; switch the network in Settings first."
  | .sendReviewChanged => "The available coins, fee, or change changed. Review the payment again before signing."
  | .storageDamaged m => m
  | .spendAlreadyInFlight => "Another payment is already being signed and broadcast. Wait for it to finish."
  | .noStorage => "Winnow could not reach its storage, so a chain reorganisation could not be recorded. Syncing has stopped rather than continue on stale data."

def failWith {α} (e : AppError) : IO α := throw (IO.userError e.text)
def failText {α} (t : String) : IO α := throw (IO.userError t)

/-- `AddressError.errorDescription` (AddressDecoder.swift): Send's refusal of what was typed as the address, the
wallet's (backend-test `refusalsFlow`) and an account's (multisig-app-test
`testRefusedAddressesAndPSBTsFromAnAccount`). -/
def addressErrorText : AddressError → String
  | .invalidAddress _ => "That address is invalid or unsupported by Winnow."
  | .wrongNetwork _ => "That address belongs to a different Bitcoin network."
  | .unsupportedWitnessVersion v =>
    s!"That address uses future Bitcoin witness version {v}. Winnow cannot safely send to it before the output type is activated."
  | .unsupportedWitnessProgram v l => s!"That address uses an unsupported witness-v{v} program length ({l} bytes)."

/-- A refused silent payment code as the Send screen describes it. -/
def silentPaymentErrorText : SilentPaymentAddressError → String
  | .wrongHRP .. => "That silent payment code belongs to a different Bitcoin network."
  | .unsupportedVersion v => s!"That silent payment code uses unsupported version {v}."
  | _ => "That silent payment code isn't valid."

/-- Text for a failure another module reports only by its case name (its payload was dropped where
it was lifted into `WalletFailure.named`). -/
def namedText : String → String
  | "noUTXOs" => "There are no spendable coins."
  | "insufficientFunds" => "Insufficient funds for this payment and its fee."
  | "dataCorrupted" => "The data couldn’t be read because it isn’t in the correct format."
  | "invalidFeeRate" => "The fee rate isn't valid."
  | "dustOutput" => "The payment amount is too small to send on Bitcoin."
  | "noOutputs" => "The payment has no destination."
  | "invalidAmount" => "The payment amount isn't valid."
  | _ => "The operation couldn’t be completed."

/-- `localizedDescription` of a wallet failure. -/
def _root_.Winnow.WalletFailure.text : WalletFailure → String
  | .wallet e => e.description
  | .feeBump e => e.description
  | .keys e => e.errorDescription
  | .named n => namedText n
  | .io e => toString e

/-- Runs a wallet operation in `IO`, failing with the text the app shows. -/
def runWM {α} (x : WM α) : IO α := do
  match ← x.run with
  | .ok a => pure a
  | .error e => throw (IO.userError e.text)

/-- Runs an I/O-area operation in `IO`, failing with its `localizedDescription`. -/
def runNet {α} (x : NetM α) : IO α := do
  match ← x.attempt with
  | .ok a => pure a
  | .error e => throw (IO.userError e.description)

/-- A wallet failure inside a network callback (`onMatch`): the text rides along as `other`. -/
def WM.toNet {α} (x : WM α) : NetM α := do
  match ← (x.run : IO _) with
  | .ok a => pure a
  | .error e => throw (.other e.text)

/-- A network failure inside a wallet operation (`ScanSource.sync`). -/
def NetM.toWM {α} (x : NetM α) : WM α := ExceptT.mk do
  match ← x.attempt with
  | .ok a => return .ok a
  | .error e => return .error (.io (IO.userError e.description))

/-- `ImportBundle.decode` failures as Swift shows them. -/
def importFailureText : ImportBundle.Failure → String
  | .wallet e => e.description
  | .decoding _ => "The data couldn’t be read because it isn’t in the correct format."


/-! ## Rates and amounts -/

/-- A sat/vB rate in thousandths (the app's unit), rounded. -/
def milliOf (rate : Float) : Nat :=
  if rate.isNaN || rate ≤ 0 then 0 else (rate * 1000).round.toUInt64.toNat

def rateOfMilli (milli : Nat) : Float := milli.toFloat / 1000

def i64 (n : Nat) : Int64 := Int64.ofInt n

/-- Every satoshi there can be: 21,000,000 BTC. -/
def maximumMoney : Nat := 2_100_000_000_000_000

def amountTooLargeText : String := "The amount is more than 21,000,000 BTC."

/-- A typed amount as satoshis. More than there is cannot be a payment, and past 2⁶³ `Int64.ofInt` wraps: the
payment built would be for another amount than the one reviewed. -/
def satsOf (amount : Nat) : IO Int64 := do
  if amount > maximumMoney then throw (IO.userError amountTooLargeText)
  return i64 amount
def natOf (v : Int64) : Nat := v.toInt.toNat

/-! ## The state -/

/-- What a stack was built for: changing any of it rebuilds the stack. -/
structure StackKey where
  network : WinnowApp.Network
  manualPeers : List String
  verifyFromGenesis : Bool
  gateways : PeerGatewaySettings := {}
  deriving BEq

/-- `AppModel.SyncStack`: peer pool, header chain, filter sync (once a wallet exists), broadcaster. -/
structure Stack where
  pool : PeerPool
  chain : HeaderStore
  filters : Option FilterSyncIO
  broadcaster : TxBroadcaster
  key : StackKey

/-- An open mempool window and the event stream its consumer reads. -/
structure Window where
  window : MempoolWindowIO
  events : EventStream MempoolEvent Unit

/-- `AppModel.SendPreview` as WalletCore built it: the app's `Preview` is only its summary, so the
authorization-relevant parts (payments, exact rate, outpoints, change) stay here. -/
structure SendReview where
  inputs : SendInputs
  summary : Preview
  payments : Array Payment
  /-- BIP352 destinations: their scripts exist only once the wallet signs, so `authorizes` is handed the
  scripts the wallet derived (SEC-018). -/
  silentPayments : Array Keys.SilentPayment := #[]
  feeRate : Float
  fee : Int64
  changeAmount : Option Int64
  selected : Array Transaction.Outpoint
  change : Option Payment
  recipient : Option (String × Option UInt32) := none

/-- A wallet kept on this device for the open network: its id, its slot and directory, and its account key
as its file gives it (public: nothing of the Keychain is read to know it). -/
structure HeldWallet where
  id : String
  slot : String
  dir : String
  accountKey : Keys.HDKey
  /-- The lowest block its scan needs (`min creationHeight nextScanHeight`): the network's chain begins at
  or below every held wallet's. -/
  birthday : UInt32 := 0
  /-- Where its own scan is (`nextScanHeight`): the network's scan may be no further on than the wallet least
  far on (one further on is ahead, and given only the blocks after its own). -/
  next : UInt32 := 0
  /-- The name the person gave it (`profile.json`); empty for none. -/
  name : String := ""

/-- A wallet kept on this network that is not the open one: opened from its file without its key (watching
reads none), and scanned for in every pass beside the open wallet. `serial` is its `walletSerial`: a write
through a rider that is no longer one (the wallet was opened, deleted or replaced) is refused. -/
structure Rider where
  held : HeldWallet
  wallet : Wallet
  serial : Nat
  multisig : ProfileMultisig

/-- Which stage `syncOnce` is currently executing, so `phaseOf` does not mask an active filter scan behind
`"Checking headers…"` when new blocks arrive mid-scan. -/
inductive SyncActivity where
  | idle | headers | filters
  deriving Repr, BEq, Inhabited

/-- The backend's state (AppModel's stored properties that are not UI). -/
structure Core where
  network : Option WinnowApp.Network := none
  /-- `storageDirectory()`: `<Application Support>/BTCSwift/<network>`. -/
  dir : Option String := none
  settings : Option Settings := none
  wallet : Option Wallet := none
  /-- The lowest block a pass scanned for scripts that did not yet include every account's (one was made or
  joined while it ran) and that has not been scanned for them since. The next pass begins by doing so. -/
  accountRescanFrom : Option UInt32 := none
  /-- The wallets kept for the open network, the open one among them, as of the last wallet opened, adopted or
  deleted (`refreshHeld`). -/
  held : Array HeldWallet := #[]
  /-- The held wallets other than the open one, each scanned for in every pass (`refreshHeld`). -/
  riders : Array Rider := #[]
  /-- Where the next rider's serial comes from. -/
  riderSerial : Nat := 0
  /-- Moves each time `wallet` is replaced or let go (`Core.withWallet`), and as a new wallet's file is about to
  be written (`Env.replacingWallet`): the same number is Swift's `self.wallet === wallet`. A wallet ID is not enough, since importing a wallet's own backup again makes a
  new wallet with the same ID (backend-test `paymentRaceFlow`). -/
  walletSerial : Nat := 0
  stack : Option Stack := none
  /-- `networkGeneration`: bumps on every suspend, network switch and rebuild. -/
  generation : Nat := 0
  /-- `isActive`: networking was asked for and not stopped. -/
  active : Bool := false
  /-- `backgroundRunning`: a background check owns networking; `backgroundCancelled`: it was told to stop. -/
  backgroundRunning : Bool := false
  backgroundCancelled : Bool := false
  buildingStack : Bool := false
  /-- `status.syncing` -/
  syncing : Bool := false
  /-- Which stage `syncOnce` is currently running (`headers` vs `filters`). -/
  syncActivity : SyncActivity := .idle
  /-- `operationsInFlight.contains(.spending)` -/
  spending : Bool := false
  /-- Identity of the current sync loop (`syncTask`); bumping it cancels the loop. -/
  loopToken : Nat := 0
  syncLoop : Option Nat := none
  /-- The generation the phase ticker (`phaseTask`) runs for. -/
  phaseLoop : Option Nat := none
  lastSyncError : Option String := none
  /-- Sync passes in a row that a dropped or slow peer ended, and the message the last one left
  (`simpleSyncError`). -/
  transientSyncFailures : Nat := 0
  transientSyncError : Option String := none
  /-- `lastCompleteCheck`: when a scan last reached the tip (Unix seconds), foreground or background. -/
  lastCompleteCheck : Option Nat := none
  relayStoreQuarantined : Option String := none
  phase : SyncPhase := .idle
  receiveWindow : Option Window := none
  relayWindows : Array (Nat × Window) := #[]
  nextWatchId : Nat := 0
  reviews : Array SendReview := #[]
  bumps : Array (String × Winnow.FeeBumpPreview) := #[]
  peersToAvoid : Array PeerEndpoint := #[]
  http : RoutedHTTPClient
  /-- `gatewaySettings`: what the user chose (the settings' `peerGatewaySettings`). -/
  gatewaySettings : PeerGatewaySettings := {}
  /-- `activePeerGateways`: the routing in effect for this generation. -/
  activeGateways : PeerGatewayConfiguration := {}
  /-- The routing `http` was made for (it is remade when that differs from the routing in effect). -/
  httpGateways : PeerGatewayConfiguration := {}
  /-- `discoveringGateways`, and the discovery every caller of this generation waits for. -/
  discoveringGateways : Bool := false
  gatewayDiscovery : Option (Task (Option PeerGatewayConfiguration)) := none
  /-- `preparedGatewayGeneration`: routing is resolved once per generation. -/
  preparedGatewayGeneration : Option Nat := none
  /-- `lastE2EPeerFingerprint` / `lastE2ESnapshotFingerprint`: the last `peers.status` and
  `wallet.snapshot` journaled, so an unchanged one is not journaled again. -/
  lastPeerFingerprint : Option String := none
  lastSnapshotFingerprint : Option String := none
  /-- Diagnostics: sync passes started, phase ticks, loop threads alive. -/
  syncPasses : Nat := 0
  phaseTicks : Nat := 0
  liveLoops : Nat := 0

/-- `w` (or none) becomes the open wallet, and `walletSerial` moves: opening, adopting a created or imported
wallet, switching network, erasing. -/
def Core.withWallet (c : Core) (w : Option Wallet) : Core :=
  { c with wallet := w, walletSerial := c.walletSerial + 1, accountRescanFrom := none }

structure Env where
  deps : Deps
  core : Std.Mutex Core
  walletLock : Std.Mutex Unit
  /-- Held while a sync pass hands a block (or a rollback) to the wallets it scans for, and while the open
  wallet changes: a block is never given half to the wallet that was open and half to the next. Taken before
  `walletLock`, never inside it. -/
  placeLock : Std.Mutex Unit

namespace Env

def get (env : Env) : IO Core := env.core.atomically (m := IO) MonadStateOf.get
def modify (env : Env) (f : Core → Core) : IO Unit := env.core.atomically (m := IO) (_root_.modify f)
def modifyGet {α} (env : Env) (f : Core → α × Core) : IO α := env.core.atomically (m := IO) (MonadStateOf.modifyGet f)

/-- `x` under the wallet lock, which is not reentrant: `x` makes no wallet call and no change of the open
wallet (each takes the lock itself). Besides the wallet calls, the changes of what a wallet write is for take
it, briefly: a new generation (`suspendAndStop`), a new open wallet (`Core.withWallet`), a new wallet's file
about to be made (`replacingWallet`). So `loadPaymentDetails` checks and writes in one step (backend-test
`paymentRaceFlow`). The core lock is only ever taken inside it, never around it. -/
def withWalletLock {α} (env : Env) (x : IO α) : IO α :=
  env.walletLock.atomically (m := IO) (liftM x : Std.AtomicT Unit IO α)

/-- One `Wallet` actor call, through the wallet that was open at `serial` (the `walletSerial` read with it):
wallet mutations never interleave, and once that wallet was erased or replaced the write is refused
(`walletReplaced`) instead of writing its old state where the next wallet's file is. `what` names the write for
`Deps.walletWriting`. backend-test's `oldWalletWritesFlow` erases the wallet and imports another as a sync pass
is about to write. -/
def walletWrite {α} (env : Env) (serial : Nat) (what : String) (x : WM α) : IO α := do
  env.deps.walletWriting what
  env.withWalletLock do
    if (← env.get).walletSerial != serial then failWith .walletReplaced
    runWM x

/-- `x` under the place lock (`placeLock`); not reentrant. -/
def withPlaceLock {α} (env : Env) (x : IO α) : IO α :=
  env.placeLock.atomically (m := IO) (liftM x : Std.AtomicT Unit IO α)

/-- A write through a rider (`Rider`): refused once it is no longer one. -/
def riderWrite {α} (env : Env) (serial : Nat) (what : String) (x : WM α) : IO α := do
  env.deps.walletWriting what
  env.withWalletLock do
    unless (← env.get).riders.any (·.serial == serial) do failWith .walletReplaced
    runWM x

/-- A new wallet's file is about to be written where the open wallet's is (`createWallet`, `importDecoded`):
from here an answer for the open wallet no longer counts (`walletSerial` moves; the wallet stays open until
`adopt`, and stays if the new one fails). -/
def replacingWallet (env : Env) : IO Unit :=
  env.withWalletLock (env.modify fun c => { c with walletSerial := c.walletSerial + 1 })

/-- The same inside a network callback. -/
def walletWriteNet {α} (env : Env) (serial : Nat) (what : String) (x : WM α) : NetM α := do
  match ← (env.walletWrite serial what x).toBaseIO with
  | .ok a => pure a
  | .error e => throw (.other (toString e))

def hooks (env : Env) : Hooks := env.deps.hooks

/-- `e2e?.journal(name, fields:)`. -/
def journal (env : Env) (name : String) (fields : List (String × String)) : IO Unit := env.deps.journal name fields

/-- The journal's dedup key (`fields.keys.sorted().map { "k=v" }.joined("|")`). -/
def _root_.WinnowApp.Real.journalFingerprint (fields : List (String × String)) : String :=
  "|".intercalate ((fields.toArray.qsort (fun a b => a.1 < b.1)).toList.map fun (k, v) => s!"{k}={v}")

/-- Journals `name` unless the last one journaled through `slot` had the same fields. The check and the
claim happen under the lock, so two concurrent callers cannot both journal one state. -/
def journalIfChanged (env : Env) (name : String) (fields : List (String × String))
    (slot : Core → Option String) (setSlot : Core → Option String → Core) : IO Unit := do
  let fp := journalFingerprint fields
  let changed ← env.modifyGet fun c => if slot c == some fp then (false, c) else (true, setSlot c (some fp))
  if changed then env.journal name fields

/-- A loop thread of this backend: counted while it runs. -/
def spawnLoop (env : Env) (body : IO Unit) : IO Unit := do
  env.modify fun c => { c with liveLoops := c.liveLoops + 1 }
  spawn do
    try body finally env.modify fun c => { c with liveLoops := c.liveLoops - 1 }

/-- Sleeps `ms` in short slices, returning early (false) once `alive` stops holding. -/
def sleepWhile (env : Env) (ms : Nat) (alive : Core → Bool) : IO Bool := do
  let deadline := (← IO.monoMsNow) + ms
  repeat
    if !alive (← env.get) then return false
    let now ← IO.monoMsNow
    if now ≥ deadline then return true
    IO.sleep (min 200 (deadline - now)).toUInt32
  return true

end Env

def walletPath (dir : String) : System.FilePath := System.FilePath.mk dir / "wallet.json"
def dirFile (dir name : String) : System.FilePath := System.FilePath.mk dir / name

def removeQuietly (p : System.FilePath) : IO Unit := do
  try IO.FS.removeFile p catch _ => pure ()

/-! ## A network's wallets

A wallet's directory is a whole directory in the one layout. The first wallet's is the network's own
directory, where every install has kept it; a wallet added beside it has a directory of its own under
`wallets/`, named by a number (its slot). A slot holds a wallet when it holds `wallet.json`: nothing else
lists the wallets, so no list can disagree with the files. Which one was open last is one small file. -/

/-- The directory, under a network's, of the wallets added beside the first. -/
def slotsDirName : String := "wallets"

/-- A slot's name is a number: never a path, never a name a person chose. -/
def validSlot (slot : String) : Bool := !slot.isEmpty && slot.length ≤ 6 && slot.all Char.isDigit

/-- The network's directory of a wallet's directory: itself, or two up from a slot. -/
def networkDirOf (dir : String) : String :=
  let p := System.FilePath.mk dir
  match p.parent with
  | some parent =>
    if parent.fileName == some slotsDirName && (p.fileName.map validSlot).getD false
    then (parent.parent.map (·.toString)).getD dir else dir
  | none => dir

/-- The wallet's directory a slot names: the empty slot is the network's own. -/
def slotDir (networkDir slot : String) : String :=
  if slot.isEmpty then networkDir else (System.FilePath.mk networkDir / slotsDirName / slot).toString

/-- The slot of a wallet's directory. -/
def slotOf (dir : String) : String :=
  if networkDirOf dir == dir then "" else (System.FilePath.mk dir).fileName.getD ""

def holdsWallet (dir : String) : IO Bool := (walletPath dir).pathExists

/-- The slots that hold a wallet: the network's own first, then the added ones in their order. -/
def listSlots (networkDir : String) : IO (List String) := do
  let mut slots : List String := if ← holdsWallet networkDir then [""] else []
  let base := System.FilePath.mk networkDir / slotsDirName
  if ← base.isDir then
    let names := ((← base.readDir).map (·.fileName)).filter validSlot
    for name in (names.qsort fun a b => a.toNat?.getD 0 < b.toNat?.getD 0) do
      if ← holdsWallet (slotDir networkDir name) then slots := slots ++ [name]
  return slots

/-- A slot for a wallet to be added: the network's own while it holds none, else the lowest number whose
directory holds none. What an addition that never finished left there is cleared first, as a new wallet's
files replace the last one's in the network's own directory (`adopt`). -/
def freeSlot (networkDir : String) : IO String := do
  if !(← holdsWallet networkDir) then return ""
  let mut n := 1
  while ← holdsWallet (slotDir networkDir (toString n)) do n := n + 1
  let dir := System.FilePath.mk (slotDir networkDir (toString n))
  if ← dir.isDir then
    for entry in ← dir.readDir do
      unless ← entry.path.isDir do removeQuietly entry.path
  return toString n

/-- An added slot that holds no wallet is taken away with what an unfinished addition left in it. The
network's own directory, and a slot that holds a wallet, are left alone. -/
def discardEmptySlot (dir : String) : IO Unit := do
  if networkDirOf dir == dir || (← holdsWallet dir) then return
  let path := System.FilePath.mk dir
  unless ← path.isDir do return
  for entry in ← path.readDir do
    unless ← entry.path.isDir do removeQuietly entry.path
  try IO.FS.removeDir path catch _ => pure ()

/-- Which slot was open last, in the network's directory. -/
def activeSlotPath (networkDir : String) : System.FilePath := System.FilePath.mk networkDir / "active-wallet"

/-- Written once a wallet has opened there, in one rename. -/
def writeActiveSlot (networkDir slot : String) : IO Unit :=
  Winnow.IO.writeAtomic (activeSlotPath networkDir) slot.toUTF8

/-- The slot to open: the one open last if it still holds a wallet, else the first that does, else the
network's own. A pointer that names nothing, or a slot whose wallet is gone, costs nothing. -/
def resolveSlot (networkDir : String) : IO String := do
  let slots ← listSlots networkDir
  let pointed ← try pure (some (← IO.FS.readFile (activeSlotPath networkDir)).trimAscii.copy) catch _ => pure none
  match pointed with
  | some slot => if slots.contains slot then return slot
  | none => pure ()
  return slots.head?.getD ""

/-- A saved manual peer, read by the rule Settings validated it with (`peerHostPort`). -/
def parsePeerEndpoint (text : String) : Option PeerEndpoint :=
  (peerHostPort text).map fun (host, p) => { host, port := p.toUInt16 }

/-- The peers and settings scoped to `n` (`networkScopedSettings`). -/
def scopedFor (s : Settings) (n : WinnowApp.Network) : NetworkSettings :=
  match n with
  | .mainnet => s.mainnet | .signet => s.signet | .regtest => s.regtest

def keyFor (s : Option Settings) (n : WinnowApp.Network) : StackKey :=
  match s with
  | some s => { network := n, manualPeers := (scopedFor s n).manualPeers, verifyFromGenesis := s.verifyFromGenesis,
                gateways := s.peerGatewaySettings }
  | none => { network := n, manualPeers := [], verifyFromGenesis := false }

/-- The settings arrived (activation, reconnect): changed gateway settings take effect as
`setPeerGatewaySettings` makes them (the manual gateways, else clearnet, until routing is resolved again). -/
def Core.withSettings (c : Core) (s : Settings) : Core :=
  let c := { c with settings := some s }
  if c.gatewaySettings == s.peerGatewaySettings then c
  else { c with gatewaySettings := s.peerGatewaySettings, activeGateways := s.peerGatewaySettings.initialActive,
                preparedGatewayGeneration := none }

/-- `DefaultsKey.automaticUsedGateways` (global): whether Automatic routing last reached peers through Tor
or I2P in the foreground, as a file beside the network directories. -/
def gatewaysUsedPath (dir : String) : System.FilePath :=
  -- beside the network directories whichever wallet's directory asks: an added wallet's background check
  -- must read the same answer the foreground wrote
  let network := System.FilePath.mk (networkDirOf dir)
  network.parent.getD network / "peer-gateways.automatic-used"

/-- `DefaultsKey.lastCompleteCheck(network)`, as a file in the network's directory (Unix seconds). -/
def lastCompleteCheckPath (dir : String) : System.FilePath := System.FilePath.mk dir / "sync.last-complete"

/-- A wallet's own files beside `wallet.json`, which go with it (adopted over, deleted). -/
def walletOwnFiles : List String :=
  ["vaults.json", "multisig.json", "multisig-arriving.json", "device-sync.json", "receive-labels.json", "cloud-backup.json",
   "profile.json"]

/-- A wallet's name, and when it was given (milliseconds since 1970), in its directory. -/
def profilePath (dir : String) : System.FilePath := System.FilePath.mk dir / "profile.json"

def readProfileName (dir : String) : IO (Option (String × Nat)) := do
  try
    let text ← IO.FS.readFile (profilePath dir)
    let read : SwiftJSON.D (String × Nat) := SwiftJSON.decodeText text fun v => do
      let kvs ← SwiftJSON.asObject v
      return (← SwiftJSON.key kvs "name" SwiftJSON.asString, (← SwiftJSON.key kvs "stamp" SwiftJSON.asInt).toNat)
    match read with
    | .ok (name, stamp) => return if name.utf8ByteSize ≤ 64 then some (name, stamp) else none
    | .error _ => return none
  catch _ => return none

def writeProfileName (dir name : String) (stamp : Nat) : IO Unit :=
  writeAtomic (profilePath dir) (SwiftJSON.write (Winnow.obj [("name", some (.str name)), ("stamp", some (SwiftJSON.ofInt stamp))])).toUTF8

/-- The network's sync state, kept in its own directory for every wallet there: the scan's frontier and
the relay's pending payments (`headers.bin` and `peers.json` are kept even with no wallet). -/
def sharedStackFiles : List String := ["filters.json", "broadcast.json"]

/-- The files a slot's own stack kept before the stack became the network's (0.9.20 to 0.9.23). -/
def oldSlotStackFiles : List String := ["filters.json", "headers.bin", "peers.json", "sync.last-complete", "rollback.height"]

def readLastCompleteCheck (dir : String) : IO (Option Nat) := do
  try return (← IO.FS.readFile (lastCompleteCheckPath dir)).trimAscii.copy.toNat? catch _ => return none

def unixNow : IO Nat := do return (← Std.Time.Timestamp.now).toSecondsSinceUnixEpoch.val.toNat

def readGatewaysUsed (dir : String) : IO Bool := do
  try return (← IO.FS.readFile (gatewaysUsedPath dir)).trimAscii.copy == "true" catch _ => return false

end WinnowApp.Real
