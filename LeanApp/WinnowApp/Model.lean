import WinnowApp.Types
import WinnowApp.Format

/-! The app's state, messages and commands (AppModel + the views' @State, as one Elm model).

The state of each area is its own structure (Send, Receive, People, …);
user messages are grouped per area (`SendMsg`, `PeopleMsg`, …), host answers are one `Host` type, and
commands one `Cmd` type, because `perform` runs them all. The area modules (`WinnowApp/Send.lean`,
`People.lean`, …) hold each area's `step` and its views. -/

namespace WinnowApp
open Lean

/-! ## Presentations -/

/-- What AddPersonView is for (its initialiser's arguments). -/
structure PersonMode where
  /-- Editing this person (rename, or adding a destination when it has none). -/
  personID : Option String := none
  /-- Labelling the sender of this received payment. -/
  txid : Option String := none
  deriving Repr, BEq, Inhabited

inductive Sheet where
  | send
  | receive
  | importWallet
  /-- CloudRestoreView (onboarding's "Restore your iCloud wallet"). -/
  | cloudRestore
  /-- CloudBackupView (Settings → Backup → iCloud backup). -/
  | cloudBackup
  | feeBump
  | addPerson
  | savedRecipients
  | shareCard
  /-- PaymentDetailView's "Address label" sheet. -/
  | labelEditor
  | exportBundle
  | revealPhrase
  | papers
  | readSide
  /-- SignerPickerSheet ("Add a member"). -/
  | signerPicker
  /-- The medium card a Ledger in range presents, like AirPods pairing (its advertisement's id and name). -/
  | ledgerNearby
  /-- Onboarding's last card: why Winnow asks for Bluetooth, then the system's question. -/
  | bluetoothIntro
  /-- The profiles kept on this device for the network, from the home's name of the open one. -/
  | wallets
  /-- "Rename this profile". -/
  | renameWallet
  /-- Settings → About → "Zcash speed test": the arithmetic Zcash will need, timed on this device. -/
  | zcashBench
  deriving Repr, BEq, Inhabited

/-- Settings → Network's pushed screens. -/
inductive NetworkPage where
  /-- Sync status, filter scan, peers, the chain check and Sync now. -/
  | sync
  /-- Peer routing, the census list, manual peers and the connected peers. -/
  | peers
  /-- The external block explorer. -/
  | explorer
  /-- Chain verification from genesis. -/
  | verification
  deriving Repr, BEq, Inhabited

/-- A pushed screen (NavigationLink destinations). -/
inductive Route where
  | payment (txid : String)
  /-- Settings, from the home's toolbar. -/
  | settings
  /-- Settings → Network → one of its screens. -/
  | network (page : NetworkPage)
  /-- Settings → Security → Multisig accounts. -/
  | multisigAccounts
  /-- MultisigRoute (Settings → Security → Multisig accounts, or the home's Accounts): join with a descriptor,
  build, an account, its PSBT screen. -/
  | multisigAdd
  | multisigBuild
  /-- LedgerPairView (Settings → Security → Hardware wallets and keys → "Pair a Ledger"). -/
  | ledgerPair
  /-- SignersView, SignerDetailView, SignerKeysAddView (Settings → Security → Hardware wallets and keys). -/
  | signers
  | signer (id : String)
  | signerKeysAdd
  | multisigAccount (id : String)
  | multisigPSBT (id : String)
  /-- Settings → Security → Quantum-safe locks, and one lock. -/
  | locks
  | lock (id : String)
  deriving Repr, BEq, Inhabited

/-- A warning the home shows as one short line, explained in an alert when tapped. -/
inductive HomeWarning where
  /-- No peer can be reached, or syncing keeps failing: Settings → Network → Sync has the details and Retry. -/
  | network
  /-- Peers can see the phone's IP address, or the routing settings are invalid: Settings → Network → Peers
  and routing. -/
  | routing
  deriving Repr, BEq, Inhabited

/-- A confirmation the user must answer (alerts and confirmation dialogs). -/
inductive Confirm where
  /-- The home's short warning, tapped: the whole message and a way to its Settings page. -/
  | homeWarning (kind : HomeWarning)
  | deleteWallet
  | deleteFailed (message : String)
  | resetPeers
  | exportWithPhrase
  | inferSender
  /-- WarnedExplorerLink / DesignPaperView: an external URL, and what it exposes. -/
  | openExternal (url : String) (exposedItem : String)
  /-- MultisigAccountView's "Remove this account from this phone?". -/
  | removeMultisig (id : String)
  /-- The damaged account file's "Set the damaged file aside?". -/
  | setAsideMultisig
  /-- The collection step's "Discard this payment?". -/
  | discardDraft (id : String)
  /-- The payment screen's "Give up on this payment?". -/
  | abandonSpend (id txid : String)
  /-- A lock paid by a payment this device did not make: "Is this the only device that will move it?". -/
  | takeOverLock (id : String)
  deriving Repr, BEq, Inhabited

/-- Which clipboard policy a copy uses (`ClipboardPolicy`). -/
inductive ClipPolicy where
  /-- Recovery words: local only, 120 s. -/
  | recoveryPhrase
  /-- Addresses, descriptors, PSBTs, txids: may cross devices, 300 s. -/
  | interchange
  deriving Repr, BEq, Inhabited

/-- Where a Paste button's text goes. -/
inductive PasteTarget where
  | destination
  | person
  | importBundle
  | multisigDescriptor
  /-- SignerPickerSheet's "Paste keys from the clipboard". -/
  | memberKeys
  | multisigRecoveryKey
  | multisigPSBT
  /-- The account page's "Paste a PSBT from a co-signer": filed as the account's draft at once. -/
  | accountPSBT (id : String)
  /-- SignerKeysAddView's "Paste keys". -/
  | signerKeys
  /-- The nearby card's 2-of-3 recovery key. -/
  | setupRecoveryKey
  deriving Repr, BEq, Inhabited

/-! ## Area state -/

/-- OnboardingView, ImportBundleView and CloudRestoreView (no phrase checklist: creation finishes onboarding
by itself, upstream 4228c6b). -/
structure Onboarding where
  busy : Bool := false
  error : Option String := none
  importText : String := ""
  importReport : Option String := none
  /-- CloudRestoreView: a restore running, done, and what it said. -/
  restoring : Bool := false
  restored : Bool := false
  restoreError : Option String := none
  deriving Repr, Inhabited

/-- ReceiveAddressLabelEditor, for the receive screen and a payment's labelled outputs. -/
structure LabelEditor where
  address : String := ""
  draft : String := ""
  saving : Bool := false
  error : Option String := none
  deriving Repr, Inhabited

structure Receive where
  address : String := ""
  error : Option String := none
  editingLabel : Bool := false
  changing : Bool := false
  /-- Payments the mempool window saw: txid, amount. -/
  unconfirmed : List (String × Int) := []
  deriving Repr, Inhabited

/-- What a preview was computed for (Winnow's `SendReviewInputs`): any change voids the preview. -/
structure SendInputs where
  destination : String := ""
  amount : String := ""
  priority : Nat := 1
  override : String := ""
  network : Network := .mainnet
  /-- A payment to a saved person, and the index its fresh address is derived at. -/
  personID : Option String := none
  paymentIndex : Option Nat := none
  walletID : Option String := none
  /-- The multisig account the payment comes from (the Send sheet's From); none for the wallet. -/
  accountID : Option String := none
  /-- The account's timelocked recovery path instead of its signers (an account with one): only
  coins whose delay has passed are spent. -/
  recovery : Bool := false
  deriving Repr, Inhabited, BEq

/-- `SendPreview.AccountSource`: the account a payment comes from and the PSBT this phone built for it,
which "Sign and continue" signs and files as the account's draft. -/
structure AccountSource where
  id : String
  name : String
  threshold : Nat
  signerCount : Nat
  /-- The unsigned PSBT (Base64) the review was made from. -/
  psbt : String
  /-- Spent on the recovery path. -/
  recovery : Bool := false
  deriving Repr, Inhabited, BEq

structure PreviewRecipient where
  personID : String
  name : String
  derivesFreshAddresses : Bool
  hasUnverifiedFundingDestination : Bool
  deriving Repr, Inhabited, BEq

/-- Winnow's `SendPreview` as the screen shows it. -/
structure Preview where
  recipient : Option PreviewRecipient := none
  destination : String
  /-- `amountSent` -/
  amount : Nat
  fee : Nat
  feeRateMilli : Nat
  inputCount : Nat
  change : Option Nat
  locktimeLagsTip : Bool
  /-- The destination is a silent payment code (BIP352): the chain shows an address derived at signing. -/
  silent : Bool := false
  /-- Set when the source is a multisig account. -/
  account : Option AccountSource := none
  deriving Repr, Inhabited

/-- A broadcast send: its txid, and the addresses its silent payments were derived to (in order). -/
structure SentPayment where
  txid : String
  derivedAddresses : List String := []
  deriving Repr, Inhabited

structure SendState where
  inputs : SendInputs := {}
  preview : Option Preview := none
  reviewing : Bool := false
  sending : Bool := false
  error : Option String := none
  sentTxid : Option String := none
  /-- Where the silent payments of the sent transaction landed on chain (the receipt shows them). -/
  derivedAddresses : List String := []
  rawTransaction : Option String := none
  relayLog : List String := []
  relayedPeers : List String := []
  feeFloorNotice : Bool := false
  confirmedHeight : Option Nat := none
  resolvedRateMilli : Option Nat := none
  /-- The account whose draft is collecting signatures, after "Sign and continue". -/
  collecting : Option String := none
  deriving Repr, Inhabited

structure PaymentDetail where
  loading : Bool := false
  error : Option String := none
  deriving Repr, Inhabited

structure FeeBump where
  txid : String := ""
  currentRateMilli : Option Nat := none
  targetText : String := ""
  /-- The preview and the rate text it was made for (`FeeBumpReviewInputs`). -/
  reviewed : Option (String × FeeBumpPreview) := none
  error : Option String := none
  bumping : Bool := false
  replacement : Option String := none
  deriving Repr, Inhabited

structure SettingsDraft where
  manualPeer : String := ""
  error : Option String := none
  peers : List PeerInfo := []
  /-- Recently rejected, cooled-down, or evicted peers `(endpoint, reason)` for on-device debugging. -/
  peerIssues : List (String × String) := []
  resettingPeers : Bool := false
  /-- The census line: "Observed …: N candidates." for the list this build ships, or the no-list sentence. -/
  catalog : Option String := none
  /-- PeerGatewaysSection's staged edits (applied only by Apply routing): the mode (0 Automatic, 1 Direct
  only, 2 Manual), the manual networks and the two gateway addresses as typed. -/
  gatewayMode : Nat := 0
  gatewayNetworks : List Winnow.IO.PeerNetwork := [.clearnet]
  torAddress : String := ""
  i2pAddress : String := ""
  gatewayError : Option String := none
  applyingGateways : Bool := false
  /-- The staged edits were loaded from the settings once (`loaded`): reappearing keeps them. -/
  gatewaysLoaded : Bool := false
  deriving Repr, Inhabited

structure ExportState where
  includeMnemonic : Bool := false
  /-- The staged backup file (ExportStagingFile), shared by path. -/
  file : Option String := none
  error : Option String := none
  busy : Bool := false
  deriving Repr, Inhabited

structure RevealState where
  words : List String := []
  revealing : Bool := false
  error : Option String := none
  copied : Bool := false
  deriving Repr, Inhabited

/-- AddPersonView's state. -/
structure PersonForm where
  mode : PersonMode := {}
  name : String := ""
  pasted : String := ""
  parsed : Option PastePreview := none
  error : Option String := none
  saving : Bool := false
  inferring : Bool := false
  inferredAddresses : List String := []
  inferredSource : Option String := none
  /-- The funding address picked, and where it came from. -/
  selectedFunding : Option (String × Provenance) := none
  /-- The lookup consent: the explorer and generation it was given for. -/
  lookupConsent : Option (String × Nat) := none
  deriving Repr, Inhabited

structure ShareCard where
  error : Option String := none
  /-- The name typed under "A card for one person". -/
  forName : String := ""
  /-- The saved person the sheet was opened for; none once the name is typed over. -/
  forPerson : Option String := none
  /-- That person's card, with the name it was made for. -/
  personCard : Option (String × String) := none
  /-- An ordinary address for that person, for a payer that does not read cards; shown with the card. -/
  personAddress : Option String := none
  making : Bool := false
  deriving Repr, Inhabited

/-- MultisigAddView's state. -/
structure MultisigAddForm where
  name : String := ""
  descriptor : String := ""
  /-- The validation and the trimmed text it was made for (`validation`; none while the text is empty). -/
  check : Option (String × Except String MultisigCheck) := none
  error : Option String := none
  saving : Bool := false
  /-- Saved, but the paired Ledger did not register it: the toolbar says Done. -/
  saved : Bool := false
  deriving Repr, Inhabited

/-- One key of a builder member, with what to call it (`MultisigBuildView.Key`). -/
structure BuildKey where
  key : String
  label : String
  deriving Repr, Inhabited, BEq

/-- `MultisigBuildView.Member`: one signer's keys; a whole account as one member carries its name and,
when it signs with fewer than all its keys, its threshold. -/
structure BuildMember where
  keys : List BuildKey
  name : Option String := none
  threshold : Option Nat := none
  deriving Repr, Inhabited, BEq

def phoneLabel : String := "This phone"

/-- Whether the member signs with fewer than all its keys. -/
def BuildMember.isThreshold (m : BuildMember) : Bool := m.threshold.any (· < m.keys.length)

/-- "This phone + Nano X", each name once; "Family 2-of-3". -/
def BuildMember.title (m : BuildMember) : String :=
  match m.name with
  | some n => if m.isThreshold then s!"{n} {m.threshold.getD 0}-of-{m.keys.length}" else plain
  | none => plain
where
  plain : String := " + ".intercalate (m.keys.foldl (fun acc k => if acc.contains k.label then acc else acc ++ [k.label]) [])

/-- "any 2 of its 3 keys", "2 keys, one signer", or nothing to add. -/
def BuildMember.caption (m : BuildMember) : Option String :=
  if m.isThreshold then some s!"any {m.threshold.getD 0} of its {m.keys.length} keys"
  else if m.keys.length > 1 then some s!"{m.keys.length} keys, one signer" else none

/-- `Member.plan`: the keys and the member's threshold. -/
def BuildMember.plan (m : BuildMember) : List String × Option Nat := (m.keys.map (·.key), m.threshold)

/-- MultisigBuildView's state. -/
structure MultisigBuildForm where
  name : String := ""
  members : List BuildMember := []
  threshold : Nat := 2
  withRecovery : Bool := false
  /-- 0: fewer signers, 1: a recovery key. -/
  recoveryMode : Nat := 0
  recoveryThreshold : Nat := 1
  recoveryKey : String := ""
  /-- The recovery delay in blocks: about six months by default (26,000 blocks; the stepper moves it a
  day, 144 blocks, at a time). -/
  recoveryBlocks : Nat := 26_000
  creating : Bool := false
  error : Option String := none
  /-- The account created: id and descriptor. -/
  created : Option (String × String) := none
  /-- The paired Ledger's registration after Create: its name, or why it did not register. -/
  registration : Option (Except String String) := none
  /-- The preview line: the account these members make, or why they do not (none: fewer than two). -/
  preview : Option (Except String String) := none
  /-- The picker sheet: adding a new member (none) or a key to member `i`. -/
  pickInto : Option Nat := none
  pasteError : Option String := none
  deriving Repr, Inhabited

def MultisigBuildForm.usedKeys (f : MultisigBuildForm) : List String := f.members.flatMap (·.keys.map (·.key))

/-- The paired Ledgers among the members, by name. -/
def MultisigBuildForm.pairedLedgerNames (f : MultisigBuildForm) (ledgers : List SignerInfo) : List String :=
  (ledgers.filter fun l => l.keys.any f.usedKeys.contains).map (·.name)

/-- LedgerPairView's state. -/
structure LedgerPairForm where
  name : String := ""
  pairing : Bool := false
  error : Option String := none
  deriving Repr, Inhabited

/-- SignerKeysAddView's state ("Save keys someone sent"). -/
structure SignerKeysForm where
  name : String := ""
  text : String := ""
  saving : Bool := false
  error : Option String := none
  deriving Repr, Inhabited

/-- SignerDetailView's state: the name being edited (renamed on submit and on leaving). -/
structure SignerDetailForm where
  id : String := ""
  name : String := ""
  error : Option String := none
  deriving Repr, Inhabited

/-- The quantum-safe locks' screens: the level a new lock is made at, what is under way, the move of the
lock on screen as last reviewed, and why the last thing asked was refused. -/
structure LockForm where
  /-- The level of the next lock, in bits. -/
  level : Nat := 80
  creating : Bool := false
  finding : Bool := false
  /-- How many scripts the last look for locks added to the watch. -/
  found : Option Nat := none
  /-- The fee priority of a move (Send's: 0 low, 1 normal, 2 high). A move's fee cannot be raised later. -/
  priority : Nat := 2
  /-- Optional custom fee rate (sat/vB) for reviewing a move. -/
  moveRateText : String := ""
  reviewing : Bool := false
  move : Option LockMove := none
  starting : Bool := false
  /-- CPFP child fee bump for a stuck signed lock spend. -/
  bumpRateText : String := ""
  bumpReviewing : Bool := false
  bump : Option LockBump := none
  bumping : Bool := false
  error : Option String := none
  deriving Repr, Inhabited

/-- LedgerVerifyAddressButton's state, for the account and receive index it checks. -/
structure LedgerVerify where
  id : String := ""
  index : Nat := 0
  checking : Bool := false
  /-- The result text, and whether it is a failure. -/
  result : Option (String × Bool) := none
  deriving Repr, Inhabited

/-- The signature-collection step (`MultisigSigningSections`, the same from Send, Transactions and the
account page). Nothing of a PSBT is held here: every step changes the account's draft, which the overview
shows. -/
structure CollectForm where
  pasted : String := ""
  error : Option String := none
  busy : Bool := false
  /-- The operation in progress is the Ledger's signature: the person approves on the Ledger's screen. -/
  ledgerSigning : Bool := false
  /-- "Sign and continue" filed the draft and the overview carrying it has not come back yet. -/
  loadingDraft : Bool := false
  /-- The account page's broadcast (from Send, the receipt shows instead). -/
  broadcastTxid : Option String := none
  /-- `SensitivePresentationEpoch`: bumped by each operation and when the screen is left or backgrounded; an
  answer counts only for its epoch. -/
  epoch : Nat := 0
  deriving Repr, Inhabited

/-- A Ledger a Bluetooth scan saw advertising (`ble.scan`): its identifier, name and signal. -/
structure NearbyLedger where
  id : String
  name : String
  rssi : Option Int := none
  deriving Repr, Inhabited, BEq

/-- Where the nearby card's Set up is (`pairLedger` → `createMultisigAccount` → `registerLedger` →
`verifyLedgerAddress`): each answer moves it on, a failure stops it where it is. -/
inductive LedgerSetupStep where
  /-- Choosing the account: 2-of-2 (this phone + the Ledger) or 2-of-3 with a recovery key. -/
  | choose
  | pairing
  | creating (signer : String)
  | registering (account : String)
  | verifying (account : String)
  /-- The Ledger showed the address: the person compares it with the phone's. -/
  | done (account : String)
  deriving Repr, Inhabited, BEq

structure LedgerSetup where
  step : LedgerSetupStep := .choose
  /-- 2-of-3: this phone, the Ledger and a recovery key pasted in. -/
  withRecoveryKey : Bool := false
  recoveryKey : String := ""
  /-- The address the Ledger showed (the phone's own), once verified. -/
  address : Option String := none
  error : Option String := none
  deriving Repr, Inhabited

/-- An iOS 26 `BGContinuedProcessingTask` (`bgtask.continue`) keeping a user-started sync alive after the
person leaves the app. Requested while foreground-active; iOS launches it with a `tag`, receives progress
updates (`bgtask.progress`), and ends it when the sync reaches the tip, fails, switches wallets/networks,
or iOS/the person cancels it (`bgtaskExpired`). -/
inductive ContinuedSync where
  /-- `bgtask.continue` was submitted for `id` on `network` while networking ran under `syncGen`. -/
  | requested (id : String) (network : Network) (syncGen : Nat) (seenSyncing : Bool := false)
  /-- iOS launched `id` with `tag`; networking stays alive across backgrounding until synced, failed, or expired. -/
  | running (id : String) (network : Network) (syncGen : Nat) (tag : Option Nat) (seenSyncing : Bool := false)
  deriving Repr, BEq, Inhabited

def ContinuedSync.id : ContinuedSync → String
  | .requested id .. | .running id .. => id

def ContinuedSync.network : ContinuedSync → Network
  | .requested _ n .. | .running _ n .. => n

def ContinuedSync.syncGen : ContinuedSync → Nat
  | .requested _ _ g _ | .running _ _ g _ _ => g

def ContinuedSync.seenSyncing : ContinuedSync → Bool
  | .requested _ _ _ seen | .running _ _ _ _ seen => seen

def ContinuedSync.withSyncGen (c : ContinuedSync) (g : Nat) : ContinuedSync :=
  match c with
  | .requested id n _ seen => .requested id n g seen
  | .running id n _ tag seen => .running id n g tag seen

def ContinuedSync.withSeen (c : ContinuedSync) (seen : Bool) : ContinuedSync :=
  match c with
  | .requested id n g _ => .requested id n g seen
  | .running id n g tag _ => .running id n g tag seen

/-- Last observed outcome of an iOS 26 continued background sync (`bgtask.continue`), shown in
Settings → Network → Sync so refusal or expiry is visible on device without Xcode logs. -/
inductive ContinuedSyncOutcome where
  | none
  | completed
  | expired
  | refused (error : String) (detail : String := "")
  deriving Repr, BEq, Inhabited

/-- Wildcard Info.plist identifier (`BGTaskSchedulerPermittedIdentifiers`) for continued sync tasks.
Apple requires `<bundleId>.<context>.*` (`com.btcswift.app.chain-sync.*`), with a single-label suffix
per submitted run (`com.btcswift.app.chain-sync.<network>-<serial>`). -/
def continuedSyncWildcard : String := "com.btcswift.app.chain-sync.*"
def continuedSyncPrefix : String := "com.btcswift.app.chain-sync."
def continuedSyncID (n : Network) (serial : Nat := 1) : String :=
  s!"{continuedSyncPrefix}{n.name}-{serial}"

/-- Privacy-safe Live Activity title for a continued sync: network only, never balances or wallet names. -/
def continuedSyncTitle : Network → String
  | .mainnet => "Syncing Bitcoin"
  | .signet => "Syncing Signet"
  | .regtest => "Syncing Regtest"

/-- Privacy-safe Live Activity progress `(completed, total, subtitle)` for `bgtask.progress`.
`LNBackgroundTasks` clamps `completed` to `total - 1` so only `bgtask.complete` finishes the task. -/
def continuedSyncProgress (p : SyncPhase) : Nat × Nat × String :=
  match p with
  | .idle => (0, 100, "Starting sync…")
  | .connecting connected target =>
    let subtitle := if target > 0 then s!"Connecting to peers… ({connected}/{target})" else "Connecting to peers…"
    (connected, max target 1, subtitle)
  | .headers synced estimate =>
    if estimate > 0 then
      (synced, max estimate 1, s!"Checking headers… {groupDigits synced} / {groupDigits estimate}")
    else
      (0, 100, if synced > 0 then s!"Checking headers… {groupDigits synced}" else "Checking headers…")
  | .filters scanned tip =>
    if tip > 0 then
      (scanned, max tip 1, s!"Scanning blocks… {groupDigits scanned} / {groupDigits tip}")
    else
      (0, 100, "Scanning blocks…")
  | .synced => (99, 100, "Finishing sync…")
  | .peerDiscoveryFailed => (0, 100, "No peers reachable")

/-- An iOS 26 `BGContinuedProcessingTask` (`bgtask.continue`) keeping a PQSB lock search alive after the
person leaves the app. Requested while foreground-active; iOS launches it with a `tag`, receives progress
updates (`bgtask.progress`), and ends it when the search finds a spend, fails, is cancelled, switches
wallets/networks, or iOS/the person expires it (`bgtaskExpired`, which saves the search checkpoint). -/
inductive ContinuedLockSearch where
  | requested (id lockId : String) (level : Nat) (network : Network) (seenSearching : Bool := false)
  | running (id lockId : String) (level : Nat) (network : Network) (tag : Option Nat)
      (seenSearching : Bool := false) (lastTried : Nat := 0)
  deriving Repr, BEq, Inhabited

def ContinuedLockSearch.id : ContinuedLockSearch → String
  | .requested id .. | .running id .. => id

def ContinuedLockSearch.lockId : ContinuedLockSearch → String
  | .requested _ lockId .. | .running _ lockId .. => lockId

def ContinuedLockSearch.level : ContinuedLockSearch → Nat
  | .requested _ _ level .. | .running _ _ level .. => level

def ContinuedLockSearch.network : ContinuedLockSearch → Network
  | .requested _ _ _ n .. | .running _ _ _ n .. => n

def ContinuedLockSearch.seenSearching : ContinuedLockSearch → Bool
  | .requested _ _ _ _ seen | .running _ _ _ _ _ seen _ => seen

def ContinuedLockSearch.withSeen (c : ContinuedLockSearch) (seen : Bool) : ContinuedLockSearch :=
  match c with
  | .requested id lid lvl n _ => .requested id lid lvl n seen
  | .running id lid lvl n tag _ lastTried => .running id lid lvl n tag seen lastTried

/-- Last observed outcome of an iOS 26 continued background lock search (`bgtask.continue`). -/
inductive ContinuedLockSearchOutcome where
  | none
  | completed
  | expired
  | refused (error : String) (detail : String := "")
  deriving Repr, BEq, Inhabited

/-- Wildcard Info.plist identifier (`BGTaskSchedulerPermittedIdentifiers`) for continued lock searches. -/
def lockSearchWildcard : String := "com.btcswift.app.lock-search.*"
def lockSearchPrefix : String := "com.btcswift.app.lock-search."
def lockSearchTaskID (n : Network) (serial : Nat := 1) : String :=
  s!"{lockSearchPrefix}{n.name}-{serial}"

/-- Privacy-safe Live Activity title for a continued lock search: level only, never balances, addresses,
or wallet names. -/
def lockSearchTitle (level : Nat) : String := s!"Level {level} lock search"

/-- Expected tries for a level (`2^(logTries/100)`), rounded. -/
def expectedLockTries : Nat → Nat
  | 64 => 56_658
  | 72 => 14_504_473
  | 80 => 3_713_145_000
  | _ => 100_000_000

/-- Privacy-safe Live Activity progress `(completed, total, subtitle)` for `bgtask.progress`.
`LNBackgroundTasks` clamps `completed` to `total - 1` so only `bgtask.complete` finishes the task. -/
def lockSearchProgress (level tried : Nat) : Nat × Nat × String :=
  let expected := expectedLockTries level
  let total := max 100 (if tried < expected then expected else tried + max 1 (expected / 4))
  let subtitle := if tried == 0 then "Starting search…" else s!"{groupDigits tried} transactions tried"
  (tried, total, subtitle)

/-- The wallet's answer at boot. -/
inductive BootResult where
  | opened (walletID : String)
  | missing
  | damaged (message : String)
  deriving Repr, Inhabited

/-- Settings → About → "Zcash speed test": what the benchmark has printed so far. `finished` is whether its
checks passed, once it has ended. It runs on a thread of its own and is not tied to the sheet: closing the sheet
leaves it running, and opening it again shows where it has got to. -/
structure ZcashBenchState where
  running : Bool := false
  finished : Option Bool := none
  lines : Array String := #[]
  deriving Repr, Inhabited

structure Model where
  /-- While the screen is captured, recovery words are not drawn (ScreenCaptureMonitor). -/
  captured : Bool := false
  stage : Stage := .loading
  settings : Settings := {}
  status : Status := {}
  phase : SyncPhase := .idle
  walletID : Option String := none
  /-- The place that is open, among those this network's wallets are kept in (empty: the network's own), and
  the wallets kept for it, as the backend last told (`Host.walletPlace`). -/
  slot : String := ""
  /-- An account whose page opens once the wallet being switched to is open (`switchToSign`). -/
  pendingAccount : Option String := none
  /-- The rename sheet's field, whether its answer is awaited, and why the last one was refused. -/
  renameDraft : String := ""
  renameBusy : Bool := false
  renameError : Option String := none
  wallets : List WalletSummary := []
  /-- This build's version as its bundle says it, `0.9.19 (26)`; none until launch has read it. -/
  appVersion : Option String := none
  records : Records := {}
  /-- Test mode's `WINNOW_E2E_NETWORK`: the network cannot be switched away from it. -/
  forcedNetwork : Option Network := none
  /-- Pushed screens of the main navigation (over the home), innermost last. -/
  routes : List Route := []
  /-- Presented sheets, innermost last (a sheet presents the next one over itself). -/
  sheets : List Sheet := []
  confirm : Option Confirm := none
  /-- Expanded disclosure groups, by key. -/
  expanded : List String := []
  /-- The copy button showing "Copied", by key. -/
  copied : Option String := none
  onboarding : Onboarding := {}
  receive : Receive := {}
  labelEditor : LabelEditor := {}
  settingsDraft : SettingsDraft := {}
  send : SendState := {}
  payment : PaymentDetail := {}
  feeBump : FeeBump := {}
  exportState : ExportState := {}
  reveal : RevealState := {}
  person : PersonForm := {}
  shareCard : ShareCard := {}
  recipientsError : Option String := none
  /-- Multisig accounts, as the backend last reported them. -/
  multisig : MultisigOverview := {}
  multisigAdd : MultisigAddForm := {}
  multisigBuild : MultisigBuildForm := {}
  /-- MultisigAccountView's error. -/
  multisigAccountError : Option String := none
  ledgerPair : LedgerPairForm := {}
  signerKeys : SignerKeysForm := {}
  signerDetail : SignerDetailForm := {}
  /-- Quantum-safe locks, as the backend last reported them. -/
  locks : LocksOverview := {}
  lockForm : LockForm := {}
  ledgerVerify : LedgerVerify := {}
  /-- LedgerRegisterButton: the account being registered, and the last failure per account. -/
  ledgerRegistering : Option String := none
  ledgerRegisterError : Option (String × String) := none
  collect : CollectForm := {}
  /-- Paper shown in the Design papers sheet. -/
  paper : Option Nat := none
  zcashBench : ZcashBenchState := {}
  /-- Bumped on suspend, network switch and rebuild: an answer from an older generation is dropped. -/
  generation : Nat := 0
  /-- The generation this wallet opened at (network switch, delete). The phone's own stores and the Ledger
  outlive a trip to the background, so their answers count from here (`Model.sameWallet`). -/
  walletGeneration : Nat := 0
  /-- `UIApplication.shared.backgroundRefreshStatus == .available` (the shell's `bgtask.refreshStatus`). -/
  backgroundRefreshAvailable : Bool := true
  /-- `cloudBackups` as the backend last reported it. -/
  cloud : CloudStatus := {}
  /-- `SensitivePresentationEpoch`: bumped whenever a sensitive presentation opens, resets or closes,
  and on background. A sensitive answer (phrase, export) counts only for its epoch. -/
  epoch : Nat := 0
  /-- `AppModel.exclusively(.spending)`: one payment is signed and broadcast at a time. -/
  spendingInFlight : Bool := false
  /-- `isActive`: the scene is in the foreground (the shell's scene phase). A cold background launch has no
  active scene, so boot opens the wallet without starting foreground networking. -/
  active : Bool := false
  /-- The background tasks iOS launched before the wallet was open (id, kind, the launch's tag), in launch
  order, one per identifier: each runs once boot lands (records-test's `backgroundTaskCommands`). -/
  pendingBackgroundTasks : List (String × String × Option Nat) := []
  /-- An active or requested iOS 26 continued background sync (`bgtask.continue`), keeping a sync
  running if the person leaves the app. -/
  continuedSync : Option ContinuedSync := none
  /-- Monotonic counter giving each submitted `BGContinuedProcessingTaskRequest` a unique single-label suffix
  under `com.btcswift.app.chain-sync.*`. -/
  continuedSyncSerial : Nat := 0
  /-- Last observed outcome of a continued background sync, shown in Settings → Network → Sync. -/
  continuedSyncOutcome : ContinuedSyncOutcome := .none
  /-- An active or requested iOS 26 continued background lock search (`bgtask.continue`). -/
  continuedLockSearch : Option ContinuedLockSearch := none
  /-- Monotonic counter giving each submitted lock-search `BGContinuedProcessingTaskRequest` a unique suffix. -/
  continuedLockSearchSerial : Nat := 0
  /-- Last observed outcome of a continued background lock search. -/
  continuedLockSearchOutcome : ContinuedLockSearchOutcome := .none
  /-- Lock id for which `bgtask.continue` was refused/expired so we do not re-submit on every poll. -/
  continuedLockSearchRefusedFor : Option String := none
  /-- The generation whose 30 s Ledger scan is ticking (one chain per generation). -/
  ledgerScanGen : Option Nat := none
  /-- The Ledger the nearby card offers. -/
  nearbyLedger : Option NearbyLedger := none
  /-- The nearby card's Set up is running its chain: pair, create the account, register, verify. -/
  ledgerSetup : Option LedgerSetup := none
  deriving Repr, Inhabited

/-- An expiry's tag names this launch: the two tags are the same, or either is unknown (a shell that sends
none). As LeanNative's `BackgroundTasks.expire` matches its runs; records-test's `backgroundTaskCommands`
(an expiry naming the older launch, before and after boot). -/
def sameLaunch (expiry launch : Option Nat) : Bool :=
  match expiry, launch with
  | some a, some b => a == b
  | _, _ => true

/-! ## Messages -/

/-- What changed in people or labels, and what the screen does next. -/
inductive Done where
  | none
  | personSaved
  | senderLabeled
  | labelSaved
  deriving Repr, Inhabited, BEq

/-- What the backend (Lean wallet + network, and iOS capabilities) reports. -/
inductive Host where
  /-- Test mode at launch (E2EMode): the forced network; sent before `settingsLoaded`. -/
  | launched (forcedNetwork : Option Network)
  /-- The version on this build's bundle (`BundleInfo.versionText?`), read at launch; not sent when the
  bundle has none to read (the tests' executables). -/
  | versionRead (text : String)
  /-- A line the Zcash speed test printed, and then whether its checks passed. No generation: the measurement
  is of the device, not of a wallet. -/
  | zcashBenchLine (line : String)
  | zcashBenchDone (ok : Bool)
  | settingsLoaded (s : Settings)
  | booted (gen : Nat) (r : BootResult)
  /-- Which place was opened and the wallets kept for the network: before `booted`, and again when one is
  created, imported or restored. -/
  | walletPlace (gen : Nat) (slot : String) (wallets : List WalletSummary)
  /-- The wallet is created and onboarding finished (its iCloud backup prepared when iCloud allows). -/
  | created (gen : Nat) (walletID : String)
  | imported (gen : Nat) (walletID : String) (report : String)
  /-- The iCloud backup's status changed. -/
  | cloud (s : CloudStatus)
  /-- A restore from iCloud is done: the wallet, the verification (none: no peer yet), the restored display
  name and the backup's Advanced switch (kept for the format, not applied). -/
  | cloudRestored (gen : Nat) (walletID : String) (matchesBundle : Option Bool) (context : Option (String × Bool))
  | snapshot (gen : Nat) (s : Status) (p : SyncPhase) (settled : Bool := false)
  | records (gen : Nat) (r : Records)
  | updated (gen : Nat) (d : Done) (r : Records)
  | receiveAddress (gen : Nat) (address : String)
  | unconfirmed (gen : Nat) (address txid : String) (amount : Int)
  | failed (gen : Nat) (target : FailTarget) (cancelled : Bool := false) (message : String)
  | deleted (gen : Nat)
  /-- The open profile was named, or why not. -/
  | renamed (gen : Nat) (error : Option String)
  | resolvedRate (gen : Nat) (forInputs : SendInputs) (milli : Nat)
  | previewed (gen : Nat) (forInputs : SendInputs) (p : Preview)
  | sent (gen : Nat) (txid : String) (derivedAddresses : List String)
  | rawTransaction (gen : Nat) (txid : String) (hex : Option String)
  | relay (gen : Nat) (txid : String) (e : RelayEvent)
  | paymentLoaded (gen : Nat) (txid : String)
  | pendingRate (gen : Nat) (txid : String) (milli : Nat) (suggested : String)
  | bumpPreviewed (gen : Nat) (txid rateText : String) (p : FeeBumpPreview)
  | bumped (gen : Nat) (txid replacement : String)
  | catalogStored (gen : Nat) (stored : String)
  | peers (gen : Nat) (ps : List PeerInfo) (issues : List (String × String) := [])
  | peersReset (gen : Nat)
  | exported (gen epoch : Nat) (file : String)
  | revealed (gen epoch : Nat) (words : List String)
  | personCard (gen : Nat) (personName : String) (card : String) (address : Option String) (records : Records)
  | pasteParsed (gen : Nat) (text : String) (r : Except String PastePreview)
  | senderLookup (gen : Nat) (txid source : String) (addresses : List String)
  | multisig (gen : Nat) (o : MultisigOverview)
  | multisigChecked (gen : Nat) (text : String) (r : Except String MultisigCheck)
  | multisigAdded (gen : Nat) (id : String) (registration : Option (Except String String))
  | multisigCreated (gen : Nat) (id descriptor : String) (registration : Option (Except String String))
  | ledgerRegistered (gen : Nat) (id : String) (r : Except String Unit)
  | multisigRemoved (gen : Nat) (id : String)
  /-- "Sign and continue" filed the account's draft. -/
  | drafted (gen : Nat) (id : String)
  /-- A step of the collection (sign, Ledger, combine, a new or pasted PSBT, discard) is done; `pasted`:
  the paste field empties. -/
  | collected (gen epoch : Nat) (id : String) (pasted : Bool := false)
  /-- The payment went to the same account in another wallet on this device (its slot), which opens next. -/
  | handedOver (gen epoch : Nat) (id slot : String)
  | draftBroadcast (gen epoch : Nat) (id txid : String)
  /-- Rebroadcast or Give up on an in-flight account spend is done. -/
  | spendHandled (gen : Nat) (id txid : String)
  | ledgerPaired (gen : Nat) (id : String)
  | signerSaved (gen : Nat) (id : String)
  | signerRenamed (gen : Nat) (id : String)
  | signerRemoved (gen : Nat) (id : String)
  /-- The wallet's quantum-safe locks, read again. -/
  | locks (gen : Nat) (o : LocksOverview)
  | lockCreated (gen : Nat) (id : String)
  | locksFound (gen : Nat) (added : Nat)
  | lockMoveReviewed (gen : Nat) (move : LockMove)
  /-- A lock's search began or was stopped, its spend was announced again, or it was taken over. -/
  | lockChanged (gen : Nat) (id : String)
  /-- A CPFP child fee bump was reviewed for a signed lock spend. -/
  | lockBumpReviewed (gen : Nat) (bump : LockBump)
  /-- A CPFP child transaction for a signed lock spend was signed and broadcast. -/
  | lockBumped (gen : Nat) (id childTxid : String)
  | ledgerAddressShown (gen : Nat) (id : String) (index : Nat) (r : Except String String)
  | pasted (target : PasteTarget) (text : String)
  | copiedExpired (key : String)
  | scene (active : Bool)
  /-- The scene went inactive (still foreground: a system prompt, the app switcher): nothing changes. -/
  | sceneInactive
  /-- The screen is being recorded or mirrored (UIScreen.isCaptured): phrase grids are hidden. -/
  | captured (on : Bool)
  /-- Background App Refresh is available (`bgtask.refreshStatus`). -/
  | backgroundRefresh (available : Bool)
  /-- iOS launched the background task `id` (`refresh` or `processing`); `tag` is the shell's for this launch
  (none from a shell that sends none), and every `bgtask.complete` for it carries it. -/
  | bgtask (id kind : String) (tag : Option Nat)
  /-- iOS expired the launch `tag` of `id`. -/
  | bgtaskExpired (id kind : String) (tag : Option Nat)
  /-- `bgtask.continue` was refused (before iOS 26, Mac, or system refusal): drop the pending request,
  record the reason for Settings → Network → Sync, and stop networking if the app already moved to the background. -/
  | continuedSyncRefused (id : String) (error : String := "unavailable") (detail : String := "")
  /-- `bgtask.continue` for a lock search was refused: clear the pending request and pause if backgrounded. -/
  | continuedLockSearchRefused (id : String) (error : String := "unavailable") (detail : String := "")
  /-- Time for the next nearby-Ledger scan of generation `gen` (every 30 s while the app is open). -/
  | ledgerScanDue (gen : Nat) (again : Bool)
  /-- The Ledgers a scan saw (none: Bluetooth off, not allowed, or nothing in range). -/
  | ledgersNearby (gen : Nat) (seen : List NearbyLedger)
  deriving Inhabited

inductive SendMsg where
  | setDestination (s : String)
  | setAmount (s : String)
  | setPriority (i : Nat)
  | setOverride (s : String)
  | pasteDestination
  | openRecipients
  | choosePerson (id : String)
  | clearPerson
  /-- From: the wallet (none) or a multisig account. -/
  | setSource (account : Option String)
  /-- "Spend with": the signers now, or the account's recovery path (an account with one). -/
  | setRecovery (b : Bool)
  | review
  | sendPayment
  | editPayment
  | newPayment
  deriving Inhabited

inductive ReceiveMsg where
  | freshAddress
  | editLabel
  | setLabelDraft (s : String)
  | saveLabel
  | removeLabel
  | finishLabel
  | setOwnName (s : String)
  | setCardFor (s : String)
  | makePersonCard
  deriving Inhabited

inductive HomeMsg where
  | openPayment (txid : String)
  | openSettings
  /-- Settings → Network → `page` (the peers page loads the connected peers and the census line). -/
  | openNetwork (page : NetworkPage)
  /-- Settings → Security → Multisig accounts. -/
  | openMultisigAccounts
  /-- The home's name of the open profile: the list of profiles. -/
  | openWallets
  /-- The home's short warning, tapped: its alert (`Confirm.homeWarning`). -/
  | explainWarning (kind : HomeWarning)
  /-- The alert's settings button: Settings → Network → Sync, or Peers and routing. -/
  | warningSettings (kind : HomeWarning)
  /-- A balance card's ×: dismissed for good (`hardware` or the multi-party one). -/
  | dismissCard (hardware : Bool)
  /-- The hardware card's "Protect with a Ledger": the nearby card's setup, or pairing when none is near. -/
  | protectWithLedger
  /-- The multi-party card: the builder, for other people's keys. -/
  | buildWithOthers
  | pop
  | loadPayment
  | editRecipient (address : String) (personID : Option String)
  | removeRecipient (personID : String)
  | editPaymentLabel (address : String)
  | labelSender
  | attachSenderDestination (personID : String)
  | removeSenderLabel
  | sendToPerson (personID : String)
  | openFeeBump
  | setBumpRate (s : String)
  | reviewBump
  | bump
  deriving Inhabited

inductive SettingsMsg where
  /-- An index of `Appearance.all`. -/
  | setAppearance (i : Nat)
  | setManualPeer (s : String)
  | addManualPeer
  | removeManualPeer (i : Nat)
  | reconnect
  | setVerifyFromGenesis (b : Bool)
  | setExplorer (i : Nat)
  | setEsploraURL (s : String)
  | openReadSide
  | openPapers
  | openPaper (i : Nat)
  | closePaper
  | openZcashBench
  | runZcashBench
  | refreshPeers
  | askResetPeers
  | resetPeers
  | askDelete
  | deleteWallet
  /-- Open another of the wallets kept for this network. -/
  | selectWallet (slot : String)
  /-- Open an empty place beside them, where onboarding makes or restores one more. -/
  | addWallet
  /-- Leave that empty place for the wallet that was open. -/
  | cancelAddWallet
  | openRename
  | setRenameDraft (s : String)
  | saveRename
  | dismissTor
  -- PeerGatewaysSection
  | setGatewayMode (i : Nat)
  | setGatewayNetwork (n : Winnow.IO.PeerNetwork) (on : Bool)
  | setTorAddress (s : String)
  | setI2PAddress (s : String)
  | applyGateways
  | checkGateways
  deriving Inhabited

inductive BackupMsg where
  | openExport
  | setIncludeMnemonic (b : Bool)
  | createExport
  | confirmExport
  | reveal
  | copyPhrase
  deriving Inhabited

inductive PeopleMsg where
  | openAdd (mode : PersonMode) (address : String)
  | setName (s : String)
  | setPasted (s : String)
  | paste
  | chooseSaved (personID : String)
  | chooseFunding (address : String) (p : Provenance)
  | askInfer
  | infer
  | save
  | choose (personID : String)
  | rename (personID : String)
  | remove (personID : String)
  /-- The card sheet, for this person. -/
  | card (personID : String)
  deriving Inhabited

inductive SignerMsg where
  | openSigners
  | openSigner (id : String)
  | openKeysAdd
  | setKeysName (s : String)
  | pasteKeys
  | saveKeys
  | setSignerName (s : String)
  | renameSigner
  | removeSigner
  | pop
  deriving Inhabited

inductive MultisigMsg where
  | openAdd
  | openBuild
  | openAccount (id : String)
  | openPSBT (id : String)
  | pop
  -- MultisigAddView
  | setName (s : String)
  | setDescriptor (s : String)
  | pasteDescriptor
  | save
  -- MultisigBuildView
  | buildSetName (s : String)
  /-- "Add a member" (none) or ⊕ on member `i`: the picker. -/
  | openPicker (into : Option Nat)
  | pickSigner (id : String)
  | pickAccount (id : String)
  | pasteMemberKeys
  | removeMemberKey (member key : Nat)
  | removeMember (member : Nat)
  | setThreshold (n : Nat)
  | setWithRecovery (b : Bool)
  | setRecoveryMode (i : Nat)
  | setRecoveryThreshold (n : Nat)
  | pasteRecoveryKey
  | removeRecoveryKey
  | setRecoveryDays (n : Nat)
  | create
  /-- "Register on Ledger" (the builder's created screen, the account screen). -/
  | registerLedger (id : String)
  -- MultisigAccountView
  | newAddress
  | askRemove
  | remove
  /-- The damage notice's button, and its confirmation. -/
  | askSetAside
  | setAside
  /-- "Send from this account": the Send sheet, From this account. -/
  | sendFrom (id : String)
  /-- "Paste a PSBT from a co-signer" (the account page). -/
  | pasteForAccount (id : String)
  -- The collection step (MultisigPSBTView while the account has a draft)
  | setPasted (s : String)
  | pastePSBT
  /-- "Use this PSBT" (no draft) or "Combine" (a draft): the account named. -/
  | addPasted (id : String)
  | sign (id : String)
  /-- Another wallet on this device holds one of the account's keys: the payment goes to it, and it opens. -/
  | switchToSign (id slot : String)
  | signWithLedger (id : String)
  | broadcast (id : String)
  | askDiscard (id : String)
  | discard
  -- PaymentDetailView's Account section
  | rebroadcast (id txid : String)
  | askAbandon (id txid : String)
  | abandon
  -- LedgerPairView, LedgerVerifyAddressButton, the builder's Ledger toggle
  | openLedgerPair
  | setLedgerName (s : String)
  | pairLedger
  | verifyAddress
  deriving Inhabited

/-- The nearby-Ledger card and its Set up, and onboarding's Bluetooth card. -/
inductive LedgerCardMsg where
  /-- Set up: this phone and the Ledger, 2-of-2 or 2-of-3 with a recovery key. -/
  | setUp
  | notNow
  | setWithRecoveryKey (b : Bool)
  | pasteRecoveryKey
  /-- Create the account (after the choice). -/
  | start
  /-- The Ledger and the phone show the same address. -/
  | addressesMatch
  /-- Onboarding's Bluetooth card: ask now (the system's prompt), or not. -/
  | allowBluetooth
  | skipBluetooth
  deriving Inhabited

/-- CloudBackupView and CloudRestoreView. -/
inductive CloudMsg where
  | openBackup
  | setAutomatic (b : Bool)
  | openRestore
  | restore (id : String)
  | checkAgain
  deriving Inhabited

/-- Settings → Security → Quantum-safe locks. -/
inductive LockMsg where
  | openLocks
  | openLock (id : String)
  | pop
  | setLevel (bits : Nat)
  /-- After device authentication: a new lock of the chosen level. -/
  | create
  /-- After device authentication: look for locks made on another device. -/
  | find
  /-- "Pay from this wallet": Send, with the lock's address filled in. -/
  | pay
  | askTakeOver (id : String)
  | takeOver
  | setPriority (i : Nat)
  | setMoveRate (s : String)
  /-- Review the move of the lock on screen at the chosen priority. -/
  | review
  | dropReview
  /-- After device authentication: search for the reviewed move's spend. -/
  | start
  | cancel
  | announce
  | setBumpRate (s : String)
  | reviewBump
  | bump
  deriving Inhabited

inductive Msg where
  | createWallet
  /-- Face ID once, for the records' keys an earlier build locked behind it (`Status.recordsLocked`). -/
  | unlockRecords
  | openImport
  | setImportText (s : String)
  | pasteImport
  | importWallet
  | finishOnboarding
  | closeSheet
  | setNetwork (i : Nat)
  | switchNetwork (net : Network)
  | dismissConfirm
  | openReceive
  | openSend
  | copy (key text : String)
  | openExplorer (url exposedItem : String)
  | openURL (url : String)
  | setExpanded (key : String) (b : Bool)
  | syncNow
  | retryPeers
  | retryOpen
  | send (m : SendMsg)
  | receive (m : ReceiveMsg)
  | home (m : HomeMsg)
  | settings (m : SettingsMsg)
  | backup (m : BackupMsg)
  | people (m : PeopleMsg)
  | multisig (m : MultisigMsg)
  | signer (m : SignerMsg)
  | lock (m : LockMsg)
  | cloud (m : CloudMsg)
  | ledgerCard (m : LedgerCardMsg)
  | host (h : Host)
  deriving Inhabited

/-! ## Commands -/

/-- What the app asks of the backend. Wallet and network commands carry the generation they belong to;
sensitive ones also carry the presentation epoch. -/
inductive Cmd where
  | boot
  | saveSettings (s : Settings)
  /-- `boot()` when `isBoot` (launch, Retry), `switchNetwork` otherwise: only a boot journals `app.booted`. -/
  | openWallet (gen : Nat) (network : Network) (isBoot : Bool)
  /-- Open the wallet kept in `slot`, or with none an empty place for one to be added (`openWallet` opens the
  one that was open last). -/
  | openSlot (gen : Nat) (network : Network) (slot : Option String)
  | createWallet (gen : Nat) (network : Network)
  | importWallet (gen : Nat) (network : Network) (json : String)
  | finishOnboarding (gen : Nat)
  | refresh (gen : Nat)
  /-- An authentication and nothing else: the backend frees what waited for one (`Backend.personPresent`). -/
  | unlockRecords (gen : Nat)
  /-- The people and labels alone, read again: a payment to a person's card arrives already named. -/
  | records (gen : Nat)
  | syncNow (gen : Nat)
  | retryPeers (gen : Nat)
  | reconnect (gen : Nat) (settings : Settings)
  | receiveAddress (gen : Nat) (fresh : Bool)
  | watchAddress (gen : Nat) (address : String)
  | stopWatchingAddress
  | setReceiveLabel (gen : Nat) (address label : String)
  | copy (text : String) (policy : ClipPolicy)
  | timer (ms : Nat) (h : Host)
  | openURL (url : String)
  /-- The shell draws the app light, dark or as the system is (`appearance`). -/
  | setAppearance (a : Appearance)
  | deleteWallet (gen : Nat)
  | renameWallet (gen : Nat) (name : String)
  | startNetworking (gen : Nat) (settings : Settings)
  | stopNetworking
  | resolveRate (gen : Nat) (inputs : SendInputs) (floor : Option Nat)
  | previewSend (gen : Nat) (inputs : SendInputs)
  | sendPayment (gen : Nat) (inputs : SendInputs) (p : Preview)
  | rawTransaction (gen : Nat) (txid : String)
  | watchRelay (gen : Nat) (txid : String)
  | loadPaymentDetails (gen : Nat) (txid : String)
  | pendingFeeRate (gen : Nat) (txid : String)
  | previewFeeBump (gen : Nat) (txid rateText : String) (milli : Nat)
  | bumpFee (gen : Nat) (txid : String) (p : FeeBumpPreview)
  | catalogStatus (gen : Nat)
  | connectedPeers (gen : Nat)
  | resetPeers (gen : Nat)
  /-- Export and stage the bundle as `fileName` in a fresh `winnow-export-*` directory of tmp. -/
  | exportBundle (gen epoch : Nat) (includeMnemonic : Bool) (fileName : String)
  /-- `ExportStagingFile.remove` for that file: its staging directory goes. -/
  | removeExport (file : String)
  | revealPhrase (gen epoch : Nat)
  /-- A card for one person alone (the saved person `personID`, else by name), under the wallet's own name. -/
  | personCard (gen : Nat) (personID : Option String) (personName ownName : String)
  | parsePaste (gen : Nat) (text : String)
  | addPerson (gen : Nat) (name : String) (paste : Option String)
      (provenance : Option Provenance) (source : Option String) (labelTxid : Option String)
  /-- Rename a person and keep them saved, first attaching a destination when they had none. -/
  | editPerson (gen : Nat) (personID name : String) (attach : Option (String × Provenance × Option String))
  | updateRecipient (gen : Nat) (personID : String) (name : Option String) (saved : Bool) (fromPayment : Bool)
  | labelSender (gen : Nat) (txid personID : String)
  | removeSenderLabel (gen : Nat) (txid : String)
  | lookupSender (gen : Nat) (txid baseURL : String)
  | paste (target : PasteTarget)
  /-- Multisig accounts (`Backend.multisig*`). -/
  | multisigOverview (gen : Nat)
  | checkMultisigDescriptor (gen : Nat) (text : String)
  | addMultisigAccount (gen : Nat) (name descriptor : String)
  | removeMultisigAccount (gen : Nat) (id : String)
  | setAsideMultisig (gen : Nat)
  | newMultisigAddress (gen : Nat) (id : String)
  | createMultisigAccount (gen : Nat) (name : String) (threshold : Nat)
      (members : List (List String × Option Nat)) (recovery : Option MultisigRecovery)
  | registerLedger (gen : Nat) (id : String)
  | pairLedger (gen : Nat) (name : String)
  | addSignerKeys (gen : Nat) (name text : String)
  | renameSigner (gen : Nat) (id name : String)
  | removeSigner (gen : Nat) (id : String)
  | verifyLedgerAddress (gen : Nat) (id : String) (index : Nat)
  /-- "Sign and continue", after device authentication ("Sign this multisig payment"). -/
  | signAndDraft (gen : Nat) (inputs : SendInputs) (p : Preview)
  /-- After device authentication ("Sign this multisig payment"). -/
  | signDraft (gen epoch : Nat) (id : String)
  | handOverDraft (gen epoch : Nat) (id slot : String)
  | signDraftWithLedger (gen epoch : Nat) (id : String)
  | adoptDraft (gen epoch : Nat) (id psbt : String)
  | broadcastDraft (gen epoch : Nat) (id : String)
  | discardDraft (gen epoch : Nat) (id : String)
  | rebroadcastSpend (gen : Nat) (id txid : String)
  | abandonSpend (gen : Nat) (id txid : String)
  /-- Quantum-safe locks (`Backend.locksOverview` and the fields after it). -/
  | locksOverview (gen : Nat)
  /-- After device authentication ("Make a quantum-safe lock"). -/
  | createLock (gen : Nat) (level : Nat)
  /-- After device authentication ("Look for this wallet's quantum-safe locks"). -/
  | findLocks (gen : Nat)
  | takeOverLock (gen : Nat) (id : String)
  | previewLockMove (gen : Nat) (id : String) (priority : Nat) (overrideMilli : Option Nat := none)
  /-- After device authentication ("Move this lock's coins to your wallet"). -/
  | startLockMove (gen : Nat) (move : LockMove)
  | cancelLockMove (gen : Nat) (id : String)
  /-- Pause a running search without dropping its progress, saving its checkpoint on disk. -/
  | pauseLockMove (gen : Nat) (id : String)
  /-- Save a running search's checkpoint cleanly and then complete its expired `BGContinuedProcessingTask`. -/
  | expireLockSearch (gen : Nat) (lockId taskId : String) (tag : Option Nat)
  | announceLock (gen : Nat) (id : String)
  | previewLockBump (gen : Nat) (id rateText : String) (milli : Nat)
  /-- After device authentication ("Speed up this lock spend"). -/
  | bumpLockFee (gen : Nat) (bump : LockBump)
  /-- `e2e?.journal(name, fields:)` for what happens in the Model (test mode only; nothing otherwise). -/
  | journal (name : String) (fields : List (String × String))
  /-- Ask the shell whether Background App Refresh is on (`bgtask.refreshStatus`). -/
  | backgroundRefreshStatus
  /-- `discoverCloudBackups()`. -/
  | discoverCloud
  | setAutomaticCloud (enabled : Bool)
  /-- `restoreCloudBackup(_:)` (the backend authenticates). -/
  | restoreCloud (gen : Nat) (network : Network) (id : String)
  /-- `cloudBackups.suspend()` (CloudRestoreView's `cancel()`). -/
  | suspendCloud
  /-- The scene phase, for the iCloud side (a foreground session may prepare once; the background suspends). -/
  | cloudScene (active : Bool)
  /-- `BackgroundSyncScheduler.schedule()`: one refresh and one processing request, each replacing its own. -/
  | scheduleBackgroundTasks
  /-- Run the launched task `id` as one bounded background check (`BackgroundSyncRun`), then complete it,
  naming the launch's `tag`. -/
  | runBackgroundTask (id kind : String) (tag : Option Nat) (settings : Settings)
  /-- The task's expiration handler: the run of launch `tag` is cancelled and completes unsuccessfully once it
  drains. An expiry with no run under `id` (it has already completed), or naming an older launch than the
  run's (`sameLaunch`), is ignored: the shell has its one answer, and the newer run is left alone.
  records-test's `backgroundTaskCommands`. -/
  | expireBackgroundTask (id : String) (tag : Option Nat)
  /-- Answer the shell that launch `tag` of task `id` is over without running it: iOS expired it while the app
  was still booting, so no run was ever made for it (records-test's `backgroundTaskCommands`). -/
  | completeBackgroundTask (id : String) (success : Bool) (tag : Option Nat)
  /-- Submit an iOS 26 continued processing task (`bgtask.continue`) while the app is foreground-active so
  a manual sync keeps running in a Live Activity if the person leaves the app. -/
  | continueBackgroundSync (id title subtitle : String)
  /-- Report progress for a running continued sync (`bgtask.progress`); iOS expires continued work that
  reports no progress. -/
  | progressBackgroundSync (id : String) (tag : Option Nat) (completed total : Nat) (title subtitle : String)
  /-- Submit an iOS 26 continued processing task (`bgtask.continue`) while foreground-active for a lock search. -/
  | continueBackgroundLockSearch (id title subtitle : String)
  /-- Report progress for a running continued lock search (`bgtask.progress`). -/
  | progressBackgroundLockSearch (id : String) (tag : Option Nat) (completed total : Nat) (title subtitle : String)
  /-- Look for Ledgers advertising nearby, without connecting (`ble.scan`). -/
  | scanLedgers (gen : Nat)
  /-- Ask for Bluetooth (`ble.state`, which makes iOS ask the person the first time). -/
  | askBluetooth
  /-- Run the Zcash arithmetic benchmark (`PastaBench.run`) on a thread of its own, posting each line. -/
  | runZcashBench
  deriving Inhabited

instance : Lean.ToJson Cmd := ⟨fun _ => Lean.Json.null⟩

/-- `Review payment` is enabled when the amount is a positive number of sats and there is a destination
or a saved person. -/
def canReview (i : SendInputs) : Bool :=
  (i.personID.isSome || !i.destination.trimAscii.isEmpty) &&
  (match i.amount.trimAscii.copy.toNat? with | some n => n > 0 | none => false)

def networks : List Network := [.mainnet, .signet]

/-! ## Small helpers every area uses -/

def Model.topSheet (m : Model) : Option Sheet := m.sheets.getLast?
def Model.hasSheet (m : Model) (s : Sheet) : Bool := m.sheets.contains s
def Model.present (m : Model) (s : Sheet) : Model := { m with sheets := m.sheets ++ [s], confirm := none }

/-- What the open profile is called: its name, or "Wallet" and its id. -/
def Model.walletLabel (m : Model) : String :=
  match m.wallets.find? (·.slot == m.slot) with
  | some w => w.label
  | none => s!"Wallet {m.walletID.getD ""}"
def Model.isExpanded (m : Model) (key : String) : Bool := m.expanded.contains key
def Model.person? (m : Model) (id : String) : Option Person := m.records.people.find? (·.id == id)
/-- The row a payment screen shows for a transaction id: the merged list's, else the wallet's own entry. -/
def Model.historyItem? (m : Model) (txid : String) : Option HistoryItem :=
  match m.status.payments.find? (·.item.txid == txid) with
  | some row => some row.item
  | none => m.status.history.find? (·.txid == txid)

def Model.payment? (m : Model) (txid : String) : Option DisplayedPayment :=
  match m.status.payments.find? (·.item.txid == txid) with
  | some row => some row
  | none => (m.status.history.find? (·.txid == txid)).map fun e => { item := e, source := .wallet }

/-- Leave the current wallet/network generation: every answer still in flight is dropped. -/
def Model.nextGeneration (m : Model) : Model :=
  { m with generation := m.generation + 1, epoch := m.epoch + 1, spendingInFlight := false }

/-- Leave the current wallet: answers about its accounts, signers and Ledger are dropped too. -/
def Model.nextWallet (m : Model) : Model :=
  let m := m.nextGeneration
  { m with walletGeneration := m.generation }

/-- An answer that ends an operation on this wallet (a payment, its accounts, signers or Ledger): it counts
across trips to the background (the phone locks while the person approves on the Ledger), not from another
wallet or network. -/
def Model.sameWallet (m : Model) (g : Nat) : Bool := m.walletGeneration ≤ g && g ≤ m.generation

end WinnowApp
