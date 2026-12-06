import Lean.Data.Json
import Winnow.IO.Gateways

/-! The app-facing view of the wallet: what the screens show, already derived (the Model never holds
WalletCore objects, only these summaries). Mirrors AppModel's `Status`, `SyncPhase`, settings, stage,
and the records (people, labels) the screens read. The `Backend` fills them. -/

namespace WinnowApp
open Lean

inductive Network where
  | mainnet
  | signet
  | regtest
  deriving Repr, BEq, Inhabited, ToJson, FromJson

/-- A wallet kept on this device for a network: its id, the slot its directory is (empty for the network's
own), and whether it is the one open. -/
structure WalletSummary where
  id : String
  slot : String
  active : Bool := false
  /-- The name the person gave it; empty for none. -/
  name : String := ""
  deriving Repr, BEq, Inhabited

/-- How a wallet is called: its name, or "Wallet" and its id. -/
def WalletSummary.label (w : WalletSummary) : String := if w.name.isEmpty then s!"Wallet {w.id}" else w.name

/-- How the app is drawn: as the system is, or always light or always dark (the shell's `appearance`). -/
inductive Appearance where
  | system
  | light
  | dark
  deriving Repr, BEq, Inhabited, ToJson, FromJson

def Appearance.all : List Appearance := [.system, .light, .dark]

def Appearance.label : Appearance → String
  | .system => "System"
  | .light => "Light"
  | .dark => "Dark"

/-- The `appearance` capability's `style`. -/
def Appearance.style : Appearance → String
  | .system => "system"
  | .light => "light"
  | .dark => "dark"

def Network.name : Network → String
  | .mainnet => "mainnet"
  | .signet => "signet"
  | .regtest => "regtest"

/-- The network as the app names it (a test session can run on a local regtest node, which is not signet). -/
def Network.label : Network → String
  | .mainnet => "Mainnet"
  | .signet => "Signet"
  | .regtest => "Regtest"

inductive Explorer where
  | blockstream
  | mempool
  | custom
  deriving Repr, BEq, Inhabited, ToJson, FromJson

/-- The settings Winnow keeps per network (#81: a signet peer or explorer must never be used on mainnet). -/
structure NetworkSettings where
  manualPeers : List String := []
  esploraURL : String := ""
  explorer : Explorer := .blockstream
  deriving Repr, Inhabited, BEq, ToJson

instance : ToJson Winnow.IO.PeerGatewaySettings := ⟨Winnow.IO.PeerGatewaySettings.toJson⟩

/-- AppModel's settings (UserDefaults in the original; `settings.json` here). -/
structure Settings where
  network : Network := .mainnet
  appearance : Appearance := .system
  verifyFromGenesis : Bool := false
  ownDisplayName : String := ""
  /-- The removed Tor option was on (shown once, then cleared). -/
  torRemovedNotice : Bool := false
  mainnet : NetworkSettings := {}
  signet : NetworkSettings := {}
  regtest : NetworkSettings := {}
  /-- `peerGatewaySettings` (global, not per network): Automatic, Direct only, or the manual gateways. -/
  peerGatewaySettings : Winnow.IO.PeerGatewaySettings := {}
  /-- The home's "more than a phone should hold alone" card was dismissed (`Pure.lean`'s thresholds). -/
  hardwareCardDismissed : Bool := false
  /-- The home's "Large amounts invite wrench attacks" card was dismissed. -/
  multipartyCardDismissed : Bool := false
  /-- The nearby Ledgers answered Not now, by the identifier their advertisement carries. -/
  ledgersNotNow : List String := []
  /-- Onboarding's Bluetooth card was shown (once, whatever was answered). -/
  bluetoothIntroShown : Bool := false
  deriving Repr, Inhabited, ToJson

/-- Reads every field with its default when absent, so a settings file from an older build still loads. -/
instance : FromJson NetworkSettings where
  fromJson? j := pure
    { manualPeers := (j.getObjValAs? (List String) "manualPeers").toOption.getD []
      esploraURL := (j.getObjValAs? String "esploraURL").toOption.getD ""
      explorer := (j.getObjValAs? Explorer "explorer").toOption.getD
        (if ((j.getObjValAs? String "esploraURL").toOption.getD "").isEmpty then .blockstream else .custom) }

instance : FromJson Settings where
  fromJson? j := pure
    { network := (j.getObjValAs? Network "network").toOption.getD .mainnet
      appearance := (j.getObjValAs? Appearance "appearance").toOption.getD .system
      verifyFromGenesis := (j.getObjValAs? Bool "verifyFromGenesis").toOption.getD false
      ownDisplayName := (j.getObjValAs? String "ownDisplayName").toOption.getD ""
      torRemovedNotice := (j.getObjValAs? Bool "torRemovedNotice").toOption.getD false
      mainnet := (j.getObjValAs? NetworkSettings "mainnet").toOption.getD {}
      signet := (j.getObjValAs? NetworkSettings "signet").toOption.getD {}
      regtest := (j.getObjValAs? NetworkSettings "regtest").toOption.getD {}
      hardwareCardDismissed := (j.getObjValAs? Bool "hardwareCardDismissed").toOption.getD false
      multipartyCardDismissed := (j.getObjValAs? Bool "multipartyCardDismissed").toOption.getD false
      ledgersNotNow := (j.getObjValAs? (List String) "ledgersNotNow").toOption.getD []
      bluetoothIntroShown := (j.getObjValAs? Bool "bluetoothIntroShown").toOption.getD false
      -- absent: Automatic; present but unreadable: offline (`PeerGatewaySettings.unreadable`)
      peerGatewaySettings := match j.getObjVal? "peerGatewaySettings" with
        | .ok v => (Winnow.IO.PeerGatewaySettings.ofJson? v).getD Winnow.IO.PeerGatewaySettings.unreadable
        | .error _ => {} }

/-- `networkScopedSettings`: the peers and explorer of the selected network. -/
def Settings.scoped (s : Settings) : NetworkSettings :=
  match s.network with
  | .mainnet => s.mainnet
  | .signet => s.signet
  | .regtest => s.regtest

def Settings.withScoped (s : Settings) (f : NetworkSettings → NetworkSettings) : Settings :=
  match s.network with
  | .mainnet => { s with mainnet := f s.mainnet }
  | .signet => { s with signet := f s.signet }
  | .regtest => { s with regtest := f s.regtest }

def Settings.manualPeers (s : Settings) : List String := s.scoped.manualPeers

/-- One output of a wallet transaction, as the payment screens need it (the backend decodes the
transaction and renders each script; `address` is none for a non-standard script). -/
structure TxOut where
  index : Nat
  address : Option String
  /-- scriptPubKey, hex -/
  script : String
  amount : Nat
  /-- One of the wallet's own watch scripts (receive or change). -/
  ownedByWallet : Bool
  deriving Repr, Inhabited, BEq

/-- One row of the activity list (Winnow's `HistoryEntry`, with the transaction already decoded). -/
structure HistoryItem where
  /-- display hex -/
  txid : String
  height : Nat
  received : Int
  spent : Int
  fee : Option Int
  replacedBy : Option String := none
  /-- The decoded outputs; none while the raw transaction is not stored on this phone. -/
  outputs : Option (List TxOut) := none
  /-- Addresses this payment's inputs reveal (`FundingSources`), already rendered. -/
  fundingAddresses : List String := []
  deriving Repr, Inhabited, BEq

def HistoryItem.net (h : HistoryItem) : Int := h.received - h.spent

/-- `DisplayedPayment.Source`: whose payment a Transactions row is. -/
inductive PaymentSource where
  | wallet
  | account (name : String)
  /-- The same transaction in two histories: `from` paid `to` ("Wallet" or an account's name), `amount` sats. -/
  | transfer («from» to : String) (amount : Nat)
  /-- An account's draft: `signatures` reads "1 of 2". -/
  | draft (name signatures : String)
  deriving Repr, Inhabited, BEq

/-- `DisplayedPayment`: one row of the one Transactions list (wallet, account, transfer or draft). -/
structure DisplayedPayment where
  item : HistoryItem
  source : PaymentSource
  /-- The account whose history `item` comes from; none for the wallet's. -/
  accountID : Option String := none
  deriving Repr, Inhabited, BEq

def DisplayedPayment.isDraft (p : DisplayedPayment) : Bool := p.source matches .draft ..

/-- The account named on the row, if any. -/
def DisplayedPayment.accountName (p : DisplayedPayment) : Option String :=
  match p.source with
  | .wallet => none
  | .account n | .draft n _ => some n
  | .transfer f t _ => some (if f == "Wallet" then t else f)

/-- AppModel's `Status`. -/
structure Status where
  /-- The wallet's own coins. -/
  balance : Int := 0
  /-- Some of the records' files are sealed with a key the Keychain gives only to the person
  (`RecordsReal.refusedStoreKeys`): they read as damaged until the person authenticates once. -/
  recordsLocked : Bool := false
  /-- The multisig accounts' live coins, which need co-signers to move. -/
  accountsBalance : Int := 0
  utxoCount : Nat := 0
  /-- The wallet's own history. -/
  history : List HistoryItem := []
  /-- The one Transactions list: wallet, accounts, transfers and drafts, newest first (drafts on top). -/
  payments : List DisplayedPayment := []
  feeBumpable : List String := []
  peerCount : Nat := 0
  tipHeight : Nat := 0
  nextScanHeight : Nat := 0
  syncing : Bool := false
  lastSyncError : Option String := none
  relayStoreQuarantined : Option String := none
  feeFloorMilli : Option Nat := none
  /-- `activePeerGateways`: the routing in effect (discovered, manual or clearnet). -/
  activeGateways : Winnow.IO.PeerGatewayConfiguration := {}
  /-- `discoveringGateways`: Automatic is asking the tailnet for its gateways. -/
  discoveringGateways : Bool := false
  /-- Whether a sync stack is currently built (`c.stack.isSome`) or being built (`c.buildingStack`). -/
  hasStack : Bool := false
  buildingStack : Bool := false
  /-- `transientSyncError` / `transientSyncFailures`: the message the last dropped or slow peer left and how
  many passes in a row ended so (`simpleSyncError`). -/
  transientSyncError : Option String := none
  transientSyncFailures : Nat := 0
  /-- `lastCompleteCheck`, as "5 min" for "Chain last checked 5 min ago" (none: never fully checked). -/
  lastCheckedAgo : Option String := none
  deriving Repr, Inhabited

/-- One saved iCloud backup of this network (`ICloudBackupSummary`), its date as the screens show it. -/
structure CloudBackupInfo where
  id : String
  savedAtText : String
  /-- The wallet the backup is of, when this device could read it (its key had arrived). -/
  walletID : Option String := none
  deriving Repr, Inhabited, BEq

/-- Why automatic iCloud backup or restore cannot run right now. -/
inductive CloudIssue where
  /-- Not signed into iCloud, or iCloud access is restricted/denied. -/
  | signedOut
  /-- The backup's wrapping key has not arrived from iCloud Keychain yet (or iCloud Keychain refused to save it). -/
  | keychainUnavailable
  /-- Transient network or iCloud service hiccup; Winnow retries automatically. -/
  | offline
  /-- The Apple Account's iCloud storage is full. -/
  | storageFull
  /-- The device switched to a different Apple Account than the one this backup is bound to. -/
  | accountChanged
  /-- A saved iCloud backup could not be decoded or verified safely. -/
  | unreadableBackup
  /-- Automatic iCloud recovery requires a recovery phrase (e.g. an account-key-only wallet). -/
  | unsupportedWallet
  /-- This build of Winnow does not have the iCloud entitlement. -/
  | unavailableInBuild
  /-- Local iCloud backup preferences or configuration file could not be read. -/
  | settingsUnreadable
  /-- Device authentication (Face ID / passcode) is needed to start automatic backup. -/
  | authenticationRequired
  /-- A local backup preparation or update failed unexpectedly; Winnow will try again. -/
  | backupFailed
  deriving Repr, Inhabited, BEq

/-- Whether an issue is a transient reachability/service hiccup that Winnow retries quietly on its own. -/
def CloudIssue.isTransient : CloudIssue → Bool
  | .offline => true
  | _ => false

/-- Plain user-facing explanation of an iCloud backup issue. -/
def CloudIssue.message : CloudIssue → String
  | .signedOut => "Sign in to your Apple Account in Settings and turn on iCloud and Passwords & Keychain."
  | .keychainUnavailable => "Waiting for your backup key from iCloud Keychain. Check that Passwords & Keychain is on in Settings."
  | .offline => "Can’t reach iCloud right now. Winnow will try again automatically."
  | .storageFull => "Your iCloud storage is full. Free up space in iCloud Settings to keep backing up."
  | .accountChanged => "Your Apple Account changed. Sign back into the original account, or turn automatic backup off and on in Settings → Backup → iCloud backup to use this account."
  | .unreadableBackup => "This iCloud backup couldn’t be read safely. Your existing wallet was not replaced."
  | .unsupportedWallet => "Automatic iCloud backup isn’t available for wallets without a recovery phrase."
  | .unavailableInBuild => "iCloud backup isn’t available in this build of Winnow."
  | .settingsUnreadable => "Automatic backup settings couldn’t be read. Your previous iCloud backup is unchanged."
  | .authenticationRequired => "Authenticate with Face ID or passcode to start automatic iCloud backup."
  | .backupFailed => "Couldn’t update your iCloud backup right now. Winnow will try again."

/-- Outcome of `Backend.restoreCloudBackup`: either restored, or cancelled before completion. -/
inductive RestoreOutcome where
  | restored (walletID : String) (matchesBundle : Option Bool) (context : Option (String × Bool))
  | cancelled
  deriving Repr, BEq, Inhabited

/-- `CloudBackupController` as the screens read it (`automaticEnabled`, `enabled`, `statusTitle`,
`lastSaved`, `issue`, `busy`, `available`) and AppModel's `cloudRestoreNotice`. -/
structure CloudStatus where
  automaticEnabled : Bool := true
  enabled : Bool := false
  statusTitle : String := "Not backed up"
  lastSavedText : Option String := none
  /-- How long ago that was ("5 min"), for the Settings row. -/
  lastSavedAgo : Option String := none
  issue : Option CloudIssue := none
  busy : Bool := false
  available : List CloudBackupInfo := []
  restoreNotice : Option String := none
  /-- How keeping accounts and Ledgers in step with the person's other devices stands: when their backups were
  last read ("Checked 2 min ago"), or why they could not be. None before the first look, and in test mode. -/
  devicesNote : Option String := none
  deriving Repr, Inhabited, BEq

/-! ## Typed failure routing (`Host.failed`) -/

inductive WalletFail where
  | openWallet
  | create
  | importWallet
  | cloudRestore
  | delete
  | unlock
  | sync
  deriving Repr, BEq, Inhabited

inductive PaymentFail where
  | receive
  | label
  | send
  | rate
  | payment
  | feeBump
  deriving Repr, BEq, Inhabited

inductive SettingsFail where
  | peers
  | catalog
  | exportBundle
  | reveal
  deriving Repr, BEq, Inhabited

inductive PeopleFail where
  | personCard
  | person
  | recipients
  deriving Repr, BEq, Inhabited

inductive MultisigFail where
  | overview
  | add
  | build
  | account
  | spend
  | ledgerPair
  | signerKeys
  | signer
  | collect (epoch : Nat)
  deriving Repr, BEq, Inhabited

/-- Which screen or operation a backend failure (`Host.failed`) belongs to. -/
inductive FailTarget where
  | wallet (t : WalletFail)
  | payment (t : PaymentFail)
  | settings (t : SettingsFail)
  | people (t : PeopleFail)
  | multisig (t : MultisigFail)
  /-- The quantum-safe locks' screens. -/
  | locks
  deriving Repr, BEq, Inhabited

/-- AppModel's `SyncPhase`. -/
inductive SyncPhase where
  | idle
  | connecting (connected target : Nat)
  | headers (synced estimate : Nat)
  | filters (scanned tip : Nat)
  | synced
  | peerDiscoveryFailed
  deriving Repr, BEq, Inhabited

inductive SyncSummary where
  | syncing
  | synced
  | peersUnavailable
  deriving Repr, BEq

/-- `SyncPhase.summary`: the one line a beginner reads. -/
def SyncPhase.summary (p : SyncPhase) (syncing : Bool) : SyncSummary :=
  match p with
  | .peerDiscoveryFailed => .peersUnavailable
  | .synced => if syncing then .syncing else .synced
  | _ => .syncing

def SyncPhase.headerTipMayLagNetwork : SyncPhase → Bool
  | .filters .. | .synced => false
  | _ => true

inductive Stage where
  | loading
  | onboarding
  | ready
  | storageDamaged (message : String)
  deriving Repr, BEq, Inhabited

/-! ## People, labels -/

inductive Provenance where
  | supplied
  | localFunding
  | explorerFunding
  deriving Repr, BEq, Inhabited

/-- `PersonRecord`, as the screens read it. -/
structure Person where
  id : String
  name : String
  /-- Whether the person can be paid, and whether each payment derives a fresh address. -/
  payTo : Option Bool := none
  nextPaymentIndex : Nat := 0
  savedRecipient : Option Bool := none
  provenance : Option Provenance := none
  /-- Whether this wallet has issued the person a card of their own. -/
  hasCard : Bool := false
  deriving Repr, Inhabited, BEq

def Person.isSavedRecipient (p : Person) : Bool := p.payTo.isSome && p.savedRecipient != some false

/-- People and local labels, as one snapshot (each mutation answers with a fresh one). -/
structure Records where
  people : List Person := []
  /-- txid (display hex) → person id -/
  senderByTxid : List (String × String) := []
  /-- scriptPubKey hex → person id (`recipientByScript`) -/
  recipientByScript : List (String × String) := []
  /-- address → the owner's note (`ReceiveAddressLabelStore`) -/
  receiveLabels : List (String × String) := []
  peopleStorageNotice : Option String := none
  receiveLabelStorageNotice : Option String := none
  deriving Repr, Inhabited

/-! ## Results of individual operations -/

/-- What `PersonPaste.parse` read from a pasted address or card. -/
structure PastePreview where
  name : Option String := none
  /-- `some fresh` when it can be paid. -/
  payTo : Option Bool := none
  deriving Repr, Inhabited, BEq

/-- A connected peer (SettingsView.PeerInfo). -/
structure PeerInfo where
  endpoint : String
  userAgent : String
  startHeight : Int
  /-- BIP133 feefilter, sat/kvB -/
  feeFilter : Option Nat
  network : Winnow.IO.PeerNetwork := .clearnet
  deriving Repr, Inhabited

/-- `FeeBumpPreview`. -/
structure FeeBumpPreview where
  feeRateMilli : Nat
  fee : Nat
  change : Option Nat
  deriving Repr, Inhabited, BEq

/-- One broadcaster or mempool-window event about a sent transaction. -/
inductive RelayEvent where
  | announced (peerCount : Nat)
  | requested (peer : String)
  | echoed (peer : String)
  | feeFloorExceeded
  | confirmed
  deriving Repr, Inhabited

end WinnowApp

namespace WinnowApp

/-! ## Multisig accounts (Settings → Security) -/

/-- One output of a reviewed spend. -/
structure MultisigOutputLine where
  owned : Bool
  amount : Nat
  /-- The address, or the script in hex. -/
  address : String
  deriving Repr, Inhabited, BEq

/-- `MultisigSigningProgress`. -/
structure MultisigProgress where
  complete : Bool := false
  phoneHolds : Bool := false
  phoneUnsigned : Bool := false
  ledgerHolds : Bool := false
  ledgerUnsigned : Bool := false
  deriving Repr, Inhabited, BEq

def MultisigProgress.signedHere (p : MultisigProgress) : Bool := p.phoneHolds && !p.phoneUnsigned

/-- `MultisigSigningProgress.nextStep`: the signing screen's footer. -/
def MultisigProgress.nextStep (p : MultisigProgress) : String :=
  if p.complete then "Enough signatures verify. Finalize and broadcast."
  else if p.ledgerUnsigned then
    if p.signedHere then "Sign with the Ledger: check the payment on its screen before approving."
    else "Add this phone's signature and the Ledger's, in either order. Check the payment on the Ledger's screen."
  else if p.signedHere then "Share the PSBT below with the other signers, then combine their signed copies here."
  else "Check the payment, then add this phone's signature. Signers can sign in any order."

/-- Another wallet kept on this device that holds one of the account's keys: which wallet, and whether it has
yet to sign the payment on the screen. -/
structure HeldKey where
  walletID : String
  unsigned : Bool
  /-- Its place on this device, to switch to, and what it is called. -/
  slot : String := ""
  name : String := ""
  deriving Repr, Inhabited, BEq

/-- `MultisigSigningScreen`: the review, the verified signatures per usable path, and the progress. -/
structure MultisigScreen where
  outputs : List MultisigOutputLine
  inputTotal : Nat
  fee : Nat
  /-- Per usable path: is it the recovery path, verified signatures, threshold. -/
  signatures : List (Bool × Nat × Nat)
  /-- Per usable path: the row's title and its UI-test identifier (`signaturesTitle`, `signatureCountIdentifier`). -/
  signatureTitles : List (String × String) := []
  progress : MultisigProgress
  /-- The other wallets kept on this device that hold a key of this account (`progress` is the open wallet's). -/
  heldKeys : List HeldKey := []
  deriving Repr, Inhabited, BEq

def MultisigScreen.recoveryUsable (s : MultisigScreen) : Bool := s.signatures.any (·.1)

/-- An account's draft as the screens show it (`MultisigSigningSections`): the PSBT to share (BIP174 v0),
its txid, its review, and the signatures on its best leaf. -/
structure MultisigDraftInfo where
  psbt : String
  txid : String
  screen : Option MultisigScreen := none
  reviewError : Option String := none
  /-- "1 of 2" (`bestLeafSignatures`). -/
  signatures : String := ""
  deriving Repr, Inhabited, BEq

/-- One live coin of a multisig account, as MultisigAccountView lists it. -/
structure MultisigCoin where
  amount : Nat
  /-- "txid…:vout · receive 3 · block 120" -/
  line : String
  /-- `recoveryUnlockHeight(of:)`. -/
  recoveryFrom : Option Nat := none
  deriving Repr, Inhabited, BEq

/-- A `MultisigAccountRecord` and its account, as the multisig screens show them. -/
structure MultisigInfo where
  id : String
  name : String
  descriptor : String
  balance : Int
  /-- "2 of 3"; none when the descriptor no longer reads as an account. -/
  policy : Option String := none
  /-- `MultisigAccountView.recoveryText`. -/
  recovery : Option String := none
  /-- The paired Ledger's master fingerprint (`%08x`). -/
  ledgerFingerprint : Option String := none
  /-- The registered Ledger as the account screen names it: "Nano X · 5992698d", or the fingerprint. -/
  ledgerName : Option String := none
  /-- `LedgerMultisig.namesALedgerKey` and no registration yet: "Register on Ledger". -/
  needsLedgerRegistration : Bool := false
  isNested : Bool := false
  /-- A nested account's members section: its header and one line per member (or per leaf). -/
  membersHeader : Option String := none
  memberLines : List String := []
  /-- Whether this phone builds the account's payments (Send's "From", the account's "Send from this
  account"). Not for a SegWit v0 account, `wsh(sortedmulti(…))`: whoever holds its fixed key builds them, and
  this phone checks and signs the PSBT. -/
  buildsPayments : Bool := true
  /-- `signerExpressions`, `threshold`, `signers.count`: the builder's picker offers the account as one member. -/
  signerExpressions : List String := []
  threshold : Nat := 0
  signerCount : Nat := 0
  /-- The payment this phone is collecting signatures for. -/
  draft : Option MultisigDraftInfo := none
  /-- Spends this phone broadcast that no block has taken (display-hex txids). -/
  inFlight : List String := []
  /-- The open wallet's key is one of the account's: it is among this wallet's accounts, and its money in
  this wallet's balance. -/
  signsHere : Bool := true
  /-- Otherwise, the name of another wallet on this device whose key is one of the account's. -/
  signsIn : Option String := none
  nextReceiveIndex : Nat := 0
  receiveAddress : Option String := none
  coins : List MultisigCoin := []
  /-- What a PSBT's review depends on (`TrustedState`: coins and frontiers): a change re-reviews it. -/
  trusted : String := ""
  /-- No key of the account is this device's (it came from another of the person's devices, whose wallet is a
  different one): the account shows here, and this device cannot sign for it. -/
  watchOnly : Bool := false
  deriving Repr, Inhabited, BEq

/-- An account another of the person's devices has, on its way here: shown by name until this device has
scanned the blocks between that device's and its own. -/
structure ArrivingInfo where
  id : String
  name : String
  /-- Why it waits, when it is not only a matter of scanning. -/
  note : Option String := none
  deriving Repr, Inhabited, BEq

def MultisigInfo.hasRecovery (a : MultisigInfo) : Bool := a.recovery.isSome

/-- A `SignerRecord` as Settings → Security → Hardware wallets and keys and the builder's picker show it. -/
structure SignerInfo where
  id : String
  isLedger : Bool
  name : String
  /-- `[fp/path]xpub…/<0;1>/*`, one or more. -/
  keys : List String
  /-- `SignerLabel.keysText`: "5992698d" for a Ledger, "6824f543 · 1a2b3c4d" for saved keys. -/
  keysText : String
  /-- A Ledger paired on another of the person's devices that has not yet answered on this one. -/
  elsewhere : Bool := false
  deriving Repr, Inhabited, BEq

/-- `multisigAccounts`, `multisigStorageNotice`, this wallet's key expression (`multisigKeyExpression`),
and the signer list (`signers`, `signerStorageNotice`). -/
structure MultisigOverview where
  accounts : List MultisigInfo := []
  notice : Option String := none
  keyExpression : Option String := none
  /-- `SignerLabel.fingerprint` of this phone's key. -/
  ownFingerprint : Option String := none
  signers : List SignerInfo := []
  signerNotice : Option String := none
  /-- Accounts on their way from another of the person's devices. -/
  arriving : List ArrivingInfo := []
  deriving Repr, Inhabited, BEq

def MultisigOverview.ledgers (o : MultisigOverview) : List SignerInfo := o.signers.filter (·.isLedger)
def MultisigOverview.savedKeys (o : MultisigOverview) : List SignerInfo := o.signers.filter (!·.isLedger)

/-- What a use of the multisig accounts says while their file's key cannot be read (a locked phone). The sync
tells this refusal, which passes by itself, from a damaged file's, which waits for the person. -/
def multisigUnavailableText : String :=
  "Winnow could not read its multisig accounts while this device is locked. They are read again once it is unlocked."

/-- What a pasted descriptor reads as (MultisigAddView's `validation`). -/
structure MultisigCheck where
  policy : String
  firstAddress : Option String
  /-- A paired Ledger holding a key of the account, which approves it after Save. -/
  ledgerName : Option String := none
  /-- The recovery path in words ("after 4320 blocks: the recovery key"), when the account has one. -/
  recovery : Option String := none
  /-- What the person must know before saving: this phone is on the recovery path only. -/
  warning : Option String := none
  deriving Repr, Inhabited, BEq

/-- `MultisigBuildView.recoveryPlan`. -/
inductive MultisigRecovery where
  | fewerSigners (threshold blocks : Nat)
  | separateKey (key : String) (blocks : Nat)
  deriving Repr, Inhabited, BEq

/-- A PSBT in hand: its v2 Base64 (the working copy), the BIP174 v0 text to share, and its review. -/
structure MultisigPSBT where
  psbt : String
  output : Option String
  screen : Option MultisigScreen
  reviewError : Option String := none
  deriving Repr, Inhabited, BEq

/-! ## Quantum-safe locks (Settings → Security; `Real/Pqsb.lean`, `docs/quantum-safe-locks.md`) -/

/-- Whether quantum-safe locks are offered on a network (experimentally enabled on mainnet, signet, and regtest). -/
def Network.offersLocks : Network → Bool
  | .mainnet | .signet | .regtest => true

/-- Where a lock is, as the screens tell it apart. -/
inductive LockPhase where
  /-- Being looked for on the chain: its address is not shown yet. -/
  | checking
  /-- Looked for and never paid: the address is shown, to be paid once. -/
  | fresh
  /-- Paid, by a payment this device made or after the person took it over. -/
  | funded
  /-- Paid by a payment this device did not make: spending it waits for the person's word. -/
  | inherited
  /-- The search for its spend is running. -/
  | searching
  /-- The spend is signed and kept: it can only be announced again. -/
  | signed
  /-- A block has the spend. -/
  | spent
  /-- A block spent the coin with another transaction. -/
  | spentElsewhere
  deriving Repr, Inhabited, BEq

/-- A lock as the screens show it. -/
structure LockInfo where
  id : String
  level : Nat
  phase : LockPhase
  /-- The address to pay; empty until the lock has been looked for. -/
  address : String := ""
  /-- While the lock is looked for: how far the look has got, or what it waits for; empty when there is
  nothing to say yet. -/
  checkNote : String := ""
  /-- The coin's amount; 0 with no coin. -/
  amount : Int := 0
  /-- Blocks on the coin's payment, and how many it needs before it is moved out. -/
  confirmations : Nat := 0
  neededConfirmations : Nat := 6
  /-- Payments after the first, which this version does not spend. -/
  laterPayments : Nat := 0
  /-- The least the lock should be paid to be moved out at today's fees. -/
  minimumAmount : Int := 0
  /-- The transactions tried by a search, running or interrupted. -/
  tried : Nat := 0
  /-- A search was interrupted and can be taken up again. -/
  interrupted : Bool := false
  /-- How a search that ended without a spend ended. -/
  failure : Option String := none
  /-- The spend's identifier (display hex), once signed. -/
  spendTxid : String := ""
  /-- What the spend pays this wallet, once signed or while searched for. -/
  receives : Int := 0
  /-- The fee paid by the signed spend (sats); 0 before signed or when unknown. -/
  parentFee : Int := 0
  /-- The virtual size of the signed spend (vbytes); 0 before signed. -/
  parentVsize : Nat := 0
  /-- Effective fee rate of the signed spend (and any pending CPFP child) in thousandths of sat/vB. -/
  effectiveRateMilli : Nat := 0
  /-- The pending CPFP child transaction ID (display hex), if one has been broadcast. -/
  childTxid : Option String := none
  /-- What the wallet receives after the pending CPFP child fee, if one exists. -/
  childReceives : Option Int := none
  deriving Repr, Inhabited, BEq

/-- A level a lock can be made at, with what its search takes on this device. -/
structure LockLevel where
  bits : Nat
  /-- The tries a search takes on average, as a power of two times a hundred. -/
  logTries : Nat
  /-- Seconds a search takes on average at the rate measured here; none before it is measured. -/
  typicalSeconds : Option Nat := none
  deriving Repr, Inhabited, BEq

structure LocksOverview where
  /-- Whether the open wallet's network offers locks. -/
  available : Bool := false
  locks : List LockInfo := []
  levels : List LockLevel := []
  /-- The lock file could not be read. -/
  notice : Option String := none
  /-- Tries a second measured on this device; none before it is measured. -/
  rate : Option Nat := none
  deriving Repr, Inhabited, BEq

/-- The coins the wallet's locks hold. -/
def LocksOverview.locked (o : LocksOverview) : Int :=
  o.locks.foldl (fun sum l => if l.phase == .spent || l.phase == .spentElsewhere then sum else sum + l.amount) 0

/-- A lock's move out as reviewed: the whole coin to an address of this wallet, less a fee that cannot be
raised afterwards. -/
structure LockMove where
  id : String
  /-- The address of this wallet the coin moves to. -/
  destination : String
  amount : Int
  fee : Int
  receives : Int
  feeRateMilli : Nat
  level : Nat
  typicalSeconds : Option Nat := none
  /-- A search interrupted earlier is taken up again, with the fee chosen then. -/
  resumes : Bool := false
  deriving Repr, Inhabited, BEq

/-- A CPFP child transaction reviewed for a stuck signed lock spend: spends the lock spend's output
back to this wallet at a higher combined package fee rate, without ever re-signing the lock itself. -/
structure LockBump where
  id : String
  parentTxid : String
  parentVsize : Nat
  parentFee : Int
  childVsize : Nat
  childFee : Int
  packageFee : Int
  packageRateMilli : Nat
  destination : String
  receives : Int
  replacesChild : Bool := false
  deriving Repr, Inhabited, BEq

end WinnowApp
