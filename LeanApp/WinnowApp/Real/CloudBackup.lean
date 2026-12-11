import WinnowApp.Real.CloudAppState
import WinnowApp.Real.Shell
import LeanNative.Native.Client.CloudKit
import LeanNative.Native.Client.Keychain
import WinnowApp.Real.Base

/-! # Automatic iCloud backup (`CloudBackupController.swift`, `ICloudBackupStore.swift`, upstream d2ca878)

The controller owns the backup's preferences, preparation, retries, account binding and the
successful-save state; it holds no secret beyond the encrypted copy it is updating. The store (CloudKit's
private database, one `WalletBackup` record per device's backup) and the wrapping keys (a synchronizable
iCloud Keychain service, separate from the wallet's own device-only key) come in as interfaces: on the
phone the shell's `cloudkit.*` and `keychain.*` capabilities (`shellCloudStore`, `shellCloudKeys`), in
tests memory versions.

Files, in the network's directory (excluded from backup): `cloud-backup.json`, the encrypted copy being
kept current (`{"walletID","account"?,"backup":{…},"digest":base64,"pendingUpload"?}`, as Swift's
`JSONEncoder` wrote it, so an installed Swift build's file reads here), and
`cloud-backup-preferences.json`, the sorted ids of the wallets whose automatic backup was turned off.

Cancellation (`CancellationError`, `check(token)`): every operation remembers the controller's
generation when it starts, and `suspend` (a closed presentation, the background, a wallet switch) ends it;
an operation whose generation ended changes nothing and fails with `cancelledText`. -/

namespace WinnowApp.Real
open Winnow SwiftJSON Lean

/-- `ICloudBackupSummary`. `savedAt` is seconds since 2001 (Foundation's reference date). -/
structure CloudBackupSummary where
  id : String
  network : String
  savedAt : Float
  deriving Inhabited, Repr, BEq

/-- Typed failure of an iCloud backup store, key store, or controller operation. -/
inductive CloudError where
  | issue (kind : CloudIssue)
  | cancelled
  | failed (message : String)
  deriving BEq, Repr

def CloudError.description : CloudError → String
  | .issue i => i.message
  | .cancelled => "Cancelled."
  | .failed m => m

def CloudError.toIssue? : CloudError → Option CloudIssue
  | .issue i => some i
  | .cancelled => none
  | .failed _ => some .backupFailed

abbrev CloudM := ExceptT CloudError IO

def CloudM.io {α} (x : IO α) : CloudM α := ExceptT.mk do
  try return .ok (← x) catch e => return .error (.failed (toString e))

instance : MonadLift IO CloudM := ⟨CloudM.io⟩

def CloudM.liftWM {α} (x : WM α) : CloudM α := ExceptT.mk do
  match ← x.run with
  | .ok a => return .ok a
  | .error e => return .error (.failed e.text)

def CloudM.throwIssue {α} (i : CloudIssue) : CloudM α := throw (.issue i)

def CloudM.toIO {α} (x : CloudM α) : IO α := do
  match ← x.run with
  | .ok a => pure a
  | .error e => throw (IO.userError e.description)

def cloudStateLogRecordType : String := "WalletStateLogEntry"

/-- Summary metadata returned when listing `WalletStateLogEntry` records from CloudKit. -/
structure CloudStateLogSummary where
  recordName : String
  network : String
  walletID : String
  deviceID : String
  seq : UInt64
  prevHash : ByteArray
  entryHash : ByteArray
  savedAt : Float
  deriving Inhabited, BEq

/-- Append-only CloudKit record store for encrypted `WalletStateLogEntry` records. -/
structure CloudStateLogStore where
  account : CloudM String
  list : (network walletID : String) → CloudM (Array CloudStateLogSummary)
  append : Winnow.CloudStateLog.SealedLogEntry → (account : String) → CloudM Unit
  load : (recordName account : String) → CloudM Winnow.CloudStateLog.SealedLogEntry

/-- `ICloudBackupStoring`. -/
structure CloudBackupStore where
  account : CloudM String
  list : (network : String) → CloudM (Array CloudBackupSummary)
  save : CloudWalletBackup → (account : String) → CloudM Unit
  load : (id account : String) → CloudM CloudWalletBackup
  /-- Optional paired append-only state-log store (`WalletStateLogEntry` records) on the same iCloud backend. -/
  stateLog : Option CloudStateLogStore := none

/-- `ICloudBackupKeyStoring`: a random 256-bit wrapping key per backup id. -/
structure CloudBackupKeys where
  load : (id : String) → CloudM ByteArray
  create : (id : String) → CloudM ByteArray

/-- `Configuration`: the encrypted copy being kept current, and what was uploaded last. -/
structure CloudConfiguration where
  walletID : String
  account : Option String := none
  backup : CloudWalletBackup
  digest : ByteArray
  pendingUpload : Option Bool := none

namespace CloudConfiguration

def toJV (c : CloudConfiguration) : JV :=
  obj [("walletID", some (.str c.walletID)), ("account", c.account.map .str), ("backup", some c.backup.toJV),
       ("digest", some (ofData c.digest)), ("pendingUpload", c.pendingUpload.map .bool)]

def decode (data : ByteArray) : CloudM CloudConfiguration := do
  let some text := String.fromUTF8? data | CloudM.throwIssue .unreadableBackup
  let fields := decodeText text fun v => do
    let kvs ← asObject v
    return (← key kvs "walletID" asString, ← keyIfPresent kvs "account" asString, ← key kvs "backup" pure,
            ← key kvs "digest" asData, ← keyIfPresent kvs "pendingUpload" asBool)
  let (walletID, account, backupJV, digest, pendingUpload) ← match fields with
    | .ok f => pure f
    | .error _ => CloudM.throwIssue .unreadableBackup
  let backup ← CloudM.liftWM (CloudWalletBackup.decode (write backupJV).toUTF8)
  return { walletID, account, backup, digest, pendingUpload }

end CloudConfiguration

/-- `CloudBackupController`'s state (its stored properties). Times are seconds since 1970. -/
structure CloudControllerState where
  configuration : Option CloudConfiguration := none
  configurationPath : Option System.FilePath := none
  configuredWalletID : Option String := none
  preferencePath : Option System.FilePath := none
  disabledWallets : List String := []
  automaticEnabled : Bool := true
  retryAfter : Float := 0
  failureCount : Nat := 0
  /-- `task != nil`: a scheduled update is waiting or running. -/
  scheduled : Bool := false
  generation : Nat := 0
  busy : Bool := false
  issue : Option CloudIssue := none
  available : Array CloudBackupSummary := #[]

namespace CloudControllerState

def enabled (s : CloudControllerState) : Bool := s.configuration.isSome
def needsPreparation (s : CloudControllerState) : Bool := s.automaticEnabled && s.configuration.isNone

/-- `lastSaved`: the copy CloudKit last acknowledged (none while an upload is pending). -/
def lastSaved (s : CloudControllerState) : Option Float :=
  match s.configuration with
  | some c => if c.pendingUpload == some true then none else some c.backup.savedAt
  | none => none

def statusTitle (s : CloudControllerState) : String :=
  if s.issue == some .unavailableInBuild then "Not available"
  else if !s.automaticEnabled then "Off"
  else if s.issue.any (!·.isTransient) then "Not backed up"
  else if s.busy then "Backing up"
  else if s.issue == some .offline then
    if s.lastSaved.isSome then "Backed up" else "Waiting for connection"
  else if (s.configuration.bind (·.pendingUpload)) == some true then "Backing up"
  else if s.lastSaved.isNone then "Not backed up"
  else "Backed up"

end CloudControllerState

/-- `Date().timeIntervalSince1970`. -/
def unixNowFloat : IO Float := do
  let ns := (← Std.Time.Timestamp.now).toNanosecondsSinceUnixEpoch.val
  return Float.ofInt ns / 1e9

structure CloudBackupController where
  store : CloudBackupStore
  keys : CloudBackupKeys
  state : IO.Ref CloudControllerState
  /-- Called after every change the screens show (the controller is `@Observable`). -/
  observers : IO.Ref (Array (IO Unit))
  /-- How long a scheduled update waits first (5 s). -/
  scheduleDelayMs : Nat := 5_000
  now : IO Float := unixNowFloat

namespace CloudBackupController

def new (store : CloudBackupStore) (keys : CloudBackupKeys) (scheduleDelayMs : Nat := 5_000) : IO CloudBackupController := do
  return { store, keys, state := ← IO.mkRef {}, observers := ← IO.mkRef #[], scheduleDelayMs }

def get (c : CloudBackupController) : IO CloudControllerState := c.state.get

def changed (c : CloudBackupController) : IO Unit := do
  for o in ← c.observers.get do try o catch _ => pure ()

def modify (c : CloudBackupController) (f : CloudControllerState → CloudControllerState) : IO Unit := do
  c.state.modify f
  c.changed

def modifyGet {α} (c : CloudBackupController) (f : CloudControllerState → α × CloudControllerState) : IO α := do
  let a ← c.state.modifyGet f
  c.changed
  return a

/-- `suspend()`: the current operations' generation ends. -/
def suspend (c : CloudBackupController) : IO Unit :=
  c.modify fun s => { s with generation := s.generation + 1, scheduled := false, busy := false }

/-- `check(token)`. -/
def check (c : CloudBackupController) (token : Nat) : CloudM Unit := do
  if (← c.get).generation != token then throw .cancelled

/-- `persist(_:to:)`: only encrypted wallet material; the folder is excluded from backup. -/
def persist (saved : CloudConfiguration) (path : System.FilePath) : IO Unit :=
  Winnow.IO.writeAtomic path (write saved.toJV).toUTF8

/-- `configure(directory:walletID:)`: the network's directory and the open wallet; unchanged, nothing happens. -/
def configure (c : CloudBackupController) (directory : Option System.FilePath) (walletID : Option String) : IO Unit := do
  let path := directory.map (· / "cloud-backup.json")
  let s ← c.get
  if path == s.configurationPath && walletID == s.configuredWalletID then return
  c.suspend
  -- of the network, whichever of its wallets is open: "automatic backup off for this wallet" is kept by wallet
  -- id, and outlives the wallet's directory
  let preferencePath := directory.map fun d => System.FilePath.mk (networkDirOf d.toString) / "cloud-backup-preferences.json"
  let reset (s : CloudControllerState) : CloudControllerState :=
    { s with configurationPath := path, configuredWalletID := walletID, configuration := none, issue := none,
             failureCount := 0, retryAfter := 0, preferencePath, disabledWallets := [], automaticEnabled := true }
  c.modify reset
  let mut disabled : List String := []
  if let some p := preferencePath then
    if ← p.pathExists then
      let read : IO (List String) := do
        let some text := String.fromUTF8? (← IO.FS.readBinFile p) | throw (IO.userError "")
        match decodeText text (asArray asString) with
        | .ok ids => pure ids.toList
        | .error e => throw (IO.userError e)
      match ← read.toBaseIO with
      | .ok ids => disabled := ids
      | .error _ =>
        c.modify fun s => { s with automaticEnabled := false, issue := some .settingsUnreadable }
        return
  let automatic := !disabled.contains (walletID.getD "")
  c.modify fun s => { s with disabledWallets := disabled, automaticEnabled := automatic }
  let (true, some p, some w) := (automatic, path, walletID) | return
  if !(← p.pathExists) then return
  let loaded : CloudM CloudConfiguration := do
    let data ← IO.FS.readBinFile p
    unless data.size ≤ CloudWalletBackup.maximumBytes + 4096 do CloudM.throwIssue .unreadableBackup
    CloudConfiguration.decode data
  match ← loaded.run with
  | .ok saved => if saved.walletID == w then c.modify fun s => { s with configuration := some saved }
  | .error _ =>
    c.modify fun s => { s with issue := some .settingsUnreadable }

/-- `setAutomatic(_:)`: the preference for the configured wallet; turning it off keeps the iCloud copies. -/
def setAutomatic (c : CloudBackupController) (enabled : Bool) : CloudM Unit := do
  let s ← c.get
  let (some walletID, some prefs) := (s.configuredWalletID, s.preferencePath) | CloudM.throwIssue .settingsUnreadable
  let updated := if enabled then s.disabledWallets.erase walletID
    else if s.disabledWallets.contains walletID then s.disabledWallets else s.disabledWallets ++ [walletID]
  let sorted := (updated.toArray.qsort (· < ·)).toList
  Winnow.IO.writeAtomic prefs (write (.arr (sorted.toArray.map JV.str))).toUTF8
  c.modify fun s => { s with disabledWallets := updated, automaticEnabled := enabled }
  c.suspend
  c.modify fun s =>
    { s with retryAfter := 0, failureCount := 0, issue := none, configuration := if enabled then s.configuration else none }
  if !enabled then
    if let some p := s.configurationPath then
      if ← p.pathExists then IO.FS.removeFile p

def accountForPreparation (c : CloudBackupController) : CloudM String := c.store.account

def reportFailure (c : CloudBackupController) (e : CloudError) : IO Unit := do
  if let some i := e.toIssue? then
    c.modify fun s => { s with issue := some i }

/-- `prepare(contents:walletID:account:)`: a new backup id and wrapping key, the encrypted copy written
locally before any upload (so an outage does not silently turn backups off). -/
def prepare (c : CloudBackupController) (contents : CloudBackupContents) (walletID : String) (account : Option String := none) :
    CloudM Unit := do
  let s ← c.get
  if !s.automaticEnabled then return
  let some path := s.configurationPath | CloudM.throwIssue .settingsUnreadable
  if s.busy || s.configuredWalletID != some walletID then CloudM.throwIssue .backupFailed
  let id ← UUIDText.random
  let key ← c.keys.create id
  let backup ← CloudM.liftWM (CloudWalletBackup.create contents.bundle key contents.appState (some id) (stateLog := contents.stateLog))
  let saved : CloudConfiguration := { walletID, account, backup, digest := contents.digest, pendingUpload := some true }
  persist saved path
  c.modify fun s => { s with configuration := some saved, issue := none }

/-- `update(token:export:)`: when the contents changed (or the first upload is pending), re-seal the wallet
box under the copy's key and save it to the account the copy is bound to (the first available account is
pinned before the first upload). -/
def updateWith (c : CloudBackupController) (token : Nat) (export_ : CloudM CloudBackupContents) : CloudM Unit := do
  let s ← c.get
  let (true, some saved, some path) := (s.automaticEnabled, s.configuration, s.configurationPath) | return
  let contents ← export_
  c.check token
  let digest := contents.digest
  if digest == saved.digest && saved.pendingUpload != some true then
    c.modify fun s => { s with issue := none }
    return
  c.modify fun s => { s with busy := true }
  try
    let key ← c.keys.load saved.backup.id
    let backup ← CloudM.liftWM (saved.backup.updating contents.bundle key contents.appState (stateLog := contents.stateLog))
    let mut saved := saved
    if saved.account.isNone then
      saved := { saved with account := some (← c.store.account) }
      c.check token
      persist saved path
      let pinned := saved
      c.modify fun s => { s with configuration := some pinned }
    let some account := saved.account | CloudM.throwIssue .signedOut
    c.store.save backup account
    c.check token
    let done := { saved with backup, digest, pendingUpload := some false }
    persist done path
    c.modify fun s => { s with configuration := some done, failureCount := 0, retryAfter := 0, issue := none }
  finally
    c.modify fun s => if s.generation == token then { s with busy := false } else s

def update (c : CloudBackupController) (export_ : CloudM CloudBackupContents) : CloudM Unit := do
  c.updateWith (← c.get).generation export_

/-- `enable(bundle:appState:walletID:)`: the explicit retry in Settings → Backup. -/
def enable (c : CloudBackupController) (bundle : ImportBundle) (appState : Option ByteArray := none) (walletID : String) : CloudM Unit := do
  c.setAutomatic true
  let contents : CloudBackupContents := { bundle, appState }
  c.prepare contents walletID
  c.update (pure contents)

/-- `schedule(export:)`: unless turned off, after 5 s, one update; a failure backs off from 60 s up to five
minutes. No secret is read and no authentication asked: the first encrypted phrase is carried forward. -/
def schedule (c : CloudBackupController) (export_ : CloudM CloudBackupContents) : IO Unit := do
  let now ← c.now
  let claim ← c.modifyGet fun s =>
    if !s.automaticEnabled || s.configuration.isNone || s.scheduled || s.busy || now < s.retryAfter then (none, s)
    else (some s.generation, { s with scheduled := true })
  let some token := claim | return
  discard <| IO.asTask (prio := .dedicated) do
    let run : CloudM Unit := do
      -- `Task.sleep(for: .seconds(5))`, cancelled by a suspend
      let deadline := (← IO.monoMsNow) + c.scheduleDelayMs
      while (← IO.monoMsNow) < deadline do
        if (← c.get).generation != token then throw .cancelled
        IO.sleep 50
      c.updateWith token export_
    match ← run.run with
    | .ok () | .error .cancelled => pure ()
    | .error e =>
      if (← c.get).generation == token then
        let now ← c.now
        c.modify fun s =>
          let failures := s.failureCount + 1
          let delay := min 300 (30 * (2 : Float) ^ (min failures 4).toFloat)
          { s with issue := e.toIssue?, failureCount := failures, retryAfter := now + delay }
    c.modify fun s => if s.generation == token then { s with scheduled := false } else s

/-- `discover(network:)`: the saved backups for this network, newest first. -/
def discover (c : CloudBackupController) (network : String) : IO Unit := do
  let claim ← c.modifyGet fun s =>
    if s.busy then (none, s) else (some s.generation, { s with busy := true, issue := none, available := #[] })
  let some token := claim | return
  try
    let run : CloudM (Array CloudBackupSummary) := do
      let found ← c.store.list network
      c.check token
      return found
    match ← run.run with
    | .ok found => c.modify fun s => { s with available := found }
    | .error .cancelled => pure ()
    | .error e =>
      if (← c.get).generation == token then c.modify fun s => { s with issue := e.toIssue? }
  finally
    c.modify fun s => if s.generation == token then { s with busy := false } else s

/-- `Restoration`: what a backup restores, and the account it came from. -/
structure Restoration where
  contents : CloudBackupContents
  account : String

/-- `restoreContents(_:)` (the caller has authenticated): the backup downloaded and opened with its key. -/
def restoreContents (c : CloudBackupController) (id : String) : CloudM Restoration := do
  let token := (← c.get).generation
  let account ← c.store.account
  let backup ← c.store.load id account
  c.check token
  let key ← c.keys.load id
  let bundle ← CloudM.liftWM (backup.restoredBundle key)
  let appState ← CloudM.liftWM (backup.restoredAppState key)
  let stateLog ← CloudM.liftWM (backup.restoredStateLog key)
  return { contents := { bundle, appState, stateLog }, account }

def restore (c : CloudBackupController) (id : String) : CloudM ImportBundle := do
  return (← c.restoreContents id).contents.bundle

/-- `resume(contents:walletID:account:)`: a replacement device gets its own record, bound to the account
it restored from. -/
def resume (c : CloudBackupController) (contents : CloudBackupContents) (walletID account : String) : CloudM Unit :=
  c.prepare contents walletID (some account)

def stop (c : CloudBackupController) : CloudM Unit := c.setAutomatic false

end CloudBackupController

/-! ## Dates as the screens show them -/

/-- `Date.formatted()` in the phone's time zone (en_US: "10/27/2026, 7:28 PM"); UTC when the zone cannot
be read. `savedAt` is seconds since 2001. -/
def formatReferenceDate (savedAt : Float) : IO String := do
  let unix := (savedAt + 978_307_200).floor
  let ts := Std.Time.Timestamp.ofSecondsSinceUnixEpoch ⟨Int.ofNat unix.toUInt64.toNat⟩
  let rules ← try Std.Time.Database.defaultGetLocalZoneRules catch _ => pure (Std.Time.TimeZone.ZoneRules.ofTimeZone Std.Time.TimeZone.UTC)
  let dt := Std.Time.DateTime.ofTimestamp ts rules
  let hour := dt.hour.val.toNat
  let h12 := if hour % 12 == 0 then 12 else hour % 12
  let minute := dt.minute.val.toNat
  return s!"{dt.month.val}/{dt.day.val}/{dt.year}, {h12}:{if minute < 10 then "0" else ""}{minute} {if hour < 12 then "AM" else "PM"}"

/-! ## The shell's CloudKit and iCloud Keychain (`ICloudBackupStore`, `ICloudBackupKeys`) -/

def cloudContainer : String := "iCloud.com.btcswift.app"
def cloudBackupKeyService : String := "com.btcswift.app.cloud-backup-key.v1"
def cloudRecordType : String := "WalletBackup"

/-- The CloudKit errors that say only "not now": no route, the service or the zone busy, a rate limit, an
account that is briefly away. These alone are `CloudIssue.offline`, which the screens keep quiet about. -/
def cloudTransientErrors : List String :=
  ["networkUnavailable", "networkFailure", "serviceUnavailable", "requestRateLimited", "zoneBusy",
   "accountTemporarilyUnavailable"]

open LeanNative.Native in
/-- Classify a CloudKit shell error into a typed `CloudError` (never leaks raw CloudKit details to the UI).
Only the errors that waiting cures (`cloudTransientErrors`) are `offline`. Any other that has no case of its
own (a limit, a request the server refuses, a zone that is gone, one CloudKit does not name) is a failed
backup: said as "Not backed up" with its note, and never as waiting for a connection, which would go on for
as long as the error does with nothing shown. -/
def cloudClientError (e : Client.Error) : CloudError :=
  if e.kind == .cancelled then .cancelled
  else if e.kind == .unsupported || e.name == "missingEntitlement" || e.name == "badContainer" then
    .issue .unavailableInBuild
  else if e.kind == .denied || e.name == "notAuthenticated" || e.name == "permissionFailure" || e.name == "managedAccountRestricted" then
    .issue .signedOut
  else if e.name == "quotaExceeded" then .issue .storageFull
  else if e.kind == .malformed || e.name == "tooLarge" then .issue .unreadableBackup
  else if cloudTransientErrors.contains e.name then .issue .offline
  else .issue .backupFailed

open LeanNative.Native in
/-- Private-database CloudKit store for `WalletStateLogEntry` records over `Client.CloudKit`. -/
def shellCloudStateLogStore (ask : Ask) : CloudStateLogStore :=
  let container := some cloudContainer
  let call {α} (r : Client.Request α) : CloudM (Client.Result α) := CloudM.io (callAsk ask r)
  let account : CloudM String := do
    match ← call (Client.CloudKit.account container) with
    | .error e => throw (cloudClientError e)
    | .ok { status := .available, user := some user } => pure user
    | .ok { status := .noAccount, .. } | .ok { status := .restricted, .. } => CloudM.throwIssue .signedOut
    | .ok _ => CloudM.throwIssue .offline
  { account
    list := fun network walletID => do
      discard account
      let query : Client.CloudKit.Query :=
        { type := cloudStateLogRecordType
          equals := [("network", .str network), ("walletID", .str walletID)]
          sortBy := some "seq"
          ascending := true
          keys := some ["network", "walletID", "deviceID", "seq", "prevHash", "entryHash", "savedAt"]
          limit := some 500
          container := container }
      let q ← call (Client.CloudKit.query query)
      let records ← match q with
        | .ok r => pure r.records
        | .error e => throw (cloudClientError e)
      let found := records.filterMap fun record => do
        let net ← match record.field? "network" with | some (.str s) => some s | _ => none
        let wid ← match record.field? "walletID" with | some (.str s) => some s | _ => none
        guard (net == network && wid == walletID)
        let did ← match record.field? "deviceID" with | some (.str s) => some s | _ => none
        let seq ← match record.field? "seq" with
          | some (.num n) =>
            if n.exponent == 0 && n.mantissa ≥ 0 && n.mantissa.toNat < UInt64.size then
              some n.mantissa.toNat.toUInt64
            else none
          | some (.str s) => (s.toNat?.filter (· < UInt64.size)).map Nat.toUInt64
          | _ => none
        let prevHex ← match record.field? "prevHash" with | some (.str s) => some s | _ => none
        let entryHex ← match record.field? "entryHash" with | some (.str s) => some s | _ => none
        let prevHash ← (ofHex? prevHex).filter (·.size == 32)
        let entryHash ← (ofHex? entryHex).filter (·.size == 32)
        let savedAt := match record.field? "savedAt" with | some (.date d) => d - 978_307_200 | _ => 0
        return ({ recordName := record.name, network := net, walletID := wid, deviceID := did,
                  seq, prevHash, entryHash, savedAt } : CloudStateLogSummary)
      return found.qsort fun a b => if a.deviceID == b.deviceID then a.seq < b.seq else a.deviceID < b.deviceID
    append := fun entry expected => do
      unless (← account) == expected do CloudM.throwIssue .accountChanged
      let data ← match Winnow.CloudStateLog.encodeSealedEntry entry with
        | .ok b => pure b
        | .error e => throw (.failed e.describe)
      let savedDate : Float := entry.timestampMs.toNat.toFloat / 1000.0
      let record : Client.CloudKit.Save :=
        { type := cloudStateLogRecordType
          name := entry.recordName
          fields := [
            ("network", .str entry.network),
            ("walletID", .str entry.walletID),
            ("deviceID", .str entry.deviceID),
            ("seq", .num (Lean.JsonNumber.fromInt (Int.ofNat entry.seq.toNat))),
            ("prevHash", .str (hex entry.prevHash)),
            ("entryHash", .str (hex entry.entryHash)),
            ("savedAt", .date savedDate)
          ]
          asset := some data
          assetField := some "payload"
          container := container }
      match ← call (Client.CloudKit.save record) with
      | .ok _ => pure ()
      | .error e => throw (cloudClientError e)
      unless (← account) == expected do CloudM.throwIssue .accountChanged
    load := fun recordName expected => do
      unless (← account) == expected do CloudM.throwIssue .accountChanged
      let loaded ← call (Client.CloudKit.load recordName (maxBytes := some Winnow.CloudStateLog.maximumEntryBytes)
        (assetField := some "payload") (container := container))
      let data ← match loaded with
        | .ok (_, some data) => pure data
        | .ok (_, none) => CloudM.throwIssue .unreadableBackup
        | .error e => throw (cloudClientError e)
      let entry ← match Winnow.CloudStateLog.decodeSealedEntry data with
        | .ok e => pure e
        | .error _ => CloudM.throwIssue .unreadableBackup
      unless entry.recordName == recordName && (← account) == expected do CloudM.throwIssue .accountChanged
      return entry }

open LeanNative.Native in
/-- One record per device's backup, in the private database; never the public one. Through
`Client.CloudKit`, with this app's container, record type and fields. -/
def shellCloudStore (ask : Ask) : CloudBackupStore :=
  let container := some cloudContainer
  let call {α} (r : Client.Request α) : CloudM (Client.Result α) := CloudM.io (callAsk ask r)
  let account : CloudM String := do
    match ← call (Client.CloudKit.account container) with
    -- a build without the entitlement answers an error, not a status: say which
    | .error e => throw (cloudClientError e)
    | .ok { status := .available, user := some user } => pure user
    | .ok { status := .noAccount, .. } | .ok { status := .restricted, .. } => CloudM.throwIssue .signedOut
    | .ok _ => CloudM.throwIssue .offline
  { account
    list := fun network => do
      discard account
      let query : Client.CloudKit.Query :=
        { type := cloudRecordType
          equals := [("network", Client.CloudKit.Field.str network)]
          sortBy := some "savedAt"
          ascending := false
          keys := some ["network", "savedAt"]
          limit := some 500
          container := container }
      let q ← call (Client.CloudKit.query query)
      let records ← match q with
        | .ok r => pure r.records
        | .error e => throw (cloudClientError e)
      let found := records.filterMap fun record => do
        let sameNetwork : Bool := match record.field? "network" with | some (.str n) => n == network | _ => false
        guard sameNetwork
        let id ← UUIDText.canonical? record.name
        let date ← match record.field? "savedAt" with | some (.date d) => some d | _ => none
        return ({ id, network, savedAt := date - 978_307_200 } : CloudBackupSummary)
      return found.qsort (·.savedAt > ·.savedAt)
    save := fun backup expected => do
      unless (← account) == expected do CloudM.throwIssue .accountChanged
      let data ← CloudM.liftWM backup.encoded
      let record : Client.CloudKit.Save :=
        { type := cloudRecordType
          name := backup.id
          fields := [("network", .str backup.network), ("savedAt", .date (backup.savedAt + 978_307_200))]
          asset := some data
          assetField := some "payload"
          container := container }
      match ← call (Client.CloudKit.save record) with
      | .ok _ => pure ()
      | .error e => throw (cloudClientError e)
      unless (← account) == expected do CloudM.throwIssue .accountChanged
    load := fun id expected => do
      unless (← account) == expected do CloudM.throwIssue .accountChanged
      let loaded ← call (Client.CloudKit.load id (maxBytes := some CloudWalletBackup.maximumBytes)
        (assetField := some "payload") (container := container))
      let data ← match loaded with
        | .ok (_, some data) => pure data
        | .ok (_, none) => CloudM.throwIssue .unreadableBackup
        | .error e => throw (cloudClientError e)
      unless data.size ≤ CloudWalletBackup.maximumBytes do CloudM.throwIssue .unreadableBackup
      -- a record that does not decode is said as its other unreadable shapes are, so a caller can tell a
      -- backup that will never read from one iCloud did not hand over
      let backup ← match ← (CloudWalletBackup.decode data).run with
        | .ok b => pure b
        | .error _ => CloudM.throwIssue .unreadableBackup
      unless backup.id == id && (← account) == expected do CloudM.throwIssue .accountChanged
      return backup
    stateLog := some (shellCloudStateLogStore ask) }

open LeanNative.Native in
/-- The wrapping keys: a synchronizable iCloud Keychain item per backup id (raw 32 bytes), kept apart from
the wallet's device-only key so automatic recovery never changes its protection. -/
def shellCloudKeys (ask : Ask) : CloudBackupKeys :=
  let item (id : String) : Client.Keychain.Item := { key := id, service := some cloudBackupKeyService, synchronizable := true }
  { load := fun id => do
      match ← CloudM.io (callAsk ask (Client.Keychain.get (item id))) with
      | .ok (some k) => if k.size == 32 then pure k else CloudM.throwIssue .unreadableBackup
      | .ok none => CloudM.throwIssue .keychainUnavailable
      | .error e => if e.kind == .malformed then CloudM.throwIssue .unreadableBackup else CloudM.throwIssue .keychainUnavailable
    create := fun id => do
      let key ← IO.getRandomBytes 32
      match ← CloudM.io (callAsk ask (Client.Keychain.set (item id) key)) with
      | .ok () => return key
      | .error _ => CloudM.throwIssue .keychainUnavailable }

/-! ## Test mode's iCloud: a directory (`WINNOW_E2E_CLOUD`)

Two launches of the app in test mode, with different storage and different seeds, are two devices; a directory
both are given is the iCloud they share: each backup a file, and beside it the wrapping key iCloud Keychain
would carry. Only test mode builds these (a Debug build launched for a test), and only a UI journey uses them:
a key beside its ciphertext protects nothing. -/

def directoryCloudAccount : String := "test-mode-account"

def directoryCloudStateLogStore (dir : System.FilePath) : CloudStateLogStore :=
  let logDir := dir / "statelog"
  let path (recordName : String) : System.FilePath := logDir / s!"{recordName}.logentry"
  let read (file : System.FilePath) : IO (Option Winnow.CloudStateLog.SealedLogEntry) := do
    try
      let data ← IO.FS.readBinFile file
      return (Winnow.CloudStateLog.decodeSealedEntry data).toOption
    catch _ => return none
  { account := pure directoryCloudAccount
    list := fun network walletID => do
      let mut found : Array CloudStateLogSummary := #[]
      for entry in ← (try logDir.readDir catch _ => pure #[]) do
        unless entry.fileName.endsWith ".logentry" do continue
        let some e ← read entry.path | continue
        if e.network == network && e.walletID == walletID then
          found := found.push {
            recordName := e.recordName
            network := e.network
            walletID := e.walletID
            deviceID := e.deviceID
            seq := e.seq
            prevHash := e.prevHash
            entryHash := e.entryHash
            savedAt := e.timestampMs.toNat.toFloat / 1000.0 - 978_307_200.0
          }
      return found.qsort fun a b => if a.deviceID == b.deviceID then a.seq < b.seq else a.deviceID < b.deviceID
    append := fun entry _ => do
      IO.FS.createDirAll logDir
      let dst := path entry.recordName
      if ← dst.pathExists then
        match ← read dst with
        | some existing =>
          if existing == entry then return
          else CloudM.throwIssue .backupFailed
        | none => CloudM.throwIssue .backupFailed
      let bytes ← match Winnow.CloudStateLog.encodeSealedEntry entry with
        | .ok b => pure b
        | .error e => throw (.failed e.describe)
      Winnow.IO.writeAtomic dst bytes
    load := fun recordName _ => do
      match ← read (path recordName) with
      | some e => pure e
      | none => CloudM.throwIssue .unreadableBackup }

def directoryCloudStore (dir : System.FilePath) : CloudBackupStore :=
  let path (id : String) : System.FilePath := dir / s!"{id}.backup"
  let read (file : System.FilePath) : IO (Option CloudWalletBackup) := do
    try
      let data ← IO.FS.readBinFile file
      return (← (CloudWalletBackup.decode data).run).toOption
    catch _ => return none
  { account := pure directoryCloudAccount
    list := fun network => do
      let mut found : Array CloudBackupSummary := #[]
      for entry in ← (try dir.readDir catch _ => pure #[]) do
        unless entry.fileName.endsWith ".backup" do continue
        let some b ← read entry.path | continue
        if b.network == network then found := found.push { id := b.id, network, savedAt := b.savedAt }
      return found.qsort (·.savedAt > ·.savedAt)
    save := fun backup _ => do
      IO.FS.createDirAll dir
      Winnow.IO.writeAtomic (path backup.id) (← CloudM.liftWM backup.encoded)
    load := fun id _ => do
      match ← read (path id) with
      | some b => pure b
      | none => CloudM.throwIssue .unreadableBackup
    stateLog := some (directoryCloudStateLogStore dir) }

def directoryCloudKeys (dir : System.FilePath) : CloudBackupKeys :=
  let path (id : String) : System.FilePath := dir / s!"{id}.key"
  { load := fun id => do
      let key ← match ← (IO.FS.readBinFile (path id)).toBaseIO with
        | .ok k => pure k
        | .error _ => CloudM.throwIssue .keychainUnavailable
      if key.size == 32 then pure key else CloudM.throwIssue .unreadableBackup
    create := fun id => do
      let key ← IO.getRandomBytes 32
      IO.FS.createDirAll dir
      Winnow.IO.writeAtomic (path id) key
      return key }

/-- In-memory append-only state-log store with adversarial fault-injection hooks for tests. -/
structure MemoryStateLogStore where
  records : IO.Ref (Array Winnow.CloudStateLog.SealedLogEntry)
  failingAppend : IO.Ref Bool
  failingLoad : IO.Ref Bool
  accountName : IO.Ref String
  accountUnavailable : IO.Ref Bool
  appendAttempts : IO.Ref Nat
  appends : IO.Ref Nat

namespace MemoryStateLogStore

def new (account : String := "first-account") : IO MemoryStateLogStore := do
  return {
    records := ← IO.mkRef #[]
    failingAppend := ← IO.mkRef false
    failingLoad := ← IO.mkRef false
    accountName := ← IO.mkRef account
    accountUnavailable := ← IO.mkRef false
    appendAttempts := ← IO.mkRef 0
    appends := ← IO.mkRef 0
  }

def store (m : MemoryStateLogStore) : CloudStateLogStore where
  account := do
    if ← m.accountUnavailable.get then CloudM.throwIssue .signedOut
    m.accountName.get
  list := fun network walletID => do
    if ← m.accountUnavailable.get then CloudM.throwIssue .signedOut
    let rs := (← m.records.get).filter fun e => e.network == network && e.walletID == walletID
    let summaries := rs.map fun e =>
      ({ recordName := e.recordName
         network := e.network
         walletID := e.walletID
         deviceID := e.deviceID
         seq := e.seq
         prevHash := e.prevHash
         entryHash := e.entryHash
         savedAt := Float.ofNat e.timestampMs.toNat / 1000.0 - 978_307_200.0 } : CloudStateLogSummary)
    return summaries.qsort fun a b => if a.deviceID == b.deviceID then a.seq < b.seq else a.deviceID < b.deviceID
  append := fun entry expected => do
    m.appendAttempts.modify (· + 1)
    if ← m.accountUnavailable.get then CloudM.throwIssue .signedOut
    unless expected == (← m.accountName.get) do CloudM.throwIssue .accountChanged
    if ← m.failingAppend.get then CloudM.throwIssue .offline
    let existing ← m.records.get
    match existing.find? (·.recordName == entry.recordName) with
    | some prev =>
      if prev == entry then return
      else CloudM.throwIssue .backupFailed
    | none =>
      m.records.modify (·.push entry)
      m.appends.modify (· + 1)
  load := fun recordName expected => do
    if ← m.accountUnavailable.get then CloudM.throwIssue .signedOut
    unless expected == (← m.accountName.get) do CloudM.throwIssue .accountChanged
    if ← m.failingLoad.get then CloudM.throwIssue .offline
    match (← m.records.get).find? (·.recordName == recordName) with
    | some e => pure e
    | none => CloudM.throwIssue .unreadableBackup

def count (m : MemoryStateLogStore) : IO Nat := do return (← m.records.get).size

def entriesForDevice (m : MemoryStateLogStore) (deviceID : String) :
    IO (Array Winnow.CloudStateLog.SealedLogEntry) := do
  return ((← m.records.get).filter (·.deviceID == deviceID)).qsort (·.seq < ·.seq)

/-- Adversarial hook: mutate a stored CloudKit record in place. -/
def tamperRecord (m : MemoryStateLogStore) (recordName : String)
    (f : Winnow.CloudStateLog.SealedLogEntry → Winnow.CloudStateLog.SealedLogEntry) : IO Unit :=
  m.records.modify fun rs => rs.map fun r => if r.recordName == recordName then f r else r

/-- Adversarial hook: silently roll back (truncate) a device's stream to entries with `seq ≤ maxSeq`. -/
def rollbackDevice (m : MemoryStateLogStore) (deviceID : String) (maxSeq : UInt64) : IO Unit :=
  m.records.modify fun rs => rs.filter fun r => r.deviceID != deviceID || r.seq ≤ maxSeq

/-- Adversarial hook: delete all CloudKit records belonging to `deviceID`. -/
def dropDevice (m : MemoryStateLogStore) (deviceID : String) : IO Unit :=
  m.records.modify fun rs => rs.filter (·.deviceID != deviceID)

/-- Adversarial hook: replace a record at `(entry.deviceID, entry.seq)` with an equivocating entry. -/
def injectEquivocation (m : MemoryStateLogStore) (entry : Winnow.CloudStateLog.SealedLogEntry) : IO Unit :=
  m.records.modify fun rs =>
    (rs.filter fun r => !(r.deviceID == entry.deviceID && r.seq == entry.seq)).push entry

/-- Compaction pruning hook: delete entries strictly below `minSeq` for `deviceID`. -/
def pruneBefore (m : MemoryStateLogStore) (deviceID : String) (minSeq : UInt64) : IO Unit :=
  m.records.modify fun rs => rs.filter fun r => r.deviceID != deviceID || r.seq ≥ minSeq

end MemoryStateLogStore

/-- Memory versions for tests (`MemoryCloudBackups`, `MemoryCloudKeys`). -/
structure MemoryCloud where
  records : IO.Ref (Array CloudWalletBackup)
  failing : IO.Ref Bool
  accountName : IO.Ref String
  accountUnavailable : IO.Ref Bool
  saveAttempts : IO.Ref Nat
  saves : IO.Ref Nat
  /-- `holdNextSave`: the next save waits for this promise after it stored the record. -/
  hold : IO.Ref (Option (IO.Promise Unit))
  holding : IO.Ref Bool
  /-- Paired in-memory state-log store sharing the same simulated CloudKit account state. -/
  stateLog : MemoryStateLogStore

namespace MemoryCloud

def new : IO MemoryCloud := do
  let accountName ← IO.mkRef "first-account"
  let accountUnavailable ← IO.mkRef false
  let stateLog : MemoryStateLogStore := {
    records := ← IO.mkRef #[]
    failingAppend := ← IO.mkRef false
    failingLoad := ← IO.mkRef false
    accountName
    accountUnavailable
    appendAttempts := ← IO.mkRef 0
    appends := ← IO.mkRef 0
  }
  return { records := ← IO.mkRef #[], failing := ← IO.mkRef false, accountName,
           accountUnavailable, saveAttempts := ← IO.mkRef 0, saves := ← IO.mkRef 0,
           hold := ← IO.mkRef none, holding := ← IO.mkRef false, stateLog }

def store (m : MemoryCloud) : CloudBackupStore where
  account := do
    if ← m.accountUnavailable.get then CloudM.throwIssue .signedOut
    m.accountName.get
  list := fun network => do
    return (← m.records.get).filter (·.network == network) |>.map fun b => { id := b.id, network := b.network, savedAt := b.savedAt }
  save := fun backup account => do
    m.saveAttempts.modify (· + 1)
    unless account == (← m.accountName.get) do CloudM.throwIssue .accountChanged
    if ← m.failing.get then CloudM.throwIssue .offline
    m.records.modify fun rs => (rs.filter (·.id != backup.id)).push backup
    m.saves.modify (· + 1)
    if let some gate ← m.hold.get then
      m.hold.set none
      m.holding.set true
      discard <| IO.wait gate.result?
  load := fun id _ => do
    match (← m.records.get).find? (·.id == id) with
    | some b => pure b
    | none => CloudM.throwIssue .unreadableBackup
  stateLog := some m.stateLog.store

def count (m : MemoryCloud) : IO Nat := return (← m.records.get).size

end MemoryCloud

def memoryCloudKeys : IO CloudBackupKeys := do
  let keys ← IO.mkRef (#[] : Array (String × ByteArray))
  return {
    create := fun id => do
      let k ← IO.getRandomBytes 32
      keys.modify (·.push (id, k))
      return k
    load := fun id => do
      match (← keys.get).find? (·.1 == id) with
      | some (_, k) => pure k
      | none => CloudM.throwIssue .keychainUnavailable }

end WinnowApp.Real
