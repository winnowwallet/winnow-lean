import Winnow.Wallet.CloudStateLog
import Winnow.Wallet.DeviceSync
import Winnow.Shrincs
import WinnowApp.Real.CloudBackup

/-! # iCloud full stateful log controller and store-then-sign commit gate (`WinnowApp.Real.CloudStateLog`)

Runtime layer around `Winnow.CloudStateLog` and `CloudStateLogStore` (defined in `Real/CloudBackup.lean`):
* `LocalStateLogFile`: per-wallet atomic local durable state (`cloud-state-log.json`) holding this
  device's persistent `deviceID`, local log tail, `ownHead`, `uploadedSeq`, and materialized
  `StateLogProjection` (including all SHRINCS counter/exhaustion/compromise floors and observed peer
  high-water marks).
* `CloudStateLogController`:
  - Serializes state-log appends and SHRINCS reservations under a mutex.
  - Enforces **store-then-sign**: `reserveShrincsCounter` durably commits `shrincsReserveCounter`
    locally (atomic disk write) AND to iCloud (when enabled) *before* returning the reserved counter
    to signing code. Any durable commit failure refuses stateful signing; any rollback or
    equivocation/fork alert forces the stateless SLH-DSA fallback.
  - Multi-device `pollRemote`: fetches remote `WalletStateLogEntry` records, checks own and peer
    streams for rollback/truncation/equivocation/tampering, decrypts and verifies hash chains,
    reconciles via `DeviceSync.reconcileWithStateLog`, and persists merged floors atomically.
  - `createCheckpoint`: appends a compacted `StateLogCheckpoint` entry preserving `(seq, entryHash)`
    and all SHRINCS counter/exhaustion/compromise floors so local history can be pruned safely. -/

namespace WinnowApp.Real
open Winnow Winnow.CloudStateLog SwiftJSON

/-! ## Local durable state-log file (`cloud-state-log.json`) -/

/-- Per-wallet durable local log state, persisted atomically before signing or returning. -/
structure LocalStateLogFile where
  version : UInt32 := CloudStateLog.currentVersion
  network : String
  walletID : String
  deviceID : String
  ownHead : Option LogHead := none
  uploadedSeq : Option UInt64 := none
  entries : Array StateLogEntry := #[]
  projection : StateLogProjection := {}
  deriving Inhabited

namespace LocalStateLogFile

def fileName : String := "cloud-state-log.json"
def maximumBytes : Nat := 16 * 1024 * 1024

def toJV (f : LocalStateLogFile) : JV :=
  obj [
    ("version", some (ofInt f.version.toNat)),
    ("network", some (.str f.network)),
    ("walletID", some (.str f.walletID)),
    ("deviceID", some (.str f.deviceID)),
    ("ownHead", f.ownHead.map LogHead.toJV),
    ("uploadedSeq", f.uploadedSeq.map ofUInt64),
    ("entries", some (.arr (f.entries.map StateLogEntry.toJV))),
    ("projection", some f.projection.toJV)
  ]

def ofJV (v : JV) : D LocalStateLogFile := do
  let kvs ← asObject v
  let version ← key kvs "version" asUInt32
  unless version == CloudStateLog.currentVersion do dataCorrupted
  let network ← key kvs "network" asString
  let walletID ← key kvs "walletID" asString
  let deviceID ← key kvs "deviceID" asString
  unless !walletID.isEmpty && !deviceID.isEmpty do dataCorrupted
  let ownHead ← keyIfPresent kvs "ownHead" LogHead.ofJV
  let uploadedSeq ← keyIfPresent kvs "uploadedSeq" asUInt64
  let entries ← key kvs "entries" (asArray StateLogEntry.ofJV)
  unless entries.size ≤ CloudStateLog.maximumBatchEntries do dataCorrupted
  let projection ← key kvs "projection" StateLogProjection.ofJV
  return { version, network, walletID, deviceID, ownHead, uploadedSeq, entries, projection }

def save (dir : System.FilePath) (f : LocalStateLogFile) : IO Unit := do
  IO.FS.createDirAll dir
  Winnow.IO.writeAtomic (dir / fileName) (SwiftJSON.write f.toJV).toUTF8

/-- Load an existing `LocalStateLogFile` for `(network, walletID)`, or initialize a fresh one ONLY
    when no file exists yet. If an existing file is unreadable, oversized, corrupted, or belongs to a
    different wallet/network, fail safe with `.settingsUnreadable` rather than silently wiping state. -/
def loadOrCreate (dir : System.FilePath) (network walletID : String) :
    CloudM (LocalStateLogFile × Bool) := do
  let path := dir / fileName
  if ← CloudM.io path.pathExists then
    let data ← CloudM.io (IO.FS.readBinFile path)
    unless data.size ≤ maximumBytes do CloudM.throwIssue .settingsUnreadable
    let some text := String.fromUTF8? data | CloudM.throwIssue .settingsUnreadable
    let loaded ← match decodeText text ofJV with
      | .ok f => pure f
      | .error _ => CloudM.throwIssue .settingsUnreadable
    unless loaded.network == network && loaded.walletID == walletID do
      CloudM.throwIssue .settingsUnreadable
    return (loaded, false)
  let deviceID ← CloudM.io UUIDText.random
  let fresh : LocalStateLogFile := { network, walletID, deviceID }
  CloudM.io (save dir fresh)
  return (fresh, true)

end LocalStateLogFile

/-! ## Store-then-sign and multi-device polling outcomes -/

/-- Result of the store-then-sign commit gate (`CloudStateLogController.reserveShrincsCounter`). -/
inductive ReserveOutcome where
  /-- `counter` was durably committed locally AND (when iCloud sync is enabled) to iCloud.
      Caller may now invoke `Winnow.Shrincs.sign` with `some counter`. -/
  | reserved (counter : UInt64) (entry : StateLogEntry) (exhaustedAfter : Bool)
  /-- Key is exhausted, compromised (rollback/fork alert), or out of stateful FXMSS leaves.
      Caller MUST sign on the stateless SLH-DSA path (`stateCtr := none`). -/
  | useStateless (reason : String)
  deriving BEq

/-- Outcome of one remote state-log poll pass. -/
structure StateLogPollReport where
  devicesChecked : Nat := 0
  entriesReplayed : Nat := 0
  unreadKeysMissing : Nat := 0
  unreadFailed : Nat := 0
  alerts : List IntegrityAlert := []
  projection : StateLogProjection := {}
  replicas : Array DeviceSync.Replica := #[]
  deriving Inhabited

/-- Active binding of a `CloudStateLogController` to an open wallet directory. -/
structure StateLogBinding where
  network : String
  walletID : String
  dir : System.FilePath
  cloudEnabled : Bool := true
  pinnedAccount : Option String := none

/-! ## `CloudStateLogController` -/

def unixMsU64 : IO UInt64 := do
  return ((← Std.Time.Timestamp.now).toNanosecondsSinceUnixEpoch.val / 1_000_000).toNat.toUInt64

structure CloudStateLogController where
  logStore : CloudStateLogStore
  keys : CloudBackupKeys
  lock : Std.Mutex Unit
  binding : IO.Ref (Option StateLogBinding)
  nowMs : IO UInt64 := unixMsU64

namespace CloudStateLogController

def new (logStore : CloudStateLogStore) (keys : CloudBackupKeys) (nowMs : IO UInt64 := unixMsU64) :
    IO CloudStateLogController := do
  return { logStore, keys, lock := ← Std.Mutex.new (), binding := ← IO.mkRef none, nowMs }

private def locked {α} (c : CloudStateLogController) (body : IO α) : IO α :=
  c.lock.atomically (m := IO) (liftM body : Std.AtomicT Unit IO α)

private def lockedCloud {α} (c : CloudStateLogController) (body : CloudM α) : CloudM α :=
  ExceptT.mk (c.locked body.run)

/-- Bind the controller to an open wallet directory, network, and automatic-iCloud flag. -/
def configure (c : CloudStateLogController) (network walletID : Option String)
    (dir : Option System.FilePath) (cloudEnabled : Bool := true)
    (pinnedAccount : Option String := none) : IO Unit := c.locked do
  match network, walletID, dir with
  | some n, some w, some d =>
    let prev ← c.binding.get
    let account := pinnedAccount <|> (prev.bind fun b => if b.walletID == w && b.network == n then b.pinnedAccount else none)
    c.binding.set (some { network := n, walletID := w, dir := d, cloudEnabled, pinnedAccount := account })
  | _, _, _ => c.binding.set none

def setCloudEnabled (c : CloudStateLogController) (enabled : Bool) : IO Unit := c.locked do
  c.binding.modify (·.map fun b => { b with cloudEnabled := enabled })

def setPinnedAccount (c : CloudStateLogController) (account : Option String) : IO Unit := c.locked do
  c.binding.modify (·.map fun b => { b with pinnedAccount := account })

private def requireBinding (c : CloudStateLogController) : CloudM StateLogBinding := do
  match ← c.binding.get with
  | some b => return b
  | none => CloudM.throwIssue .settingsUnreadable

/-- Load or create the 32-byte iCloud Keychain wrapping key for `deviceID`. -/
private def ensureWrappingKey (c : CloudStateLogController) (deviceID : String) : CloudM ByteArray := do
  match ← CloudM.io (c.keys.load deviceID).run with
  | .ok k => return k
  | .error (.issue .keychainUnavailable) => c.keys.create deviceID
  | .error e => throw e

/-- Resolve and pin the CloudKit account identifier. -/
private def resolveAccount (c : CloudStateLogController) (b : StateLogBinding) : CloudM String := do
  let current ← c.logStore.account
  match b.pinnedAccount with
  | some pinned =>
    unless pinned == current do CloudM.throwIssue .accountChanged
    return pinned
  | none =>
    c.binding.set (some { b with pinnedAccount := some current })
    return current

/-- Upload any local entries strictly after `local.uploadedSeq` in strict ascending `seq` order. -/
private def flushLocalLocked (c : CloudStateLogController) (b : StateLogBinding)
    (file : LocalStateLogFile) : CloudM (LocalStateLogFile × Nat) := do
  if !b.cloudEnabled then return (file, 0)
  let pending := file.entries.filter fun e =>
    match file.uploadedSeq with
    | none => true
    | some u => e.seq > u
  if pending.isEmpty then return (file, 0)
  let account ← c.resolveAccount b
  let key ← c.ensureWrappingKey file.deviceID
  let ordered := pending.qsort (·.seq < ·.seq)
  let mut cur := file
  let mut uploaded : Nat := 0
  for entry in ordered do
    let sealed ← match ← CloudM.io (CloudStateLog.sealEntry key entry) with
      | .ok s => pure s
      | .error e => throw (.failed e.describe)
    c.logStore.append sealed account
    cur := { cur with uploadedSeq := some entry.seq }
    CloudM.io (LocalStateLogFile.save b.dir cur)
    uploaded := uploaded + 1
  return (cur, uploaded)

/-- Append a single event to this device's durable local log, and (when iCloud is enabled) push to CloudKit.
    When `requireCloud` is true and `cloudEnabled` is true, any CloudKit upload error fails the call
    (preserving the local durable advance so counters can never be reused on retry). -/
private def appendEventLocked (c : CloudStateLogController) (b : StateLogBinding)
    (file : LocalStateLogFile) (ev : StateLogEvent) (requireCloud : Bool) :
    CloudM (LocalStateLogFile × StateLogEntry) := do
  let ts ← CloudM.io c.nowMs
  let entry ← match file.ownHead with
    | none => pure (mkGenesisEntry b.network b.walletID file.deviceID ts ev)
    | some h =>
      match mkNextFromHead b.network b.walletID h ts ev with
      | some e => pure e
      | none => throw (.failed LogError.seqOverflow.describe)
  let nextProj := file.projection.applyEvent ev
  let nextHeads := (nextProj.knownHeads.filter (·.deviceID != entry.deviceID)) ++ [entry.head]
  let nextFile : LocalStateLogFile := {
    file with
    ownHead := some entry.head
    entries := file.entries.push entry
    projection := { nextProj with knownHeads := nextHeads }
  }
  -- Step 1: local atomic commit BEFORE any remote upload or signing return
  CloudM.io (LocalStateLogFile.save b.dir nextFile)
  -- Step 2: remote CloudKit durable commit (strict when `requireCloud`, best-effort otherwise)
  if b.cloudEnabled then
    match ← CloudM.io (c.flushLocalLocked b nextFile).run with
    | .ok (flushed, _) => return (flushed, entry)
    | .error e =>
      if requireCloud then throw e
      else return (nextFile, entry)
  else
    return (nextFile, entry)

/-- Read the current materialized `StateLogProjection` for the bound wallet. -/
def currentProjection (c : CloudStateLogController) : IO StateLogProjection := c.locked do
  let some b ← c.binding.get | return {}
  match ← (LocalStateLogFile.loadOrCreate b.dir b.network b.walletID).run with
  | .ok (file, _) => return file.projection
  | .error _ => return {}

/-- Read this device's highest committed `LogHead`, if any entry has been appended. -/
def currentHead (c : CloudStateLogController) : IO (Option LogHead) := c.locked do
  let some b ← c.binding.get | return none
  match ← (LocalStateLogFile.loadOrCreate b.dir b.network b.walletID).run with
  | .ok (file, _) => return file.ownHead
  | .error _ => return none

/-- Read this device's persistent state-log `deviceID` for the bound wallet. -/
def currentDeviceID (c : CloudStateLogController) : IO (Option String) := c.locked do
  let some b ← c.binding.get | return none
  match ← (LocalStateLogFile.loadOrCreate b.dir b.network b.walletID).run with
  | .ok (file, _) => return some file.deviceID
  | .error _ => return none

/-- Build authenticated `BackupLogMeta` (current head + compacted checkpoint) to embed inside
    a v2 `CloudWalletBackup` wallet box. Returns `none` if no state-log entries exist yet. -/
def backupLogMeta (c : CloudStateLogController) : IO (Option BackupLogMeta) := c.locked do
  let some b ← c.binding.get | return none
  match ← (LocalStateLogFile.loadOrCreate b.dir b.network b.walletID).run with
  | .error _ => return none
  | .ok (file, _) =>
    let some head := file.ownHead | return none
    let cp := file.projection.makeCheckpoint head.seq head.entryHash
    return some {
      version := CloudStateLog.currentVersion
      deviceID := file.deviceID
      headSeq := head.seq
      headHash := head.entryHash
      checkpoint := some cp
    }

/-- Append a wallet/device-sync event locally and upload to CloudKit when enabled. -/
def appendEvent (c : CloudStateLogController) (ev : StateLogEvent) (requireCloud : Bool := false) :
    CloudM StateLogEntry := c.lockedCloud do
  let b ← c.requireBinding
  let (file, _) ← LocalStateLogFile.loadOrCreate b.dir b.network b.walletID
  let (_, entry) ← c.appendEventLocked b file ev requireCloud
  return entry

/-- Upload any locally committed but not yet acknowledged entries to CloudKit. -/
def flushPending (c : CloudStateLogController) : CloudM Nat := c.lockedCloud do
  let b ← c.requireBinding
  let (file, _) ← LocalStateLogFile.loadOrCreate b.dir b.network b.walletID
  let (_, count) ← c.flushLocalLocked b file
  return count

/-! ### SHRINCS store-then-sign API -/

/-- Register a SHRINCS keypair `(pubkey, sfStructure)` in the append-only state log. -/
def registerShrincsKey (c : CloudStateLogController) (pubkey sfStructure : ByteArray)
    (label : String := "") : CloudM StateLogEntry := c.lockedCloud do
  unless pubkey.size == shrincsPubkeyBytes do
    throw (.failed s!"SHRINCS pubkey must be {shrincsPubkeyBytes} bytes")
  unless validSfStructure sfStructure do
    throw (.failed "invalid SHRINCS FXMSS structure")
  unless label.utf8ByteSize ≤ maximumLabelBytes do
    throw (.failed "SHRINCS key label is too large")
  let b ← c.requireBinding
  let (file, _) ← LocalStateLogFile.loadOrCreate b.dir b.network b.walletID
  let (_, entry) ← c.appendEventLocked b file (.shrincsKeyRegister pubkey sfStructure label) (requireCloud := b.cloudEnabled)
  return entry

/-- Durably mark a SHRINCS key permanently exhausted (dominating all counters across all devices). -/
def markShrincsExhausted (c : CloudStateLogController) (pubkey : ByteArray) (reason : String) :
    CloudM StateLogEntry := c.lockedCloud do
  unless pubkey.size == shrincsPubkeyBytes do
    throw (.failed s!"SHRINCS pubkey must be {shrincsPubkeyBytes} bytes")
  unless reason.utf8ByteSize ≤ maximumLabelBytes do
    throw (.failed "exhaustion reason is too large")
  let b ← c.requireBinding
  let (file, _) ← LocalStateLogFile.loadOrCreate b.dir b.network b.walletID
  let (_, entry) ← c.appendEventLocked b file (.shrincsMarkExhausted pubkey reason) (requireCloud := b.cloudEnabled)
  return entry

/-- **Store-then-sign commit gate** (`docs/state.md`):
    1. Refuses stateful signing (returning `.useStateless`) if any rollback/equivocation alert is active,
       or if the SHRINCS key is already exhausted or compromised.
    2. Computes the next unused counter via `ShrincsKeyState.planReserve`. If no FXMSS leaves remain,
       durably commits `.shrincsMarkExhausted` and returns `.useStateless`.
    3. Durably commits `.shrincsReserveCounter` (advancing `nextCounter` and setting `exhaustedAfter` on
       the final leaf) to atomic local storage AND (when iCloud is enabled) to CloudKit **before**
       returning `.reserved counter`.
    4. If durable commit fails (disk or CloudKit error), throws `CloudError` so signing NEVER proceeds! -/
def reserveShrincsCounter (c : CloudStateLogController) (pubkey : ByteArray) :
    CloudM ReserveOutcome := c.lockedCloud do
  unless pubkey.size == shrincsPubkeyBytes do
    throw (.failed s!"SHRINCS pubkey must be {shrincsPubkeyBytes} bytes")
  let b ← c.requireBinding
  let (file, _) ← LocalStateLogFile.loadOrCreate b.dir b.network b.walletID
  if file.projection.hasAlerts then
    return .useStateless "state-log integrity alert detected; forcing stateless SLH-DSA"
  let some keyState := file.projection.shrincsKey? pubkey
    | throw (.failed "SHRINCS key is not registered in state log")
  if keyState.compromised then
    return .useStateless "SHRINCS key marked compromised; forcing stateless SLH-DSA"
  if keyState.exhausted then
    return .useStateless "SHRINCS key permanently exhausted; forcing stateless SLH-DSA"
  match keyState.planReserve with
  | none =>
    discard <| c.appendEventLocked b file (.shrincsMarkExhausted pubkey "fxmss leaves exhausted") (requireCloud := b.cloudEnabled)
    return .useStateless "SHRINCS FXMSS leaves exhausted; forcing stateless SLH-DSA"
  | some (reservedCounter, updatedState, exhaustedAfter) =>
    let ev := StateLogEvent.shrincsReserveCounter pubkey reservedCounter updatedState.nextCounter exhaustedAfter
    let (_, entry) ← c.appendEventLocked b file ev (requireCloud := b.cloudEnabled)
    return .reserved reservedCounter entry exhaustedAfter

/-- Store-then-sign signing wrapper: commits counter advance (or detects stateless fallback) BEFORE
    invoking `signFn : Option UInt64 → IO (Except String ByteArray)`. If durable commit fails,
    `signFn` is never called. -/
def signWithStoreThenSign (c : CloudStateLogController) (pubkey : ByteArray)
    (signFn : Option UInt64 → IO (Except String ByteArray)) : CloudM (ByteArray × Option UInt64) := do
  match ← c.reserveShrincsCounter pubkey with
  | .reserved ctr _ _ =>
    match ← CloudM.io (signFn (some ctr)) with
    | .ok sig => return (sig, some ctr)
    | .error err => throw (.failed err)
  | .useStateless _ =>
    match ← CloudM.io (signFn none) with
    | .ok sig => return (sig, none)
    | .error err => throw (.failed err)

/-- End-to-end BIP SHRINCS store-then-sign: durably commits the counter advance (or exhaustion/compromise
    stateless fallback) locally AND to iCloud BEFORE invoking `Winnow.Shrincs.sign`. -/
def signShrincsMessage (c : CloudStateLogController) (seckey message ctx : ByteArray)
    (optRand : Option ByteArray := none) : CloudM (ByteArray × Option UInt64) := do
  unless seckey.size == Winnow.Shrincs.SHRINCS_SECKEY_SIZE do
    throw (.failed s!"SHRINCS seckey must be {Winnow.Shrincs.SHRINCS_SECKEY_SIZE} bytes")
  let pubkey := Winnow.Shrincs.pubkeyFromSeckey seckey
  c.signWithStoreThenSign pubkey fun ctr? =>
    pure <| match Winnow.Shrincs.sign message ctx seckey ctr? optRand with
      | .ok sig => .ok sig
      | .error e => .error e.name

/-! ### Checkpoint compaction -/

/-- Append a compacted `StateLogCheckpoint` entry preserving `(seq, entryHash)` and every SHRINCS
    counter/exhaustion/compromise floor, then prune older entries from the local tail. -/
def createCheckpoint (c : CloudStateLogController) : CloudM StateLogEntry := c.lockedCloud do
  let b ← c.requireBinding
  let (file, _) ← LocalStateLogFile.loadOrCreate b.dir b.network b.walletID
  let some head := file.ownHead | throw (.failed "cannot checkpoint an empty state log")
  let cp := file.projection.makeCheckpoint head.seq head.entryHash
  let (afterAppend, cpEntry) ← c.appendEventLocked b file (.checkpoint cp) (requireCloud := b.cloudEnabled)
  let kept := match afterAppend.uploadedSeq with
    | some u =>
      if u ≥ cpEntry.seq then #[cpEntry]
      else afterAppend.entries.filter (·.seq > u)
    | none => afterAppend.entries
  let compacted : LocalStateLogFile := { afterAppend with entries := kept }
  CloudM.io (LocalStateLogFile.save b.dir compacted)
  return cpEntry

/-! ### Backup metadata absorption (restore & cross-device cross-check) -/

/-- Absorb authenticated `BackupLogMeta` from a restored or peer `CloudWalletBackup`.
    Merges the carried head (catching same-seq equivocation without false-rolling back lagging snapshots)
    and merges any carried checkpoint's SHRINCS counter/exhaustion floors atomically to disk. -/
def absorbBackupMeta (c : CloudStateLogController) (logMeta : BackupLogMeta) :
    IO (List IntegrityAlert) := c.locked do
  let some b ← c.binding.get | return []
  match ← (LocalStateLogFile.loadOrCreate b.dir b.network b.walletID).run with
  | .error _ => return []
  | .ok (file, _) =>
    let res := DeviceSync.reconcileWithStateLog b.network b.walletID file.projection #[] #[logMeta] #[]
    let updated : LocalStateLogFile := { file with projection := res.projection }
    LocalStateLogFile.save b.dir updated
    return res.alerts

/-- Fail-safe guard when restoring from a static `WalletBackup` snapshot and the live state-log poll
    cannot complete: marks all active SHRINCS keys compromised so the restored device falls back to
    stateless SLH-DSA rather than risking counter reuse from a potentially stale backup snapshot. -/
def markAllShrincsCompromisedOnStaleRestore (c : CloudStateLogController) : IO Unit := c.locked do
  let some b ← c.binding.get | return
  match ← (LocalStateLogFile.loadOrCreate b.dir b.network b.walletID).run with
  | .error _ => return
  | .ok (file, _) =>
    if file.projection.shrincsKeys.any (!·.isForcedStateless) then
      let updatedProj := { file.projection with shrincsKeys := markAllShrincsCompromised file.projection.shrincsKeys }
      LocalStateLogFile.save b.dir { file with projection := updatedProj }

/-! ### Multi-device remote polling, integrity verification, and merge -/

/-- Check this device's own remote entries against locally persisted `uploadedSeq` and `entries`/`ownHead`
    to detect single-device CloudKit rollback, truncation, or equivocation attacks. -/
private def checkOwnRemoteStream (file : LocalStateLogFile)
    (ownSummaries : Array CloudStateLogSummary) : Option IntegrityAlert :=
  match file.uploadedSeq with
  | none => none
  | some uSeq =>
    if ownSummaries.isEmpty then
      some (.truncated file.deviceID uSeq)
    else
      let maxRemote := ownSummaries.foldl (fun acc s => max acc s.seq) 0
      if maxRemote < uSeq then
        some (.rollback file.deviceID uSeq maxRemote)
      else
        let conflictLocal := ownSummaries.findSome? fun s =>
          match file.entries.find? (·.seq == s.seq) with
          | some localEntry =>
            if localEntry.entryHash != s.entryHash then
              some (IntegrityAlert.equivocation file.deviceID s.seq localEntry.entryHash s.entryHash)
            else none
          | none => none
        match conflictLocal with
        | some al => some al
        | none =>
          match file.ownHead with
          | some h =>
            match ownSummaries.find? (·.seq == h.seq) with
            | some s =>
              if s.entryHash != h.entryHash then
                some (.equivocation file.deviceID h.seq h.entryHash s.entryHash)
              else none
            | none => none
          | none => none

/-- Poll CloudKit for all `WalletStateLogEntry` records of the bound wallet, verify every stream's
    AES-GCM authentication, AAD, hash chain, and high-water marks (detecting rollback, truncation,
    tampering, and fork/equivocation), merge verified projections monotonically, and persist atomically. -/
def pollRemote (c : CloudStateLogController) (backupMetas : Array BackupLogMeta := #[]) :
    CloudM StateLogPollReport := c.lockedCloud do
  let b ← c.requireBinding
  let (file, _) ← LocalStateLogFile.loadOrCreate b.dir b.network b.walletID
  if !b.cloudEnabled then
    return { projection := file.projection }
  let account ← c.resolveAccount b
  let allSummaries ← c.logStore.list b.network b.walletID
  let mut proj := file.projection
  let mut alerts : List IntegrityAlert := []
  let pushAlert (al : IntegrityAlert) (p : StateLogProjection) (als : List IntegrityAlert) :
      StateLogProjection × List IntegrityAlert :=
    (p.applyIntegrityAlert al, if als.contains al then als else als ++ [al])
  -- 1. Check our own uploaded stream against CloudKit for rollback/truncation/equivocation/middle-deletion
  let ownSummaries := (allSummaries.filter (·.deviceID == file.deviceID)).qsort (·.seq < ·.seq)
  if let some al := checkOwnRemoteStream file ownSummaries then
    let (p', als') := pushAlert al proj alerts
    proj := p'
    alerts := als'
  if !ownSummaries.isEmpty && file.uploadedSeq.isSome then
    match ← CloudM.io (c.keys.load file.deviceID).run with
    | .ok ownKey =>
      let mut ownOpened : Array StateLogEntry := #[]
      let mut ownCorrupt := false
      for s in ownSummaries do
        match ← CloudM.io (c.logStore.load s.recordName account).run with
        | .ok sealed =>
          match openEntry ownKey sealed with
          | .ok opened =>
            if opened.seq != s.seq || opened.entryHash != s.entryHash || opened.prevHash != s.prevHash then
              let (p', als') := pushAlert (.brokenChain file.deviceID s.seq) proj alerts
              proj := p'; alerts := als'; ownCorrupt := true
            else
              ownOpened := ownOpened.push opened
          | .error _ =>
            let (p', als') := pushAlert (.brokenChain file.deviceID s.seq) proj alerts
            proj := p'; alerts := als'; ownCorrupt := true
        | .error _ =>
          ownCorrupt := true
      if !ownCorrupt then
        match verifyChain b.network b.walletID file.deviceID ownOpened.toList none with
        | .ok _ => pure ()
        | .error al =>
          let (p', als') := pushAlert al proj alerts
          proj := p'; alerts := als'
    | .error _ => pure ()
  -- 2. Group peer summaries by deviceID
  let peerSummaries := allSummaries.filter (·.deviceID != file.deviceID)
  let mut peerDeviceIDs : Array String := #[]
  for s in peerSummaries do
    if !peerDeviceIDs.contains s.deviceID then peerDeviceIDs := peerDeviceIDs.push s.deviceID
  -- 3. Check previously observed peer devices for truncation/disappearance
  for obs in proj.knownHeads do
    if obs.deviceID == file.deviceID then continue
    if !peerDeviceIDs.contains obs.deviceID then
      let (p', als') := pushAlert (.truncated obs.deviceID obs.seq) proj alerts
      proj := p'
      alerts := als'
  -- 4. Download, decrypt, and verify each peer stream
  let mut verifiedStreams : Array (String × List StateLogEntry) := #[]
  let mut unreadKeysMissing : Nat := 0
  let mut unreadFailed : Nat := 0
  let mut entriesReplayed : Nat := 0
  for peerID in peerDeviceIDs do
    let devSummaries := (peerSummaries.filter (·.deviceID == peerID)).qsort (·.seq < ·.seq)
    if let some obs := proj.headOf peerID then
      let maxSeq := devSummaries.foldl (fun acc s => max acc s.seq) 0
      if maxSeq < obs.seq then
        let (p', als') := pushAlert (.rollback peerID obs.seq maxSeq) proj alerts
        proj := p'; alerts := als'
        continue
      if let some same := devSummaries.find? (·.seq == obs.seq) then
        if same.entryHash != obs.entryHash then
          let (p', als') := pushAlert (.equivocation peerID obs.seq obs.entryHash same.entryHash) proj alerts
          proj := p'; alerts := als'
          continue
    let key ← match ← CloudM.io (c.keys.load peerID).run with
      | .ok k => pure k
      | .error (.issue .keychainUnavailable) =>
        unreadKeysMissing := unreadKeysMissing + 1
        continue
      | .error _ =>
        unreadFailed := unreadFailed + 1
        continue
    let mut openedEntries : Array StateLogEntry := #[]
    let mut streamCorrupt : Option UInt64 := none
    for s in devSummaries do
      match ← CloudM.io (c.logStore.load s.recordName account).run with
      | .error _ =>
        unreadFailed := unreadFailed + 1
        streamCorrupt := some s.seq
        break
      | .ok sealed =>
        if sealed.recordName != s.recordName || sealed.seq != s.seq ||
           sealed.deviceID != peerID || sealed.walletID != b.walletID ||
           sealed.network != b.network || sealed.entryHash != s.entryHash ||
           sealed.prevHash != s.prevHash then
          let (p', als') := pushAlert (.brokenChain peerID s.seq) proj alerts
          proj := p'; alerts := als'
          streamCorrupt := some s.seq
          break
        match openEntry key sealed with
        | .error _ =>
          let (p', als') := pushAlert (.brokenChain peerID s.seq) proj alerts
          proj := p'; alerts := als'
          streamCorrupt := some s.seq
          break
        | .ok entry =>
          openedEntries := openedEntries.push entry
    if streamCorrupt.isNone then
      entriesReplayed := entriesReplayed + openedEntries.size
      verifiedStreams := verifiedStreams.push (peerID, openedEntries.toList)
  -- 5. Reconcile verified peer streams + backup head metadata via DeviceSync rules
  let reconciled := DeviceSync.reconcileWithStateLog b.network b.walletID proj verifiedStreams backupMetas #[]
  proj := reconciled.projection
  for al in reconciled.alerts do
    if !alerts.contains al then alerts := alerts ++ [al]
  let mut updatedFile : LocalStateLogFile := { file with projection := proj }
  CloudM.io (LocalStateLogFile.save b.dir updatedFile)
  -- 6. Flush any pending local entries if no integrity alerts were triggered
  if alerts.isEmpty then
    match ← CloudM.io (c.flushLocalLocked b updatedFile).run with
    | .ok (flushed, _) => updatedFile := flushed
    | .error _ => pure ()
  return {
    devicesChecked := peerDeviceIDs.size
    entriesReplayed
    unreadKeysMissing
    unreadFailed
    alerts
    projection := updatedFile.projection
    replicas := reconciled.replicas
  }

end CloudStateLogController
end WinnowApp.Real
