import WinnowApp.Real.Send
import WinnowApp.Real.PqsbStore
import Winnow.Keys.PqsbKeys
import Winnow.Pqsb

/-! # Quantum-safe locks in the app (Settings → Security → Quantum-safe locks; `docs/quantum-safe-locks.md`)

Not from upstream: Winnow's own, over the core (`Env`: the wallet, the scan, the broadcaster) and the lock
file (`PqsbStore`). A lock is a P2WSH coin whose script is a PQSB lock's (`Winnow/Pqsb`); this is what the
app does with one, and every rule here is there because a lock's secrets are good for one spend.

**Made.** `createLock` derives lock `n` of the wallet's account key (`Keys/PqsbKeys.lean`), checks the
secrets (`checkSetup`), and files the script as `checking`. The secrets are let go. Nothing is shown until
the chain has been looked through for the script, from the first block a lock of this wallet's could be in
(`PqsbLock.firstBlock`, or the wallet's own first block if that is later) to its last: the same key gives the
same lock on another device, and a lock that was used is never offered as new.

**Watched.** The lock layer rides on the account hooks the scan already has (`hooks`): every lock's script
is watched with the accounts', a matched block is read for payments to a lock and for the spend of its coin,
and a rollback takes them back. Each lock also keeps its own `scannedThrough`. Before a pass and again when
it has scanned, `catchUp` brings a lock that is behind (new, restored, or of a wallet that was not open) up
to the wallet's scan by range scans of its own; a lock a pass watched from its first block is current to
where the pass got. What a look that cannot go on waits for is kept for the lock's page (`checkNote`): a lock
is never left looked-for with nothing said. A head start from another device, which jumps the wallet over
blocks without scanning them, is refused while the wallet has a lock.

**Paid.** Send knows a lock's address: a payment to one is taken only for a lock that is fresh and was never
paid, and for at least what moving it out again costs (`guardSend`). The payment's identifier is written
down, and a lock paid by that payment is this device's (`funded`); paid by any other, it is `inherited` and
waits for the person's word (`takeOverLock`), since nothing on the chain says whether another device with
the same wallet means to spend it.

**Moved out.** `previewLockMove` fixes the whole spend but two numbers: the coin, an address of this wallet,
and a fee that cannot be raised later. `startLockMove`, after device authentication, derives the secrets
again and searches for the two numbers on this device's threads (`Pqsb/Search.lean`). When the search has
them, in this order: the spend is signed and checked as a stranger would check it (`Pqsb.sign`); the fee and
the output are checked against what nodes relay; **the signed bytes are written to the lock file**; and only
then is the spend announced. A spend that cannot be written is never announced, and from the moment it is
written the only thing the app will do with the lock is announce those bytes again (`announceLock`).

A search cancelled or killed before that write has shown nothing to anyone. Its place is written down as it
goes, so a search interrupted by the app's end is taken up where it was, for the same output; cancelling
forgets it, and another fee can be chosen.

The secrets exist only inside a running search (`LockJob`) and are never written. -/

namespace WinnowApp.Real
open Winnow WinnowApp.RecordsReal
open Winnow.Pqsb (Level)

/-- A search under way. -/
structure LockJob where
  id : String
  stop : IO.CancelToken
  shared : IO.Ref Pqsb.Search.Shared
  /-- The tries a search interrupted earlier had made. -/
  triedBefore : Nat
  /-- How a search that ended without a spend ended; none while it runs. -/
  ended : IO.Ref (Option String)
  /-- Whether its thread has returned. -/
  done : IO.Ref Bool

structure PqsbApp where
  keys : StoreKeyVault
  writeData : WriteData := writeAtomically
  state : Std.Mutex PqsbStore
  /-- The wallet and directory the store was read for. -/
  loadedFor : IO.Ref (Option (String × String))
  /-- The core this store serves, once it exists (the hooks are made before it). -/
  env : IO.Ref (Option Env)
  jobs : IO.Ref (Array LockJob)
  /-- The locks the last pass's scripts had from that pass's first block, and that block. -/
  riding : IO.Ref (Array String × UInt32)
  /-- Whether signed spends no block has taken were handed to the broadcaster since the store was read. -/
  announced : IO.Ref Bool
  /-- What the look for the locks being checked last got to, or waits for; none with nothing to say. -/
  checkNote : IO.Ref (Option String)
  /-- Tries a second on this device, measured once. -/
  rate : IO.Ref (Option Float)
  measuring : IO.Ref Bool
  /-- The threads a search runs on; none for all but one of the device's. -/
  threads : IO.Ref (Option Nat)

def PqsbApp.new (keys : StoreKeyVault) (writeData : WriteData := writeAtomically) : IO PqsbApp := do
  return { keys, writeData, threads := ← IO.mkRef none, state := ← Std.Mutex.new {}, loadedFor := ← IO.mkRef none,
           env := ← IO.mkRef none, jobs := ← IO.mkRef #[], riding := ← IO.mkRef (#[], 0), announced := ← IO.mkRef false,
           checkNote := ← IO.mkRef none, rate := ← IO.mkRef none, measuring := ← IO.mkRef false }

namespace PqsbApp

/-- The levels a lock can be made at here: level 88's search is beyond a phone. -/
def offeredLevels : List Level := [.l64, .l72, .l80]

/-- Blocks a deposit needs before the lock is moved out: a lock signed for a coin that a reorganisation then
takes away has shown its openings for nothing. -/
def neededConfirmations (network : Tx.BitcoinNetwork) : Nat := if network == .regtest then 1 else 6

/-- Locks made and never paid that a wallet may have at once. -/
def maximumUnused : Nat := 5

/-- The fee rate, in sat/kvB, that the least deposit is worked out at: ten times the relay floor, so that a
lock paid the least can still be moved out when fees are higher than today's. -/
def cushionRate : Nat := 10_000

def notOfferedText : String := "Quantum-safe locks are not offered on this network."
def unknownLockText : String := "That lock is not one of this wallet's."

def read (a : PqsbApp) : IO PqsbStore := a.state.atomically get

def threadCount (a : PqsbApp) : IO Nat := do
  return (← a.threads.get).getD (max 1 ((System.Platform.Internal.getHardwareConcurrency ()).toNat - 1))

/-- A script the size of the wallet's own addresses' (Taproot), for working out what a move will weigh
before there is an address to move to. -/
def addressSizedScript : ByteArray := ByteArray.mk (#[0x51, 0x20] ++ Array.replicate 32 0)

/-- Every search told to stop, and waited for. -/
def stopJobs (a : PqsbApp) : IO Unit := do
  let jobs ← a.jobs.get
  for job in jobs do job.stop.set
  for job in jobs do
    for _ in [0:600] do
      if ← job.done.get then break
      IO.sleep 50
  a.jobs.set #[]

/-- The open wallet's store, read if it is not the one in hand; false with no wallet open. -/
def ready (a : PqsbApp) : IO Bool := do
  let some env ← a.env.get | return false
  let c ← env.get
  let (some w, some dir) := (c.wallet, c.dir) | do
    a.state.atomically (set ({} : PqsbStore))
    a.loadedFor.set none
    return false
  let key := (w.id, dir)
  if (← a.loadedFor.get) == some key && !(← a.read).unavailable then return true
  let path := dirFile (networkDirOf dir) (PqsbStore.fileName w.id)
  let store ← PqsbStore.configure a.keys (some path) w.network
  a.state.atomically (set store)
  a.loadedFor.set (some key)
  a.riding.set (#[], 0)
  a.announced.set false
  a.checkNote.set none
  return true

/-- The records changed by `f` and written; they change in memory only when the file has. -/
def modify {α} (a : PqsbApp) (f : Array PqsbLockRecord → Except String (Array PqsbLockRecord × α)) : IO α := do
  unless ← a.ready do failWith .noWallet
  RM.toIO <| a.state.atomically do
    let s ← get
    match f s.records with
    | .error e => (throw (.named "locks" e) : RM _)
    | .ok (candidate, answer) =>
      if candidate != s.records then set (← (s.mutate a.keys a.writeData candidate : RM _))
      return answer

/-- One record changed by `f`, which may refuse. -/
def change (a : PqsbApp) (id : String) (f : PqsbLockRecord → Except String PqsbLockRecord) : IO PqsbLockRecord :=
  a.modify fun records => do
    let some r := records.find? (·.id == id) | throw unknownLockText
    let next ← f r
    return (records.map fun x => if x.id == id then next else x, next)

def record (a : PqsbApp) (id : String) : IO PqsbLockRecord := do
  unless ← a.ready do failWith .noWallet
  let some r := (← a.read).record? id | failText unknownLockText
  return r

/-! ## The hooks into the scan -/

/-- The scripts the scan watches for the locks. -/
def scripts (a : PqsbApp) : IO (Array ByteArray) := do
  unless ← a.ready do return #[]
  return (← a.read).records.map (·.scriptPubKey)

/-- A matched block read for the locks: payments to a lock's script, and the spend of a lock's coin. A
transaction's outputs are read before its inputs, and the transactions in the block's order, so a coin paid
and spent in one block is both. -/
def applied (records : Array PqsbLockRecord) (m : Net.BlockMatch) : Array PqsbLockRecord := Id.run do
  let mut records := records
  for tx in m.block.transactions do
    let txid := tx.txid
    for h : vout in [0:tx.outputs.size] do
      let output := tx.outputs[vout]'h.2.1
      records := records.map fun r =>
        if r.scriptPubKey == output.scriptPubKey then
          r.paid { txid, vout := vout.toUInt32, amount := output.value, height := m.height }
        else r
    for input in tx.inputs do
      records := records.map fun r =>
        match r.coin? with
        | some coin =>
          if coin.txid == input.previousOutput.txid && coin.vout == input.previousOutput.vout &&
              r.spendTxid != some txid then r.spentBy txid m.height
          else r
        | none => r
  return records

/-- A matched block's payments and spends written to the locks; whether they were. A block that cannot be
written is not lost: no lock is taken as watched by this pass any more, and the next looks again from where
each lock's record stops. -/
def applyMatch (a : PqsbApp) (m : Net.BlockMatch) : IO Bool := do
  unless ← a.ready do return true
  try
    a.modify fun records => pure (applied records m, ())
    return true
  catch e =>
    a.riding.set (#[], 0)
    if let some env ← a.env.get then env.journal "locks.applyFailed" [("height", toString m.height), ("error", toString e)]
    return false

/-- The `multisigRollBack` half. -/
def rollBack (a : PqsbApp) (fork : UInt32) : IO Unit := do
  unless ← a.ready do return
  a.riding.set (#[], 0)
  try a.modify fun records => pure (records.map (·.rolledBack fork), ())
  catch e =>
    if let some env ← a.env.get then env.journal "locks.rollBackFailed" [("fork", toString fork), ("error", toString e)]

/-- Any unconfirmed CPFP child transaction currently pending in `broadcaster` that spends `(parentTxid, 0)`. -/
def pendingChildFor (broadcaster : Winnow.IO.TxBroadcaster) (parentTxid : ByteArray) :
    IO (Option (Transaction × Option Float)) := do
  let st ← broadcaster.state.get
  let mut best : Option (Transaction × Option Float) := none
  for (_, (e : Winnow.IO.PendingTx)) in st.pending.toList do
    if e.confirmedAtHeight.isNone &&
        e.transaction.inputs.any (fun i => i.previousOutput.txid == parentTxid && i.previousOutput.vout == 0) then
      best := match best with
        | none => some (e.transaction, e.feeRate)
        | some (prevTx, prevRate) =>
          if e.feeRate.getD 0 > prevRate.getD 0 then some (e.transaction, e.feeRate) else some (prevTx, prevRate)
  return best

/-- Signed spends no block has yet are the broadcaster's to announce: once after the store is read, so a
phone restored from a backup, whose broadcaster knows nothing, goes on announcing them. -/
def announcePending (a : PqsbApp) (env : Env) : IO Unit := do
  if ← a.announced.get then return
  let some stack := (← env.get).stack | return
  a.announced.set true
  for r in (← a.read).records do
    if r.phase != .signed then continue
    let some raw := r.signedTx | continue
    match ← (runNet (stack.broadcaster.broadcast raw none)).toBaseIO with
    | .ok txid =>
      env.journal "locks.announced" [("id", r.id), ("txid", Winnow.displayHex txid)]
      if let some (childTx, childRate) ← pendingChildFor stack.broadcaster txid then
        discard <| (runNet (stack.broadcaster.broadcast (childTx.serialized true) childRate)).toBaseIO
    | .error e =>
      a.announced.set false
      env.journal "locks.announceFailed" [("id", r.id), ("error", toString e)]

/-- Range scans one look for the locks behind may make before the pass goes on; each is a minute at most. -/
def catchUpRuns : Nat := 3

def waitingForSyncText : String := "Waiting for this wallet to catch up with the chain."

def lookedThroughText (reached target : UInt32) : String :=
  s!"Looked through block {groupDigits reached.toNat} of {groupDigits target.toNat}."

def lookWaitingText (reason : String) : String :=
  s!"Winnow could not look through the chain just now, and tries again by itself. {reason}"

/-- The locks brought up to the wallet's scan, whose next block is `frontier`.

A lock the last pass watched from its first block has been looked for through the block before `frontier`.
Every other lock is looked for by range scans from where its record stops; a new lock from the first block it
could be in (`PqsbLock.firstBlock`), or the wallet's own first block if that is later. A scan that does not
finish leaves each lock where it got, and says what it waits for (`checkNote`).

A lock being checked becomes fresh only once it has been looked for through the chain's last block: while the
wallet has blocks left to scan, one of them may pay it. -/
def bringUp (a : PqsbApp) (env : Env) (scan : RangeScanner) : IO Unit := do
  let store ← a.read
  if store.records.isEmpty || store.notice.isSome then return
  let core ← env.get
  let (some w, some stack) := (core.wallet, core.stack) | return
  let state ← w.state
  let frontier := state.nextScanHeight
  if frontier == 0 then return
  let target := frontier - 1
  -- the wallet's scan is one past the last header: nothing is left for it to scan that the chain has now
  let atTip := frontier == (← stack.chain.height) + 1
  let first := max state.creationHeight (PqsbLock.firstBlock w.network)
  let mut waiting : Option String := none
  for _ in [0:catchUpRuns] do
    waiting := none
    let store ← a.read
    let (ridden, since) ← a.riding.get
    let next (r : PqsbLockRecord) : UInt32 :=
      if ridden.contains r.id && since ≤ frontier then frontier
      else match r.scannedThrough with
        | some through => max first (through + 1)
        | none => first
    let behind := store.records.filter fun r => next r ≤ target
    let mut through : Option UInt32 := none
    let mut complete := true
    if !behind.isEmpty then
      let begin := behind.foldl (fun low r => min low (next r)) target
      let lost ← IO.mkRef false
      match ← (scan begin target (behind.map (·.scriptPubKey)) fun m => do
          unless ← a.applyMatch m do lost.set true).toBaseIO with
      | .ok (reached, whole) => through := reached; complete := whole
      | .error e =>
        complete := false
        waiting := some (lookWaitingText (toString e))
        env.journal "locks.catchUpWaiting" [("from", toString begin), ("error", toString e)]
      -- a block that could not be written was not looked through
      if ← lost.get then
        complete := false
        through := none
        waiting := some (lookWaitingText "A block could not be saved to the locks.")
    -- only the locks this run began with: one made meanwhile has not been looked for at all
    let lagging := behind.map (·.id)
    let ahead := (store.records.filter fun r => next r > target).map (·.id)
    a.modify fun records => pure (records.map (fun r =>
      if ahead.contains r.id then r.scanned target atTip
      else if !lagging.contains r.id then r
      else if complete then r.scanned target atTip
      else match through with
        | some reached => if reached + 1 ≥ next r then r.scanned reached false else r
        | none => r), ())
    let current := (← a.read).records.filter fun r =>
      (ahead.contains r.id || lagging.contains r.id) && r.scannedThrough.any (· ≥ target)
    a.riding.set (current.map (·.id), frontier)
    -- done, or as far as this look gets: a run that moved nothing is not tried again at once
    if complete || through.isNone then break
  let checking := (← a.read).records.filter (·.phase == .checking)
  a.checkNote.set <|
    if checking.isEmpty then none
    else match waiting with
      | some text => some text
      | none =>
        if !atTip then some waitingForSyncText
        else
          let reached := checking.foldl (fun low r => min low (r.scannedThrough.getD 0)) target
          if reached ≥ first && reached < target then some (lookedThroughText reached target) else none

/-- `bringUp`, before a pass (the `multisigCatchUp` half) and when it has scanned (`locksAfterPass`); never
why a pass fails. -/
def catchUp (a : PqsbApp) (scan : RangeScanner) : IO Unit := do
  unless ← a.ready do return
  let some env ← a.env.get | return
  a.announcePending env
  try a.bringUp env scan
  catch e =>
    a.checkNote.set (some (lookWaitingText (toString e)))
    env.journal "locks.catchUpFailed" [("error", toString e)]

/-- The lock layer over the hooks below it: the locks' scripts watched with the accounts', a matched block
and a rollback given to the locks as well, a lock behind brought up before a pass, and no head start while
the wallet has a lock. -/
def hooks (a : PqsbApp) (base : Hooks) : Hooks :=
  { base with
    configure := fun n dir => do
      let r ← base.configure n dir
      -- another wallet, or none: its searches end, and its store is read when it is next asked for
      a.stopJobs
      a.loadedFor.set none
      return r
    multisigWatchScripts := fun network => do
      match ← base.multisigWatchScripts network with
      | .ok xs => return .ok (xs ++ (← a.scripts))
      | .error e => return .error e
    multisigApply := fun m network => do
      discard <| a.applyMatch m
      base.multisigApply m network
    multisigCatchUp := fun network frontier scan hashes => do
      base.multisigCatchUp network frontier scan hashes
      a.catchUp scan
    locksAfterPass := fun scan => do
      base.locksAfterPass scan
      a.catchUp scan
    multisigRollBack := fun fork => do
      base.multisigRollBack fork
      a.rollBack fork
    multisigHeadStart := fun theirs => do
      if (← a.ready) && !(← a.read).records.isEmpty then return false
      base.multisigHeadStart theirs
    locksBackup := do
      unless ← a.ready do return #[]
      let s ← a.read
      -- a locked phone's backup waits, as it does for the accounts; a lock file that cannot be read at all
      -- does not hold the wallet's backup back for good: the backup is made without the locks, and says so
      if s.unavailable then failText PqsbStore.unavailableMessage
      if s.isDamaged then
        if let some env ← a.env.get then env.journal "locks.backupWithoutLocks" []
        return #[]
      return s.records
    locksRestore := fun theirs => do
      if theirs.isEmpty then return
      a.modify fun records => pure (PqsbLockRecord.mergeAll records theirs, ()) }

/-! ## What the screens ask -/

def needWallet (env : Env) : IO Wallet := do
  let some w := (← env.get).wallet | failWith .noWallet
  return w

def tip (env : Env) : IO UInt32 := do
  match (← env.get).stack with
  | some s => s.chain.height
  | none => return 0

/-- The secrets of a record, derived again from the wallet's key (one read of it), and held to the record's
script: secrets that do not give it are another wallet's. -/
def secretsOf (env : Env) (r : PqsbLockRecord) : IO (Pqsb.Secrets × Pqsb.Lock) := do
  let w ← needWallet env
  let account ← runWM w.accountPrivateKey
  let seed ← match Keys.PqsbKeys.lockSeed account r.index with
    | .ok seed => pure seed
    | .error e => failText s!"The lock's key could not be derived ({e.name})."
  let some secrets := Pqsb.generate seed r.level | failText "The lock's secrets could not be made."
  let some lock := secrets.lock | failText "The lock's secrets could not be made."
  unless lock.script == r.script do failText "This wallet's key does not open that lock."
  return (secrets, lock)

/-- A script of a new lock: derived, checked, and the secrets let go. -/
def derive (account : Keys.HDKey) (index : UInt32) (level : Level) : IO ByteArray := do
  let seed ← match Keys.PqsbKeys.lockSeed account index with
    | .ok seed => pure seed
    | .error e => failText s!"The lock's key could not be derived ({e.name})."
  let some secrets := Pqsb.generate seed level | failText "The lock's secrets could not be made."
  unless Pqsb.checkSetup secrets do failText "The lock's secrets did not pass their check. Nothing was made."
  let some lock := secrets.lock | failText "The lock's secrets could not be made."
  return lock.script

def requireOffered (env : Env) : IO Unit := do
  let some n := (← env.get).network | failWith .noWallet
  unless n.offersLocks do failText notOfferedText

/-- The index a new lock is made at: past every lock that was made here or found paid. -/
def nextIndex (records : Array PqsbLockRecord) : UInt32 :=
  records.foldl (fun next r => if r.offered || !r.deposits.isEmpty then max next (r.index + 1) else next) 0

/-- `Backend.createLock`. -/
def createLock (a : PqsbApp) (env : Env) (bits : Nat) : IO String := do
  requireOffered env
  let some level := offeredLevels.find? (·.bits == bits) | failText s!"A lock of level {bits} is not offered here."
  unless ← a.ready do failWith .noWallet
  let w ← needWallet env
  let records := (← a.read).records
  if (← a.read).notice.isSome then failText ((← a.read).notice.getD "")
  unless (records.filter fun r => r.offered && r.deposits.isEmpty && r.phase.rank ≤ PqsbLock.Phase.fresh.rank).size < maximumUnused do
    failText s!"This wallet already has {maximumUnused} locks that were never paid. Use one of them."
  let index := nextIndex records
  let script ← derive (← runWM w.accountPrivateKey) index level
  let id ← a.modify fun records => do
    match records.find? (·.script == script) with
    | some known =>
      -- one looked for earlier (`findLocks`) and not paid is the same lock: now it is the person's
      unless known.deposits.isEmpty do throw "That lock was already paid. It is listed among the wallet's locks."
      return (records.map fun r => if r.script == script then { r with offered := true } else r, known.id)
    | none =>
      unless records.size < PqsbLockRecord.maximumLocks do throw "This wallet has as many locks as it can keep."
      let r : PqsbLockRecord := { index, level, script, offered := true }
      return (records.push r, r.id)
  env.journal "locks.created" [("id", id), ("level", toString bits), ("index", toString index)]
  return id

/-- How many indexes past the last lock known `findLocks` looks for. -/
def lookAhead : UInt32 := 5

/-- `Backend.findLocks`: the locks this wallet's key gives at the indexes up to five past the last one known,
at every level offered, looked for from the first block a lock could be in. One found paid is listed as inherited; when
the last ones looked for were paid, looking again goes further. -/
def findLocks (a : PqsbApp) (env : Env) : IO Nat := do
  requireOffered env
  unless ← a.ready do failWith .noWallet
  let w ← needWallet env
  let account ← runWM w.accountPrivateKey
  let known := (← a.read).records
  let last := known.foldl (fun n r => max n (r.index + 1)) 0
  let mut found : Array PqsbLockRecord := #[]
  for index in [0:(last + lookAhead).toNat] do
    for level in offeredLevels do
      let script ← derive account index.toUInt32 level
      unless known.any (·.script == script) do
        found := found.push { index := index.toUInt32, level, script }
  let added ← a.modify fun records => do
    let fresh := found.filter fun r => !records.any (·.script == r.script)
    unless records.size + fresh.size ≤ PqsbLockRecord.maximumLocks do throw "This wallet has as many locks as it can keep."
    return (records ++ fresh, fresh.size)
  env.journal "locks.lookedFor" [("added", toString added)]
  return added

/-- `Backend.takeOverLock`. -/
def takeOverLock (a : PqsbApp) (env : Env) (id : String) : IO Unit := do
  let r ← a.change id fun r => do
    unless r.phase == .inherited do throw "That lock does not wait to be taken over."
    return r.takenOver
  env.journal "locks.takenOver" [("id", r.id)]

/-- The fee rate in sat/kvB for a rate in sat/vB, never under the relay floor. -/
def perKvB (rate : Float) : Nat := max 1000 (milliOf rate)

/-- The address of this wallet a move pays, and its script: the one Receive shows now. -/
def destination (w : Wallet) : IO (String × ByteArray) := do
  let address ← runWM (w.address .receive (← w.nextReceiveIndex))
  match AddressDecoder.scriptPubKey address w.network with
  | .ok script => return (address, script)
  | .error e => failText (addressErrorText e)

/-- Seconds a search of `level` takes on average at `rate` tries a second. -/
def typicalSeconds (level : Level) (rate : Option Float) : Option Nat :=
  rate.bind fun rate =>
    if rate ≤ 0 then none else some (Float.pow 2 (level.logTries.toFloat / 100) / rate).ceil.toUInt64.toNat

/-- The move of a lock's coin to this wallet at `feeRate` sat/kvB: the lock must be this device's to spend,
its payment deep enough, and the coin enough for the fee and an output nodes relay. A search interrupted
earlier goes on for the output it was begun for, whatever the rate asked now. -/
def moveAt (a : PqsbApp) (env : Env) (id : String) (feeRate : Nat) : IO LockMove := do
  requireOffered env
  let r ← a.record id
  let w ← needWallet env
  unless r.phase == .funded do
    failText (if r.phase == .inherited then "This lock was paid by a payment this device did not make. Take it over first."
      else "That lock is not one that can be moved out now.")
  let some coin := r.coin? | failText "The lock has not been paid."
  let confirmations := (← tip env).toNat + 1 - coin.height.toNat
  let needed := neededConfirmations w.network
  unless confirmations ≥ needed do
    failText s!"The lock's payment has {confirmations} of the {needed} confirmations it needs before it is moved out."
  let rate ← a.rate.get
  if let some s := r.search then
    let address := (AddressDecoder.address s.outputScript w.network).getD ""
    let fee := coin.amount - s.outputValue
    return { id, destination := address, amount := coin.amount.toInt, fee := fee.toInt, receives := s.outputValue.toInt,
             feeRateMilli := (fee.toInt.toNat * 1000) / Pqsb.maxVsize r.level s.outputScript.size, level := r.level.bits,
             typicalSeconds := typicalSeconds r.level rate, resumes := true }
  let (address, script) ← destination w
  let template ← match r.template script feeRate with
    | .ok t => pure t
    | .error e => failText e
  return { id, destination := address, amount := coin.amount.toInt, fee := (coin.amount - template.output.value).toInt,
           receives := template.output.value.toInt, feeRateMilli := feeRate, level := r.level.bits,
           typicalSeconds := typicalSeconds r.level rate }

/-- `Backend.previewLockMove`. -/
def previewLockMove (a : PqsbApp) (env : Env) (id : String) (priority : Nat) (overrideMilli : Option Nat) : IO LockMove := do
  requireOffered env
  if let some o := overrideMilli then
    unless FeePolicy.acceptsRate (rateOfMilli o) do
      failText (CoinSelectionError.invalidFeeRate (rateOfMilli o)).description
    unless o ≥ 1000 do
      failText "The fee rate is below what nodes relay."
  a.moveAt env id (perKvB (← resolveRate env priority overrideMilli))

/-- What a spend must still pass before it is kept, beyond `Pqsb.sign`'s own check: an output nodes relay
and a fee at their floor or above, for the transaction's real size. -/
def relayable (signed : Transaction) (amount : Int64) : Except String Unit := do
  let some output := signed.outputs[0]? | throw "The spend has no output."
  unless output.value.toInt ≥ CoinSelection.dustThreshold output.scriptPubKey do throw "The spend's output is below what nodes relay."
  unless (amount - output.value).toInt ≥ (TransactionBuilder.vsize signed : Int) do throw "The spend's fee is below what nodes relay."

/-- The end of a search that found its spend: signed, checked, written, and then announced. Each step is
taken only when the one before it held. -/
def finish (a : PqsbApp) (env : Env) (job : LockJob) (secrets : Pqsb.Secrets) (template : Pqsb.Template)
    (sequence locktime : UInt32) : IO Unit := do
  let signed ← match Pqsb.sign secrets template sequence locktime with
    | .ok signed => pure signed
    | .error failure => job.ended.set (some s!"The spend found did not pass its check and was not kept: {failure.describe}"); return
  if let .error why := relayable signed template.amount then
    job.ended.set (some s!"{why} Nothing was kept or announced.")
    return
  let raw := signed.serialized true
  -- written before it is announced: from here on these bytes are the lock's spend
  match ← (do
      Faults.check "locks.save"
      a.change job.id fun r => match r.signedWith raw with
        | some next => pure next
        | none => throw "The lock is not one a spend can be kept for now.").toBaseIO with
  | .error e =>
    job.ended.set (some s!"The spend could not be saved, so it was not announced and nothing of the lock was shown: {e}")
    env.journal "locks.saveFailed" [("id", job.id), ("error", toString e)]
    return
  | .ok _ => pure ()
  env.journal "locks.signed" [("id", job.id), ("txid", Winnow.displayHex signed.txid), ("vsize", toString (TransactionBuilder.vsize signed))]
  -- a spend that cannot be announced now is announced before the next pass (`announcePending`)
  let some stack := (← env.get).stack | a.announced.set false
  let fee := template.amount - template.output.value
  let rate := fee.toInt.toNat.toFloat / (TransactionBuilder.vsize signed).toFloat
  match ← (runNet (stack.broadcaster.broadcast raw (some rate))).toBaseIO with
  | .ok _ => env.journal "locks.announced" [("id", job.id), ("txid", Winnow.displayHex signed.txid)]
  | .error e =>
    a.announced.set false
    env.journal "locks.announceFailed" [("id", job.id), ("error", toString e)]

/-- A search's thread: the search, and what its end means. While it runs, its place is written down every
few seconds, so that a search the app's end interrupts is taken up near where it was. -/
def run (a : PqsbApp) (env : Env) (job : LockJob) (secrets : Pqsb.Secrets) (lock : Pqsb.Lock) (template : Pqsb.Template) : IO Unit := do
  let keeper ← IO.asTask do
    repeat
      for _ in [0:25] do
        if ← job.done.get then return
        IO.sleep 200
      let p := (← job.shared.get).progress
      discard <| (a.change job.id fun r => pure (r.progressed p.cursor (job.triedBefore + p.tried))).toBaseIO
  try
    match ← Pqsb.Search.searchWith (Pqsb.Search.Task.make secrets lock template) job.shared (← a.threadCount) job.stop with
    | .found sequence locktime =>
      a.finish env job secrets template sequence locktime
      if (← job.ended.get).isSome then
        let p := (← job.shared.get).progress
        discard <| (a.change job.id fun r => pure (r.progressed p.cursor (job.triedBefore + p.tried))).toBaseIO
    | .stopped cursor =>
      let p := (← job.shared.get).progress
      discard <| (a.change job.id fun r => pure (r.progressed cursor (job.triedBefore + p.tried))).toBaseIO
    | .nothing => job.ended.set (some "The search went through every transaction there is and found no spend.")
  catch e => job.ended.set (some s!"The search stopped: {e}")
  finally
    job.done.set true
    discard <| IO.wait keeper

/-- `Backend.startLockMove`, after device authentication. -/
def startLockMove (a : PqsbApp) (env : Env) (move : LockMove) : IO Unit := do
  requireOffered env
  if (← a.jobs.get).any (fun job => job.id == move.id) then
    -- a search that ended is cleared away; one that runs is the search asked for
    let running ← (← a.jobs.get).filterM fun job => do return job.id == move.id && !(← job.done.get)
    unless running.isEmpty do return
    a.jobs.modify (·.filter (·.id != move.id))
  let r ← a.record move.id
  let w ← needWallet env
  let preview ← a.moveAt env move.id move.feeRateMilli
  -- what is searched for is what was reviewed
  unless preview.destination == move.destination && preview.fee == move.fee && preview.receives == move.receives do
    failWith .sendReviewChanged
  let some script := (AddressDecoder.scriptPubKey move.destination w.network).toOption | failWith .sendReviewChanged
  let (secrets, lock) ← secretsOf env r
  let search : PqsbLock.Search := match r.search with
    | some s => s
    | none => { outputScript := script, outputValue := Int64.ofInt move.receives }
  let r ← a.change move.id fun r => match r.searching search with
    | some next => pure next
    | none => throw "That lock is not one that can be moved out now."
  let some template := r.searchTemplate? | failText "The lock has not been paid."
  -- the address is not shown by Receive again
  if r.search.map (·.cursor) == some 0 then
    let c ← env.get
    discard <| (env.walletWrite c.walletSerial "locks.move" w.freshReceiveAddress).toBaseIO
  let job : LockJob := {
    id := move.id, stop := ← IO.CancelToken.new, triedBefore := search.tried
    shared := ← IO.mkRef { next := search.cursor }, ended := ← IO.mkRef none, done := ← IO.mkRef false }
  a.jobs.modify (·.push job)
  env.journal "locks.searching" [("id", move.id), ("level", toString r.level.bits), ("fromChunk", toString search.cursor),
    ("threads", toString (← a.threadCount))]
  discard <| IO.asTask (prio := .dedicated) (a.run env job secrets lock template)

/-- Stop the running search job for `id` (if any) and wait for its threads to finish and write their checkpoint. -/
private def stopLockJob (a : PqsbApp) (id : String) : IO Unit := do
  for job in ← a.jobs.get do
    if job.id == id then
      job.stop.set
      for _ in [0:600] do
        if ← job.done.get then break
        IO.sleep 50
  a.jobs.modify (·.filter (·.id != id))

/-- `Backend.cancelLockMove`: the search stops, and the lock forgets it. -/
def cancelLockMove (a : PqsbApp) (env : Env) (id : String) : IO Unit := do
  a.stopLockJob id
  let r ← a.change id fun r => pure r.searchDropped
  env.journal "locks.searchCancelled" [("id", r.id)]

/-- `Backend.pauseLockMove`: stops a running search without dropping its progress, keeping its checkpoint on disk. -/
def pauseLockMove (a : PqsbApp) (env : Env) (id : String) : IO Unit := do
  a.stopLockJob id
  env.journal "locks.searchPaused" [("id", id)]

/-- `Backend.announceLock`: the signed spend, as it is, to the broadcaster again (plus any pending CPFP child). -/
def announceLock (a : PqsbApp) (env : Env) (id : String) : IO Unit := do
  let r ← a.record id
  let some raw := r.signedTx | failText "That lock has no signed spend."
  unless r.phase == .signed do failText "That lock's spend needs no announcing."
  let some stack := (← env.get).stack | failText "Winnow is not connected to the network."
  let txid ← runNet (stack.broadcaster.broadcast raw none)
  env.journal "locks.announced" [("id", r.id), ("txid", Winnow.displayHex txid)]
  if let some (childTx, childRate) ← pendingChildFor stack.broadcaster txid then
    discard <| runNet (stack.broadcaster.broadcast (childTx.serialized true) childRate)

/-- Shared validation for a signed, unconfirmed lock spend eligible for CPFP bumping. -/
private def signedSpendDetails (a : PqsbApp) (env : Env) (id : String) :
    IO (PqsbLockRecord × Wallet × Transaction × Transaction.Output × Int × Nat) := do
  requireOffered env
  let r ← a.record id
  unless r.phase == .signed do failText "Only a signed, unconfirmed lock spend can be bumped."
  let some coin := r.coin? | failText "The lock has not been paid."
  let some parentRaw := r.signedTx | failText "That lock has no signed spend."
  let .ok parentTx := Transaction.decode parentRaw | failText "The signed spend could not be decoded."
  let some parentOut := parentTx.outputs[0]? | failText "The signed spend has no output."
  let w ← needWallet env
  let parentFee := (coin.amount - parentOut.value).toInt
  let parentVsize := TransactionBuilder.vsize parentTx
  return (r, w, parentTx, parentOut, parentFee, parentVsize)

/-- Looks up the wallet key metadata for `scriptPubKey` so a CPFP child can spend it. -/
private def childCoinKey (w : Wallet) (scriptPubKey : ByteArray) : IO CoinKey := do
  let map ← runWM (w.watchMap (← w.state))
  let some ck := map[scriptPubKey]? | failText "The signed spend's output is not owned by this wallet."
  return ck

/-- `Backend.previewLockBump`: computes a 1-input CPFP child transaction spending the unconfirmed signed
lock spend's output back to this wallet at a combined package rate of `milli` thousandths of sat/vB. -/
def previewLockBump (a : PqsbApp) (env : Env) (id : String) (milli : Nat) : IO LockBump := do
  let (_, w, parentTx, parentOut, parentFee, parentVsize) ← a.signedSpendDetails env id
  discard <| childCoinKey w parentOut.scriptPubKey
  let rate := rateOfMilli milli
  unless rate.isFinite && rate > 0 && rate ≤ 10_000 do
    failText (FeeBumpError.invalidFeeRate rate).description
  requireRelayFloors env rate
  let parentTxid := parentTx.txid
  let prevChild ← match (← env.get).stack with
    | some s => pendingChildFor s.broadcaster parentTxid
    | none => pure none
  let (currentVsize, currentFee, prevChildFee, prevChildRate) := match prevChild with
    | some (prevTx, _) =>
      let prevVsize := TransactionBuilder.vsize prevTx
      let prevOutVal := (prevTx.outputs[0]?.map (·.value)).getD 0
      let pFee := (parentOut.value - prevOutVal).toInt
      let pRate := if prevVsize > 0 then Float.ofInt pFee / prevVsize.toFloat else 0
      (parentVsize + prevVsize, parentFee + pFee, pFee, pRate)
    | none => (parentVsize, parentFee, (0 : Int), (0 : Float))
  let currentRate := if currentVsize > 0 then Float.ofInt currentFee / currentVsize.toFloat else 0
  unless rate > currentRate do
    failText (FeeBumpError.feeRateNotHigher currentRate rate).description
  let (destAddress, destScript) ← destination w
  let childVsize := (TransactionBuilder.signedVSize 1 #[{ value := 0, scriptPubKey := destScript }]).toNat
  let packageVsize := parentVsize + childVsize
  let targetPackageFee : Int := ((packageVsize * milli + 999) / 1000 : Nat)
  let minChildOwnFee : Int := ((childVsize * max 1000 milli + 999) / 1000 : Nat)
  let incrementalBumpFee : Int :=
    if prevChild.isSome then prevChildFee + ((childVsize * 1000 + 999) / 1000 : Nat) else 0
  let mut childFee := max (max (targetPackageFee - parentFee) minChildOwnFee) incrementalBumpFee
  if prevChild.isSome && childVsize > 0 && Float.ofInt childFee / childVsize.toFloat ≤ prevChildRate then
    childFee := childFee + 1
  let packageFee := parentFee + childFee
  let packageRateMilli := if packageVsize > 0 then (packageFee.toNat * 1000) / packageVsize else 0
  let receives := parentOut.value.toInt - childFee
  let dust := CoinSelection.dustThreshold destScript
  unless receives ≥ dust do
    failText s!"The lock's output ({satsText parentOut.value.toInt}) cannot pay a {satsText childFee} child fee and leave at least {satsText dust}."
  return {
    id, parentTxid := Winnow.displayHex parentTxid, parentVsize, parentFee, childVsize, childFee,
    packageFee, packageRateMilli, destination := destAddress, receives, replacesChild := prevChild.isSome }

/-- `Backend.bumpLockFee`: after device authentication, signs and broadcasts the reviewed CPFP child
transaction without ever modifying or re-signing the lock spend itself. -/
def bumpLockFee (a : PqsbApp) (env : Env) (bump : LockBump) : IO String := exclusively env do
  let (r, w, parentTx, parentOut, parentFee, parentVsize) ← a.signedSpendDetails env bump.id
  let some stack := (← env.get).stack | failWith .noStack
  let parentTxid := parentTx.txid
  unless Winnow.displayHex parentTxid == bump.parentTxid &&
      bump.parentVsize == parentVsize && bump.parentFee == parentFee &&
      bump.receives == parentOut.value.toInt - bump.childFee &&
      bump.packageFee == parentFee + bump.childFee do
    failWith .sendReviewChanged
  let some destScript := (AddressDecoder.scriptPubKey bump.destination w.network).toOption | failWith .sendReviewChanged
  let expectedChildVsize := (TransactionBuilder.signedVSize 1 #[{ value := 0, scriptPubKey := destScript }]).toNat
  unless bump.childVsize == expectedChildVsize && bump.childFee ≥ (expectedChildVsize : Int) &&
      bump.receives ≥ CoinSelection.dustThreshold destScript do
    failWith .sendReviewChanged
  let prevChild ← pendingChildFor stack.broadcaster parentTxid
  unless bump.replacesChild == prevChild.isSome do failWith .sendReviewChanged
  if let some (prevTx, _) := prevChild then
    let prevVsize := TransactionBuilder.vsize prevTx
    let prevOutVal := (prevTx.outputs[0]?.map (·.value)).getD 0
    let prevChildFee := (parentOut.value - prevOutVal).toInt
    let prevChildRate := if prevVsize > 0 then Float.ofInt prevChildFee / prevVsize.toFloat else 0
    unless bump.childFee ≥ prevChildFee + ((expectedChildVsize * 1000 + 999) / 1000 : Nat) &&
        Float.ofInt bump.childFee / expectedChildVsize.toFloat > prevChildRate do
      failWith .sendReviewChanged
  let ck ← childCoinKey w parentOut.scriptPubKey
  let childRate := Float.ofInt bump.childFee / expectedChildVsize.toFloat
  requireRelayFloors env childRate
  let parentUtxo : WalletUTXO := {
    txid := parentTxid, vout := 0, amount := parentOut.value, scriptPubKey := parentOut.scriptPubKey,
    chain := ck.chain, index := ck.index, height := 0, card := ck.card }
  let tipHeight ← stack.chain.height
  let childOutput : Payment := { amount := Int64.ofInt bump.receives, scriptPubKey := destScript }
  let unsigned ← match TransactionBuilder.build #[parentUtxo.outpoint] #[childOutput] none
      (sequence := TransactionBuilder.defaultSequence) (locktime := tipHeight) with
    | .ok t => pure t
    | .error e => failText s!"The child transaction could not be built ({e.name})."
  let (_, signedChild) ← runWM (w.sign unsigned #[parentUtxo] none none)
  match Wallet.checkStandardSize signedChild with
  | .ok () => pure ()
  | .error e => failText e.description
  unless signedChild.inputs.size == 1 && signedChild.inputs[0]!.previousOutput == parentUtxo.outpoint &&
      signedChild.outputs == #[{ value := childOutput.amount, scriptPubKey := childOutput.scriptPubKey }] do
    failWith .sendReviewChanged
  let c ← env.get
  discard <| (env.walletWrite c.walletSerial "locks.bumpReceive" w.freshReceiveAddress).toBaseIO
  -- Ensure the signed parent spend is queued for relay alongside the child, then broadcast the child.
  if (← stack.broadcaster.rawTransaction parentTxid).isNone then
    if let some parentRaw := r.signedTx then
      let parentRate := if parentVsize > 0 then some (Float.ofInt parentFee / parentVsize.toFloat) else none
      discard <| (runNet (stack.broadcaster.broadcast parentRaw parentRate)).toBaseIO
  let childRaw := signedChild.serialized true
  let exactRate := Float.ofInt bump.childFee / (TransactionBuilder.vsize signedChild).toFloat
  let childTxid ← runNet (stack.broadcaster.broadcast childRaw (some exactRate))
  if let some (prevTx, _) := prevChild then
    if prevTx.txid != childTxid then
      runNet (stack.broadcaster.cancel prevTx.txid)
  env.journal "locks.childBumped"
    [("id", r.id), ("parentTxid", bump.parentTxid), ("childTxid", Winnow.displayHex childTxid),
     ("packageFee", toString bump.packageFee)]
  return Winnow.displayHex childTxid

/-- The rate, measured once, on a thread of its own: a third of a second on every thread a search uses. -/
def measure (a : PqsbApp) : IO Unit := do
  if (← a.rate.get).isSome then return
  if ← a.measuring.modifyGet fun busy => (busy, true) then return
  discard <| IO.asTask (prio := .dedicated) do
    try a.rate.set (some (← Pqsb.Search.calibrate (← a.threadCount) 350))
    finally a.measuring.set false

/-- A lock as the screens show it. -/
def info (a : PqsbApp) (network : Tx.BitcoinNetwork) (tip : UInt32) (outputScript : ByteArray) (behind : Bool)
    (broadcaster : Option Winnow.IO.TxBroadcaster) (r : PqsbLockRecord) : IO LockInfo := do
  let job := (← a.jobs.get).find? (·.id == r.id)
  let running ← match job with
    | some job => do pure !(← job.done.get)
    | none => pure false
  let failure ← match job with
    | some job => job.ended.get
    | none => pure none
  let tried ← match job with
    | some job => do pure (job.triedBefore + (← job.shared.get).progress.tried)
    | none => pure ((r.search.map (·.tried)).getD 0)
  let phase : LockPhase := match r.phase with
    | .checking => .checking | .fresh => .fresh | .inherited => .inherited | .signed => .signed
    | .spent => .spent | .spentElsewhere => .spentElsewhere
    | .funded => if running then .searching else .funded
  let coin := r.coin?
  let decodedSigned := r.signedTx.bind fun raw => (Transaction.decode raw).toOption
  let parentVsize := (decodedSigned.map TransactionBuilder.vsize).getD 0
  let parentFee : Int := match coin, decodedSigned.bind (·.outputs[0]?) with
    | some c, some o => (c.amount - o.value).toInt
    | _, _ => 0
  let child ← match r.phase == .signed, broadcaster, decodedSigned with
    | true, some b, some tx => pendingChildFor b tx.txid
    | _, _, _ => pure none
  let (effectiveRateMilli, childTxid, childReceives) := match child, decodedSigned.bind (·.outputs[0]?) with
    | some (childTx, _), some parentOut =>
      let childVsize := TransactionBuilder.vsize childTx
      let childOutVal : Int64 := match childTx.outputs[0]? with | some o => o.value | none => 0
      let childFee := (parentOut.value - childOutVal).toInt
      let pkgVsize := parentVsize + childVsize
      let pkgFee := parentFee + childFee
      let rateMilli := if pkgVsize > 0 then (pkgFee.toNat * 1000) / pkgVsize else 0
      (rateMilli, some (Winnow.displayHex childTx.txid), some childOutVal.toInt)
    | _, _ =>
      let rateMilli := if parentVsize > 0 then (parentFee.toNat * 1000) / parentVsize else 0
      (rateMilli, none, none)
  -- what the last look said; before any has, a wallet with blocks left to scan is what a new lock waits for
  let note := (← a.checkNote.get) <|> (if behind then some waitingForSyncText else none)
  return ({
    id := r.id, level := r.level.bits, phase
    address := if r.phase == PqsbLock.Phase.checking then "" else (AddressDecoder.address r.scriptPubKey network).getD ""
    checkNote := if r.phase == PqsbLock.Phase.checking then note.getD "" else ""
    amount := (coin.map (·.amount.toInt)).getD 0
    confirmations := match coin with
      | some coin => if tip ≥ coin.height then (tip - coin.height).toNat + 1 else 0
      | none => 0
    neededConfirmations := neededConfirmations network
    laterPayments := r.deposits.size - 1
    minimumAmount := (PqsbLockRecord.minimumDeposit r.level outputScript cushionRate).toInt
    tried, interrupted := r.phase == PqsbLock.Phase.funded && !running && r.search.isSome, failure
    spendTxid := ((r.spendTxid <|> r.signedTxid?).map Winnow.displayHex).getD ""
    receives := match r.search, decodedSigned with
      | _, some tx => match tx.outputs[0]? with | some o => o.value.toInt | none => 0
      | some s, none => s.outputValue.toInt
      | none, none => 0
    parentFee, parentVsize, effectiveRateMilli, childTxid, childReceives } : LockInfo)

/-- `Backend.locksOverview`: the locks the person made or that were found paid, the levels, and the rate. -/
def overview (a : PqsbApp) (env : Env) : IO LocksOverview := do
  let c ← env.get
  let (some n, some w) := (c.network, c.wallet) | return {}
  unless n.offersLocks do return {}
  unless ← a.ready do return { available := true }
  let store ← a.read
  -- a wallet with a lock is told what its search takes without being asked
  unless store.records.isEmpty do a.measure
  let rate ← a.rate.get
  let height ← tip env
  let outputScript := addressSizedScript
  let shown := store.records.filter fun r => r.offered || !r.deposits.isEmpty
  let behind := (← w.state).nextScanHeight != height + 1
  let broadcaster := c.stack.map (·.broadcaster)
  let locks ← shown.toList.mapM (a.info w.network height outputScript behind broadcaster)
  return {
    available := true, locks, notice := store.notice
    levels := offeredLevels.map fun level =>
      { bits := level.bits, logTries := level.logTries, typicalSeconds := typicalSeconds level rate }
    rate := rate.map (·.toUInt64.toNat) }

/-- A payment the wallet is about to review, when it pays a lock of its own: only a lock that is fresh and
was never paid is paid, and with no less than moving it out again will cost. -/
def guardSend (a : PqsbApp) (env : Env) (inputs : SendInputs) : IO (Option PqsbLockRecord) := do
  unless ← a.ready do return none
  let some w := (← env.get).wallet | return none
  let destination ← match inputs.personID with
    | some id =>
      match ← (env.hooks.personPayment id).toBaseIO with
      | .ok (address, _, _) => pure address
      | .error _ => return none
    | none => pure inputs.destination.trimAscii.toString
  let some script := (AddressDecoder.scriptPubKey destination w.network).toOption | return none
  let some r := (← a.read).records.find? (·.scriptPubKey == script) | return none
  unless r.phase == .fresh && r.offered && r.expectedDeposit.isNone && r.deposits.isEmpty do
    failText "That address is a quantum-safe lock of this wallet that was already paid, or is not ready to be. A lock is paid once."
  return some r

/-- The lock fields of `Backend` over the core and the lock file. -/
def install (a : PqsbApp) (env : Env) (base : Backend) : Backend :=
  { base with
    locksOverview := a.overview env
    measureLockSearch := a.measure
    createLock := a.createLock env
    findLocks := a.findLocks env
    takeOverLock := a.takeOverLock env
    previewLockMove := a.previewLockMove env
    startLockMove := a.startLockMove env
    cancelLockMove := a.cancelLockMove env
    pauseLockMove := a.pauseLockMove env
    announceLock := a.announceLock env
    previewLockBump := a.previewLockBump env
    bumpLockFee := a.bumpLockFee env
    previewSend := fun inputs => do
      let lock ← a.guardSend env inputs
      let preview ← base.previewSend inputs
      if let some r := lock then
        let least := PqsbLockRecord.minimumDeposit r.level addressSizedScript cushionRate
        unless (preview.amount : Int) ≥ least.toInt do
          failText s!"A quantum-safe lock of level {r.level.bits} should be paid at least {satsText least.toInt}: less could cost more to move out than it holds."
      return preview
    sendPayment := fun inputs p => do
      let lock ← a.guardSend env inputs
      let sent ← base.sendPayment inputs p
      if let some r := lock then
        -- the payment this device made is the one it will know the lock's coin by
        match Wire.dataOfHex? sent.txid with
        | some txid =>
          discard <| (a.change r.id fun r => pure (r.expecting (ByteArray.reverse txid))).toBaseIO
          env.journal "locks.paid" [("id", r.id), ("txid", sent.txid)]
        | none => pure ()
      return sent
    bumpFee := fun txid p => do
      let replacement ← base.bumpFee txid p
      -- a lock's deposit with its fee raised is still the payment this device made
      if ← a.ready then
        match Wire.dataOfHex? txid, Wire.dataOfHex? replacement with
        | some old, some new =>
          discard <| (a.modify fun records =>
            pure (records.map (·.replaced (ByteArray.reverse old) (ByteArray.reverse new)), ())).toBaseIO
        | _, _ => pure ()
      return replacement
    deleteWallet := do
      -- the lock file stays when a lock in it still holds a coin or a spend no block has: it holds no
      -- secret, and the wallet restored here again finds its locks as they were
      let mut file : Option System.FilePath := none
      if ← a.ready then
        let s ← a.read
        if s.records.all (fun r => r.deposits.isEmpty && r.signedTx.isNone || r.phase.rank == PqsbLock.Phase.spent.rank) then
          file := s.path
      a.stopJobs
      base.deleteWallet
      if let some p := file then removeQuietly p }

end PqsbApp
end WinnowApp.Real
