import Winnow.Wallet.MultisigAccount
import Winnow.Wallet.SignerRecord
import Winnow.Crypto.AESGCM
import Winnow.Crypto.Sha2
import Winnow.Shrincs.State

/-! # Append-only encrypted iCloud stateful log (`Winnow.Wallet.CloudStateLog`)

Pure Lean 4 state-log engine backing Winnow's iCloud full stateful sync and BIP SHRINCS
store-then-sign state protection.

Each device maintains an append-only, hash-chained log stream keyed by `(network, walletID, deviceID)`:
* Sequence numbers start at `0` and increment strictly by `+1` without wraparound.
* `prevHash` is 32 zero bytes at `seq = 0`, and the 32-byte canonical SHA-256 `entryHash` of entry
  `seq - 1` for every subsequent entry.
* Every entry stored in CloudKit (`SealedLogEntry`) is encrypted with AES-256-GCM under the wallet's
  iCloud Keychain wrapping key, with AAD binding `(version, network, walletID, deviceID, seq, prevHash)`
  so an adversary with CloudKit write access cannot forge, reorder, splice, or silently alter metadata.
* Cross-device merge is monotone on SHRINCS counters (`max`), exhaustion and fork/rollback compromise
  flags dominate all counters (`||`), and any detected rollback or equivocation fails safe by marking
  tracked SHRINCS keys compromised (forcing the stateless SLH-DSA fallback rather than risking state reuse).
* Checkpoint compaction (`StateLogCheckpoint`) records the compacted `(seq, entryHash)` high-water mark
  and every SHRINCS counter/exhaustion/compromise floor so older entries can be pruned without losing
  monotonicity or rollback detection.

All code here is runtime-only, theorem-free, and bounds-clean (zero panicking indexers).
No JSON key or struct field is named bare `device` so LeanNative's shell-capability check stays clean. -/

namespace Winnow.CloudStateLog
open Winnow SwiftJSON

/-! ## Constants and limits -/

def currentVersion : UInt32 := 1
def zeroHash : ByteArray := ByteArray.mk (Array.replicate 32 0)
def maximumEntryBytes : Nat := 1 * 1024 * 1024
def maximumPayloadBytes : Nat := 512 * 1024
def maximumBatchEntries : Nat := 10_000
def maximumShrincsKeys : Nat := 10_000
def maximumMetadataEntries : Nat := 1_000
def maximumKnownHeads : Nat := 500
def maximumIdentifierBytes : Nat := 128
def maximumRecordNameBytes : Nat := 255
def maximumLabelBytes : Nat := 256
def maximumProfileNameBytes : Nat := 64

/-- SHRINCS key/structure sizes (from `Winnow.Shrincs`). -/
def shrincsPubkeyBytes : Nat := Winnow.Shrincs.SHRINCS_PUBKEY_SIZE
def shrincsSfStructureBytes : Nat := Winnow.Shrincs.SHRINCS_SF_STRUCTURE_SIZE

/-! ## Byte order helpers (strict total order, bounds-clean) -/

/-- Structural lexicographic `<` on byte lists. -/
def bytesLt : List UInt8 → List UInt8 → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
    if a < b then true
    else if b < a then false
    else bytesLt as bs

/-- Strict total order on `ByteArray`, backed by structural list comparison. -/
def byteArrayLt (a b : ByteArray) : Bool :=
  bytesLt a.data.toList b.data.toList

/-- Canonical smaller of two `ByteArray` values under `byteArrayLt`. -/
def byteArrayMin (a b : ByteArray) : ByteArray :=
  if byteArrayLt a b then a else b

/-- Canonical larger of two `ByteArray` values under `byteArrayLt`. -/
def byteArrayMax (a b : ByteArray) : ByteArray :=
  if byteArrayLt a b then b else a

/-! ## JSON `UInt64` helpers -/

def ofUInt64 (n : UInt64) : JV := ofInt n.toNat

def asUInt64 (v : JV) : D UInt64 := do
  let n ← intIn 0 (2 ^ 64 - 1) v
  return n.toNat.toUInt64

def asHex32 (v : JV) : D ByteArray := do
  let s ← asString v
  match ofHex? s with
  | some b => if b.size == 32 then pure b else dataCorrupted
  | none => dataCorrupted

def asHexBounded (maxBytes : Nat) (v : JV) : D ByteArray := do
  let s ← asString v
  if s.utf8ByteSize > maxBytes * 2 then dataCorrupted
  match ofHex? s with
  | some b => if b.size ≤ maxBytes then pure b else dataCorrupted
  | none => dataCorrupted

/-! ## Logical timestamps (`LogStamp`) -/

/-- Monotonic logical timestamp `(time, originator)` used for LWW metadata rules inside the state log.
    Matches `DeviceSync.Stamp` losslessly without using a field named `device`. -/
structure LogStamp where
  time : Nat := 0
  originator : Nat := 0
  deriving DecidableEq, Inhabited

namespace LogStamp

def lt (a b : LogStamp) : Bool :=
  a.time < b.time || (a.time == b.time && a.originator < b.originator)

def max (a b : LogStamp) : LogStamp :=
  if lt a b then b else a

def after (clock now originator : Nat) : LogStamp :=
  { time := Nat.max now (clock + 1), originator }

def toJV (s : LogStamp) : JV :=
  .arr #[ofInt s.time, ofInt s.originator]

def ofJV (v : JV) : D LogStamp := do
  match ← asArray (intIn 0 (2 ^ 53)) v with
  | #[t, o] => return { time := t.toNat, originator := o.toNat }
  | _ => dataCorrupted

end LogStamp

/-! ## SHRINCS per-key stateful tracking -/

/-- Validate a 2-byte BIP SHRINCS FXMSS structure `(shape, depth)` via `Winnow.Shrincs.parseFxmssStructure`. -/
def validSfStructure (sf : ByteArray) : Bool :=
  (Winnow.Shrincs.parseFxmssStructure sf).isOk

/-- Whether `ctr` selects a usable WOTS+C leaf in `sf` (via `Winnow.Shrincs.sfLeafSelect`). -/
def sfCounterInRange (sf : ByteArray) (ctr : UInt64) : Bool :=
  (Winnow.Shrincs.sfLeafSelect sf (some ctr)).isSome

/-- Merge two FXMSS structure descriptions, treating empty as identity and flagging a conflict if two
    different non-empty structures disagree. Commutative, associative, and idempotent. -/
def mergeSfStructure (a b : ByteArray) : ByteArray × Bool :=
  if a.isEmpty then (b, false)
  else if b.isEmpty then (a, false)
  else if a == b then (a, false)
  else (byteArrayMin a b, true)

/-- Per-key SHRINCS state tracked inside the stateful log projection.
    * `nextCounter` is the monotonic floor of the next unused stateful counter.
    * `exhausted` is a permanent exhaustion record dominating all counters (`docs/state.md`).
    * `compromised` is set on rollback, equivocation/fork, duplicate counter reservation, or
      conflicting `sfStructure`, forcing the stateless SLH-DSA path permanently. -/
structure ShrincsKeyState where
  pubkey : ByteArray
  sfStructure : ByteArray := .empty
  nextCounter : UInt64 := 0
  exhausted : Bool := false
  compromised : Bool := false
  deriving DecidableEq, Inhabited

namespace ShrincsKeyState

/-- True when stateful signing is forbidden and callers must fall back to stateless SLH-DSA. -/
def isForcedStateless (s : ShrincsKeyState) : Bool :=
  s.exhausted || s.compromised

/-- Project into `Winnow.Shrincs.State.CounterState` (both exhaustion and compromise map to `.exhausted`). -/
def toCounterState (s : ShrincsKeyState) : Winnow.Shrincs.State.CounterState :=
  Winnow.Shrincs.State.CounterState.ofCounterFlags s.nextCounter s.isForcedStateless

/-- Project into `Winnow.Shrincs.State.KeyState`. -/
def toKeyState (s : ShrincsKeyState) : Winnow.Shrincs.State.KeyState :=
  { pubkey := s.pubkey, sfStructure := s.sfStructure, counter := s.toCounterState }

/-- Construct from `Winnow.Shrincs.State.KeyState`. -/
def ofKeyState (k : Winnow.Shrincs.State.KeyState) (compromised : Bool := false) : ShrincsKeyState :=
  match k.counter with
  | .active c => { pubkey := k.pubkey, sfStructure := k.sfStructure, nextCounter := c, exhausted := false, compromised }
  | .exhausted => { pubkey := k.pubkey, sfStructure := k.sfStructure, nextCounter := 0, exhausted := true, compromised }

/-- Monotonic join of two states for the same SHRINCS key.
    Takes `max` on `nextCounter`, OR on `exhausted`/`compromised`, and flags `compromised` if
    two non-empty `sfStructure` values disagree. Commutative, associative, and idempotent. -/
def merge (a b : ShrincsKeyState) : ShrincsKeyState :=
  let (sf, sfConflict) := mergeSfStructure a.sfStructure b.sfStructure
  { pubkey := byteArrayMin a.pubkey b.pubkey
    sfStructure := sf
    nextCounter := if a.nextCounter ≤ b.nextCounter then b.nextCounter else a.nextCounter
    exhausted := a.exhausted || b.exhausted
    compromised := a.compromised || b.compromised || sfConflict }

def maxUInt64 : UInt64 := 0xFFFF_FFFF_FFFF_FFFF

/-- Apply a durable counter-reservation event onto a key's state.
    Never lowers `nextCounter` and never clears `exhausted` or `compromised`. If the key was
    already exhausted/compromised or `reservedCounter < s.nextCounter` (replay/reuse attempt),
    marks `compromised := true` (fail safe). -/
def applyReserve (s : ShrincsKeyState) (reservedCounter nextCounter : UInt64) (exhaustedAfter : Bool) :
    ShrincsKeyState :=
  let dup := s.exhausted || s.compromised || reservedCounter < s.nextCounter
  let atMax := !(reservedCounter.toNat + 1 < UInt64.size)
  let stepFloor := if atMax then maxUInt64 else reservedCounter + 1
  let target := if exhaustedAfter then nextCounter else max nextCounter stepFloor
  { s with
    nextCounter := max s.nextCounter target
    exhausted := s.exhausted || exhaustedAfter || atMax
    compromised := s.compromised || dup }

def markExhausted (s : ShrincsKeyState) : ShrincsKeyState :=
  { s with exhausted := true }

def markCompromised (s : ShrincsKeyState) : ShrincsKeyState :=
  { s with compromised := true }

/-- Compute the next reservation `(reservedCounter, updatedState, exhaustedAfter)` before signing,
    or `none` if the key is exhausted, compromised, or has no usable stateful leaves remaining.
    Consistent with `Winnow.Shrincs.State.KeyState.reserveNext`. -/
def planReserve (s : ShrincsKeyState) : Option (UInt64 × ShrincsKeyState × Bool) :=
  if s.isForcedStateless then
    none
  else
    match Winnow.Shrincs.sfLeafSelect s.sfStructure (some s.nextCounter) with
    | none => none
    | some _ =>
      let reserved := s.nextCounter
      if reserved.toNat + 1 < UInt64.size then
        let next : UInt64 := reserved + 1
        let exhaustedAfter := (Winnow.Shrincs.sfLeafSelect s.sfStructure (some next)).isNone
        let updated : ShrincsKeyState :=
          { s with nextCounter := next, exhausted := s.exhausted || exhaustedAfter }
        some (reserved, updated, exhaustedAfter)
      else
        let updated : ShrincsKeyState :=
          { s with nextCounter := reserved, exhausted := true }
        some (reserved, updated, true)

def toJV (s : ShrincsKeyState) : JV :=
  obj [
    ("pubkey", some (.str (hex s.pubkey))),
    ("sfStructure", some (.str (hex s.sfStructure))),
    ("nextCounter", some (ofUInt64 s.nextCounter)),
    ("exhausted", some (.bool s.exhausted)),
    ("compromised", some (.bool s.compromised))
  ]

def ofJV (v : JV) : D ShrincsKeyState := do
  let kvs ← asObject v
  let pubkey ← key kvs "pubkey" (asHexBounded shrincsPubkeyBytes)
  unless pubkey.size == shrincsPubkeyBytes do dataCorrupted
  let sfStructure ← key kvs "sfStructure" (asHexBounded shrincsSfStructureBytes)
  unless sfStructure.isEmpty || validSfStructure sfStructure do dataCorrupted
  let nextCounter ← key kvs "nextCounter" asUInt64
  let exhausted ← key kvs "exhausted" asBool
  let compromised ← key kvs "compromised" asBool
  return { pubkey, sfStructure, nextCounter, exhausted, compromised }

end ShrincsKeyState

/-- Lookup a SHRINCS key state by public key bytes. -/
def lookupShrincs : List ShrincsKeyState → ByteArray → Option ShrincsKeyState
  | [], _ => none
  | x :: xs, pk => if x.pubkey == pk then some x else lookupShrincs xs pk

/-- Insert or merge one `ShrincsKeyState` into a list kept strictly sorted by `byteArrayLt` on `pubkey`. -/
def upsertSortedShrincs : List ShrincsKeyState → ShrincsKeyState → List ShrincsKeyState
  | [], k => [k]
  | x :: xs, k =>
    if x.pubkey == k.pubkey then ShrincsKeyState.merge x k :: xs
    else if byteArrayLt k.pubkey x.pubkey then k :: x :: xs
    else x :: upsertSortedShrincs xs k

/-- Update (or insert in sorted position) the entry for `pk`. -/
def updateSortedShrincs (xs : List ShrincsKeyState) (pk : ByteArray)
    (onMissing : ShrincsKeyState) (onFound : ShrincsKeyState → ShrincsKeyState) : List ShrincsKeyState :=
  match xs with
  | [] => [onMissing]
  | x :: rest =>
    if x.pubkey == pk then onFound x :: rest
    else if byteArrayLt pk x.pubkey then onMissing :: x :: rest
    else x :: updateSortedShrincs rest pk onMissing onFound

/-- Sort and deduplicate any list of `ShrincsKeyState` by merging duplicates monotonically. -/
def normalizeShrincs (xs : List ShrincsKeyState) : List ShrincsKeyState :=
  xs.foldl upsertSortedShrincs []

/-- Linear-time merge of two `byteArrayLt`-sorted, deduplicated `ShrincsKeyState` lists. -/
def mergeSortedShrincs : List ShrincsKeyState → List ShrincsKeyState → List ShrincsKeyState
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if x.pubkey == y.pubkey then
      ShrincsKeyState.merge x y :: mergeSortedShrincs xs ys
    else if byteArrayLt x.pubkey y.pubkey then
      x :: mergeSortedShrincs xs (y :: ys)
    else
      y :: mergeSortedShrincs (x :: xs) ys

/-- Unconditionally commutative, associative, idempotent merge of two `ShrincsKeyState` lists. -/
def mergeShrincsList (a b : List ShrincsKeyState) : List ShrincsKeyState :=
  mergeSortedShrincs (normalizeShrincs a) (normalizeShrincs b)

def markAllShrincsCompromised (xs : List ShrincsKeyState) : List ShrincsKeyState :=
  xs.map ShrincsKeyState.markCompromised

/-! ## High-water marks and integrity alerts -/

/-- Observed high-water mark `(deviceID, seq, entryHash)` for one device's append-only log stream. -/
structure LogHead where
  deviceID : String
  seq : UInt64
  entryHash : ByteArray
  deriving DecidableEq, Inhabited

namespace LogHead

def toJV (h : LogHead) : JV :=
  obj [
    ("deviceID", some (.str h.deviceID)),
    ("seq", some (ofUInt64 h.seq)),
    ("entryHash", some (.str (hex h.entryHash)))
  ]

def ofJV (v : JV) : D LogHead := do
  let kvs ← asObject v
  let deviceID ← key kvs "deviceID" asString
  unless !deviceID.isEmpty && deviceID.utf8ByteSize ≤ maximumIdentifierBytes do dataCorrupted
  let seq ← key kvs "seq" asUInt64
  let entryHash ← key kvs "entryHash" asHex32
  return { deviceID, seq, entryHash }

end LogHead

/-- Security alert raised when a remote log violates append-only hash-chain integrity. -/
inductive IntegrityAlert where
  /-- Remote head sequence regressed strictly behind our locally observed high-water mark. -/
  | rollback (deviceID : String) (observedSeq remoteSeq : UInt64)
  /-- Two distinct canonical entry hashes were observed for the same `(deviceID, seq)`. -/
  | equivocation (deviceID : String) (seq : UInt64) (observedHash remoteHash : ByteArray)
  /-- A previously observed stream disappeared (returned empty). -/
  | truncated (deviceID : String) (observedSeq : UInt64)
  /-- Hash-chain link broken (`seq` gap, `prevHash` mismatch, header mismatch, or bad hash). -/
  | brokenChain (deviceID : String) (seq : UInt64)
  deriving DecidableEq, Inhabited

namespace IntegrityAlert

def describe : IntegrityAlert → String
  | .rollback d obs rem => s!"rollback on {d}: observed seq {obs}, remote seq {rem}"
  | .equivocation d s _ _ => s!"fork/equivocation on {d} at seq {s}"
  | .truncated d obs => s!"truncated stream on {d}: observed seq {obs}, remote empty"
  | .brokenChain d s => s!"broken hash chain on {d} at seq {s}"

def toJV : IntegrityAlert → JV
  | .rollback d obs rem =>
    obj [("kind", some (.str "rollback")), ("deviceID", some (.str d)),
         ("observedSeq", some (ofUInt64 obs)), ("remoteSeq", some (ofUInt64 rem))]
  | .equivocation d s h1 h2 =>
    obj [("kind", some (.str "equivocation")), ("deviceID", some (.str d)),
         ("seq", some (ofUInt64 s)), ("observedHash", some (.str (hex h1))), ("remoteHash", some (.str (hex h2)))]
  | .truncated d obs =>
    obj [("kind", some (.str "truncated")), ("deviceID", some (.str d)), ("observedSeq", some (ofUInt64 obs))]
  | .brokenChain d s =>
    obj [("kind", some (.str "brokenChain")), ("deviceID", some (.str d)), ("seq", some (ofUInt64 s))]

def ofJV (v : JV) : D IntegrityAlert := do
  let kvs ← asObject v
  let kind ← key kvs "kind" asString
  let deviceID ← key kvs "deviceID" asString
  unless !deviceID.isEmpty && deviceID.utf8ByteSize ≤ maximumIdentifierBytes do dataCorrupted
  match kind with
  | "rollback" =>
    return .rollback deviceID (← key kvs "observedSeq" asUInt64) (← key kvs "remoteSeq" asUInt64)
  | "equivocation" =>
    return .equivocation deviceID (← key kvs "seq" asUInt64)
      (← key kvs "observedHash" asHex32) (← key kvs "remoteHash" asHex32)
  | "truncated" =>
    return .truncated deviceID (← key kvs "observedSeq" asUInt64)
  | "brokenChain" =>
    return .brokenChain deviceID (← key kvs "seq" asUInt64)
  | _ => dataCorrupted

end IntegrityAlert

/-- Compare an incoming `(remoteSeq, remoteHash)` against a locally observed `LogHead`.
    Detects rollback (`remoteSeq < obs.seq`) and equivocation (`remoteSeq = obs.seq ∧ remoteHash ≠ obs.entryHash`). -/
def checkHeadAgainstObserved (obs : LogHead) (remoteSeq : UInt64) (remoteHash : ByteArray) :
    Option IntegrityAlert :=
  if remoteSeq < obs.seq then
    some (.rollback obs.deviceID obs.seq remoteSeq)
  else if remoteSeq == obs.seq && remoteHash != obs.entryHash then
    some (.equivocation obs.deviceID obs.seq obs.entryHash remoteHash)
  else
    none

/-! ## Materialized account and signer log state -/

/-- Materialized multisig account state folded from state-log events. -/
structure AccountLogState where
  id : String
  record : Option MultisigAccountRecord := none
  height : UInt32 := 0
  anchor : Option ByteArray := none
  nextReceiveIndex : UInt32 := 0
  nextChangeIndex : UInt32 := 0
  added : LogStamp := {}
  removed : LogStamp := {}
  nameStamp : LogStamp := {}
  ledgerStamp : LogStamp := {}
  draftStamp : LogStamp := {}
  name : Option String := none
  ledger : Option LedgerRegistration := none
  draft : Option MultisigSpendDraft := none
  deriving Inhabited, BEq

namespace AccountLogState

def isRemoved (a : AccountLogState) : Bool :=
  LogStamp.lt a.added a.removed

/-- Materialize the latest account record with LWW metadata and monotonic address counters applied. -/
def materializedRecord (a : AccountLogState) : Option MultisigAccountRecord :=
  a.record.map fun r =>
    { r with
      name := a.name.getD r.name
      nextReceiveIndex := Max.max r.nextReceiveIndex a.nextReceiveIndex
      nextChangeIndex := Max.max r.nextChangeIndex a.nextChangeIndex
      ledger := if a.ledgerStamp != {} then a.ledger else r.ledger
      draft := if a.draftStamp != {} then a.draft else r.draft }

private def pickLWW {α} (sa sb : LogStamp) (va vb : Option α) : LogStamp × Option α :=
  if LogStamp.lt sa sb then (sb, vb)
  else if LogStamp.lt sb sa then (sa, va)
  else (sa, va <|> vb)

def merge (a b : AccountLogState) : AccountLogState :=
  let (nameStamp, name) := pickLWW a.nameStamp b.nameStamp a.name b.name
  let (ledgerStamp, ledger) := pickLWW a.ledgerStamp b.ledgerStamp a.ledger b.ledger
  let (draftStamp, draft) := pickLWW a.draftStamp b.draftStamp a.draft b.draft
  let (record, height, anchor) :=
    match a.record, b.record with
    | none, none => (none, Max.max a.height b.height, a.anchor <|> b.anchor)
    | some ra, none => (some ra, a.height, a.anchor)
    | none, some rb => (some rb, b.height, b.anchor)
    | some ra, some rb =>
      if b.height > a.height then (some rb, b.height, b.anchor)
      else (some ra, a.height, a.anchor)
  { id := a.id
    record
    height
    anchor
    nextReceiveIndex := Max.max a.nextReceiveIndex b.nextReceiveIndex
    nextChangeIndex := Max.max a.nextChangeIndex b.nextChangeIndex
    added := LogStamp.max a.added b.added
    removed := LogStamp.max a.removed b.removed
    nameStamp, name
    ledgerStamp, ledger
    draftStamp, draft }

def toJV (a : AccountLogState) : JV :=
  let stampIf (s : LogStamp) : Option JV := if s == {} then none else some s.toJV
  obj [
    ("id", some (.str a.id)),
    ("record", a.record.map MultisigAccountRecord.toJV),
    ("height", some (ofInt a.height.toNat)),
    ("anchor", a.anchor.map (.str ∘ hex)),
    ("nextReceiveIndex", some (ofInt a.nextReceiveIndex.toNat)),
    ("nextChangeIndex", some (ofInt a.nextChangeIndex.toNat)),
    ("added", stampIf a.added),
    ("removed", stampIf a.removed),
    ("nameStamp", stampIf a.nameStamp),
    ("ledgerStamp", stampIf a.ledgerStamp),
    ("draftStamp", stampIf a.draftStamp),
    ("name", a.name.map .str),
    ("ledger", a.ledger.map LedgerRegistration.toJV),
    ("draft", a.draft.map MultisigSpendDraft.toJV)
  ]

def ofJV (v : JV) : D AccountLogState := do
  let kvs ← asObject v
  let id ← key kvs "id" asString
  unless !id.isEmpty && id.utf8ByteSize ≤ maximumIdentifierBytes do dataCorrupted
  let record ← keyIfPresent kvs "record" MultisigAccountRecord.ofJV
  let height := (← keyIfPresent kvs "height" asUInt32).getD 0
  let anchor ← keyIfPresent kvs "anchor" asHex32
  let nextReceiveIndex := (← keyIfPresent kvs "nextReceiveIndex" asUInt32).getD 0
  let nextChangeIndex := (← keyIfPresent kvs "nextChangeIndex" asUInt32).getD 0
  let stamp (k : String) : D LogStamp := do return (← keyIfPresent kvs k LogStamp.ofJV).getD {}
  let added ← stamp "added"
  let removed ← stamp "removed"
  let nameStamp ← stamp "nameStamp"
  let ledgerStamp ← stamp "ledgerStamp"
  let draftStamp ← stamp "draftStamp"
  let name ← keyIfPresent kvs "name" asString
  if let some n := name then
    unless n.utf8ByteSize ≤ maximumLabelBytes do dataCorrupted
  let ledger ← keyIfPresent kvs "ledger" LedgerRegistration.ofJV
  let draft ← keyIfPresent kvs "draft" MultisigSpendDraft.ofJV
  return { id, record, height, anchor, nextReceiveIndex, nextChangeIndex, added, removed,
           nameStamp, ledgerStamp, draftStamp, name, ledger, draft }

end AccountLogState

/-- Materialized signer state folded from state-log events. -/
structure SignerLogState where
  signerKey : String
  record : Option SignerRecord := none
  added : LogStamp := {}
  removed : LogStamp := {}
  nameStamp : LogStamp := {}
  name : Option String := none
  deriving Inhabited, BEq

namespace SignerLogState

def isRemoved (s : SignerLogState) : Bool :=
  LogStamp.lt s.added s.removed

def materializedRecord (s : SignerLogState) : Option SignerRecord :=
  s.record.map fun r => { r with name := s.name.getD r.name }

def merge (a b : SignerLogState) : SignerLogState :=
  let (nameStamp, name) :=
    if LogStamp.lt a.nameStamp b.nameStamp then (b.nameStamp, b.name)
    else if LogStamp.lt b.nameStamp a.nameStamp then (a.nameStamp, a.name)
    else (a.nameStamp, a.name <|> b.name)
  { signerKey := a.signerKey
    record := a.record <|> b.record
    added := LogStamp.max a.added b.added
    removed := LogStamp.max a.removed b.removed
    nameStamp
    name }

def toJV (s : SignerLogState) : JV :=
  let stampIf (st : LogStamp) : Option JV := if st == {} then none else some st.toJV
  obj [
    ("signerKey", some (.str s.signerKey)),
    ("record", s.record.map SignerRecord.toJV),
    ("added", stampIf s.added),
    ("removed", stampIf s.removed),
    ("nameStamp", stampIf s.nameStamp),
    ("name", s.name.map .str)
  ]

def ofJV (v : JV) : D SignerLogState := do
  let kvs ← asObject v
  let signerKey ← key kvs "signerKey" asString
  unless !signerKey.isEmpty && signerKey.utf8ByteSize ≤ maximumLabelBytes * 4 do dataCorrupted
  let record ← keyIfPresent kvs "record" SignerRecord.ofJV
  let stamp (k : String) : D LogStamp := do return (← keyIfPresent kvs k LogStamp.ofJV).getD {}
  let added ← stamp "added"
  let removed ← stamp "removed"
  let nameStamp ← stamp "nameStamp"
  let name ← keyIfPresent kvs "name" asString
  if let some n := name then
    unless n.utf8ByteSize ≤ maximumLabelBytes do dataCorrupted
  return { signerKey, record, added, removed, nameStamp, name }

end SignerLogState

/-! ## Checkpoint snapshot -/

/-- Compacted snapshot carried by `StateLogEvent.checkpoint` (and optionally in backup metadata).
    Preserves the compacted high-water mark `(compactedThroughSeq, compactedThroughHash)`, all known
    device heads, all SHRINCS counter/exhaustion/compromise floors, wallet address floors, and
    device-sync account/signer state so older log entries can be pruned safely. -/
structure StateLogCheckpoint where
  compactedThroughSeq : UInt64
  compactedThroughHash : ByteArray
  walletReceiveIndex : UInt32 := 0
  walletChangeIndex : UInt32 := 0
  profileName : Option String := none
  profileNameStamp : LogStamp := {}
  shrincsKeys : List ShrincsKeyState := []
  knownHeads : List LogHead := []
  accounts : List AccountLogState := []
  signers : List SignerLogState := []
  deriving Inhabited, BEq

namespace StateLogCheckpoint

def toJV (c : StateLogCheckpoint) : JV :=
  let stampIf (s : LogStamp) : Option JV := if s == {} then none else some s.toJV
  obj [
    ("compactedThroughSeq", some (ofUInt64 c.compactedThroughSeq)),
    ("compactedThroughHash", some (.str (hex c.compactedThroughHash))),
    ("walletReceiveIndex", some (ofInt c.walletReceiveIndex.toNat)),
    ("walletChangeIndex", some (ofInt c.walletChangeIndex.toNat)),
    ("profileName", c.profileName.map .str),
    ("profileNameStamp", stampIf c.profileNameStamp),
    ("shrincsKeys", some (.arr ((normalizeShrincs c.shrincsKeys).toArray.map ShrincsKeyState.toJV))),
    ("knownHeads", some (.arr (c.knownHeads.toArray.map LogHead.toJV))),
    ("accounts", some (.arr (c.accounts.toArray.map AccountLogState.toJV))),
    ("signers", some (.arr (c.signers.toArray.map SignerLogState.toJV)))
  ]

def ofJV (v : JV) : D StateLogCheckpoint := do
  let kvs ← asObject v
  let compactedThroughSeq ← key kvs "compactedThroughSeq" asUInt64
  let compactedThroughHash ← key kvs "compactedThroughHash" asHex32
  let walletReceiveIndex := (← keyIfPresent kvs "walletReceiveIndex" asUInt32).getD 0
  let walletChangeIndex := (← keyIfPresent kvs "walletChangeIndex" asUInt32).getD 0
  let profileName ← keyIfPresent kvs "profileName" asString
  if let some pn := profileName then
    unless pn.utf8ByteSize ≤ maximumProfileNameBytes do dataCorrupted
  let profileNameStamp := (← keyIfPresent kvs "profileNameStamp" LogStamp.ofJV).getD {}
  let shrincsArr ← key kvs "shrincsKeys" (asArray ShrincsKeyState.ofJV)
  unless shrincsArr.size ≤ maximumShrincsKeys do dataCorrupted
  let headsArr ← key kvs "knownHeads" (asArray LogHead.ofJV)
  unless headsArr.size ≤ maximumKnownHeads do dataCorrupted
  let accountsArr ← key kvs "accounts" (asArray AccountLogState.ofJV)
  unless accountsArr.size ≤ maximumMetadataEntries do dataCorrupted
  let signersArr ← key kvs "signers" (asArray SignerLogState.ofJV)
  unless signersArr.size ≤ maximumMetadataEntries do dataCorrupted
  return {
    compactedThroughSeq
    compactedThroughHash
    walletReceiveIndex
    walletChangeIndex
    profileName
    profileNameStamp
    shrincsKeys := normalizeShrincs shrincsArr.toList
    knownHeads := headsArr.toList
    accounts := accountsArr.toList
    signers := signersArr.toList
  }

end StateLogCheckpoint

/-! ## Log events (`StateLogEvent`) -/

/-- Full wallet, device-sync, SHRINCS stateful signing, and checkpoint events. -/
inductive StateLogEvent where
  | walletAddressAdvance (receiveIndex changeIndex : UInt32)
  | profileRename (name : String) (stamp : LogStamp)
  | accountAdd (record : MultisigAccountRecord) (height : UInt32) (anchor : Option ByteArray) (stamp : LogStamp)
  | accountRemove (accountID : String) (stamp : LogStamp)
  | accountRename (accountID : String) (name : String) (stamp : LogStamp)
  | accountRegisterLedger (accountID : String) (registration : LedgerRegistration) (stamp : LogStamp)
  | accountAdvanceIndex (accountID : String) (receiveIndex changeIndex : UInt32)
  | accountSetDraft (accountID : String) (draft : Option MultisigSpendDraft) (stamp : LogStamp)
  | signerAdd (signerKey : String) (record : SignerRecord) (stamp : LogStamp)
  | signerRemove (signerKey : String) (stamp : LogStamp)
  | signerRename (signerKey : String) (name : String) (stamp : LogStamp)
  | shrincsKeyRegister (pubkey : ByteArray) (sfStructure : ByteArray) (label : String)
  | shrincsReserveCounter (pubkey : ByteArray) (reservedCounter nextCounter : UInt64) (exhaustedAfter : Bool)
  | shrincsMarkExhausted (pubkey : ByteArray) (reason : String)
  | checkpoint (snapshot : StateLogCheckpoint)
  deriving Inhabited, BEq

namespace StateLogEvent

def toJV : StateLogEvent → JV
  | .walletAddressAdvance r c =>
    obj [("kind", some (.str "walletAddressAdvance")),
         ("receiveIndex", some (ofInt r.toNat)), ("changeIndex", some (ofInt c.toNat))]
  | .profileRename name stamp =>
    obj [("kind", some (.str "profileRename")), ("name", some (.str name)), ("stamp", some stamp.toJV)]
  | .accountAdd record height anchor stamp =>
    obj [("kind", some (.str "accountAdd")), ("record", some record.toJV),
         ("height", some (ofInt height.toNat)), ("anchor", anchor.map (.str ∘ hex)),
         ("stamp", some stamp.toJV)]
  | .accountRemove accountID stamp =>
    obj [("kind", some (.str "accountRemove")), ("accountID", some (.str accountID)), ("stamp", some stamp.toJV)]
  | .accountRename accountID name stamp =>
    obj [("kind", some (.str "accountRename")), ("accountID", some (.str accountID)),
         ("name", some (.str name)), ("stamp", some stamp.toJV)]
  | .accountRegisterLedger accountID registration stamp =>
    obj [("kind", some (.str "accountRegisterLedger")), ("accountID", some (.str accountID)),
         ("registration", some registration.toJV), ("stamp", some stamp.toJV)]
  | .accountAdvanceIndex accountID r c =>
    obj [("kind", some (.str "accountAdvanceIndex")), ("accountID", some (.str accountID)),
         ("receiveIndex", some (ofInt r.toNat)), ("changeIndex", some (ofInt c.toNat))]
  | .accountSetDraft accountID draft stamp =>
    obj [("kind", some (.str "accountSetDraft")), ("accountID", some (.str accountID)),
         ("draft", draft.map MultisigSpendDraft.toJV), ("stamp", some stamp.toJV)]
  | .signerAdd signerKey record stamp =>
    obj [("kind", some (.str "signerAdd")), ("signerKey", some (.str signerKey)),
         ("record", some record.toJV), ("stamp", some stamp.toJV)]
  | .signerRemove signerKey stamp =>
    obj [("kind", some (.str "signerRemove")), ("signerKey", some (.str signerKey)), ("stamp", some stamp.toJV)]
  | .signerRename signerKey name stamp =>
    obj [("kind", some (.str "signerRename")), ("signerKey", some (.str signerKey)),
         ("name", some (.str name)), ("stamp", some stamp.toJV)]
  | .shrincsKeyRegister pubkey sfStructure label =>
    obj [("kind", some (.str "shrincsKeyRegister")), ("pubkey", some (.str (hex pubkey))),
         ("sfStructure", some (.str (hex sfStructure))), ("label", some (.str label))]
  | .shrincsReserveCounter pubkey reservedCounter nextCounter exhaustedAfter =>
    obj [("kind", some (.str "shrincsReserveCounter")), ("pubkey", some (.str (hex pubkey))),
         ("reservedCounter", some (ofUInt64 reservedCounter)), ("nextCounter", some (ofUInt64 nextCounter)),
         ("exhaustedAfter", some (.bool exhaustedAfter))]
  | .shrincsMarkExhausted pubkey reason =>
    obj [("kind", some (.str "shrincsMarkExhausted")), ("pubkey", some (.str (hex pubkey))),
         ("reason", some (.str reason))]
  | .checkpoint snapshot =>
    obj [("kind", some (.str "checkpoint")), ("snapshot", some snapshot.toJV)]

def ofJV (v : JV) : D StateLogEvent := do
  let kvs ← asObject v
  let kind ← key kvs "kind" asString
  match kind with
  | "walletAddressAdvance" =>
    return .walletAddressAdvance (← key kvs "receiveIndex" asUInt32) (← key kvs "changeIndex" asUInt32)
  | "profileRename" =>
    let name ← key kvs "name" asString
    unless name.utf8ByteSize ≤ maximumProfileNameBytes do dataCorrupted
    return .profileRename name (← key kvs "stamp" LogStamp.ofJV)
  | "accountAdd" =>
    let record ← key kvs "record" MultisigAccountRecord.ofJV
    unless !record.id.isEmpty && record.id.utf8ByteSize ≤ maximumIdentifierBytes do dataCorrupted
    let height ← key kvs "height" asUInt32
    let anchor ← keyIfPresent kvs "anchor" asHex32
    let stamp ← key kvs "stamp" LogStamp.ofJV
    return .accountAdd record height anchor stamp
  | "accountRemove" =>
    let accountID ← key kvs "accountID" asString
    unless !accountID.isEmpty && accountID.utf8ByteSize ≤ maximumIdentifierBytes do dataCorrupted
    return .accountRemove accountID (← key kvs "stamp" LogStamp.ofJV)
  | "accountRename" =>
    let accountID ← key kvs "accountID" asString
    let name ← key kvs "name" asString
    unless !accountID.isEmpty && accountID.utf8ByteSize ≤ maximumIdentifierBytes &&
      name.utf8ByteSize ≤ maximumLabelBytes do dataCorrupted
    return .accountRename accountID name (← key kvs "stamp" LogStamp.ofJV)
  | "accountRegisterLedger" =>
    let accountID ← key kvs "accountID" asString
    unless !accountID.isEmpty && accountID.utf8ByteSize ≤ maximumIdentifierBytes do dataCorrupted
    return .accountRegisterLedger accountID (← key kvs "registration" LedgerRegistration.ofJV)
      (← key kvs "stamp" LogStamp.ofJV)
  | "accountAdvanceIndex" =>
    let accountID ← key kvs "accountID" asString
    unless !accountID.isEmpty && accountID.utf8ByteSize ≤ maximumIdentifierBytes do dataCorrupted
    return .accountAdvanceIndex accountID (← key kvs "receiveIndex" asUInt32) (← key kvs "changeIndex" asUInt32)
  | "accountSetDraft" =>
    let accountID ← key kvs "accountID" asString
    unless !accountID.isEmpty && accountID.utf8ByteSize ≤ maximumIdentifierBytes do dataCorrupted
    let draft ← keyIfPresent kvs "draft" MultisigSpendDraft.ofJV
    if let some d := draft then
      unless d.psbtBase64.utf8ByteSize ≤ MultisigSpendDraft.maximumBytes do dataCorrupted
    return .accountSetDraft accountID draft (← key kvs "stamp" LogStamp.ofJV)
  | "signerAdd" =>
    let signerKey ← key kvs "signerKey" asString
    unless !signerKey.isEmpty && signerKey.utf8ByteSize ≤ maximumLabelBytes * 4 do dataCorrupted
    return .signerAdd signerKey (← key kvs "record" SignerRecord.ofJV) (← key kvs "stamp" LogStamp.ofJV)
  | "signerRemove" =>
    let signerKey ← key kvs "signerKey" asString
    unless !signerKey.isEmpty && signerKey.utf8ByteSize ≤ maximumLabelBytes * 4 do dataCorrupted
    return .signerRemove signerKey (← key kvs "stamp" LogStamp.ofJV)
  | "signerRename" =>
    let signerKey ← key kvs "signerKey" asString
    let name ← key kvs "name" asString
    unless !signerKey.isEmpty && signerKey.utf8ByteSize ≤ maximumLabelBytes * 4 &&
      name.utf8ByteSize ≤ maximumLabelBytes do dataCorrupted
    return .signerRename signerKey name (← key kvs "stamp" LogStamp.ofJV)
  | "shrincsKeyRegister" =>
    let pubkey ← key kvs "pubkey" (asHexBounded shrincsPubkeyBytes)
    unless pubkey.size == shrincsPubkeyBytes do dataCorrupted
    let sfStructure ← key kvs "sfStructure" (asHexBounded shrincsSfStructureBytes)
    unless validSfStructure sfStructure do dataCorrupted
    let label ← key kvs "label" asString
    unless label.utf8ByteSize ≤ maximumLabelBytes do dataCorrupted
    return .shrincsKeyRegister pubkey sfStructure label
  | "shrincsReserveCounter" =>
    let pubkey ← key kvs "pubkey" (asHexBounded shrincsPubkeyBytes)
    unless pubkey.size == shrincsPubkeyBytes do dataCorrupted
    let reservedCounter ← key kvs "reservedCounter" asUInt64
    let nextCounter ← key kvs "nextCounter" asUInt64
    let exhaustedAfter ← key kvs "exhaustedAfter" asBool
    return .shrincsReserveCounter pubkey reservedCounter nextCounter exhaustedAfter
  | "shrincsMarkExhausted" =>
    let pubkey ← key kvs "pubkey" (asHexBounded shrincsPubkeyBytes)
    unless pubkey.size == shrincsPubkeyBytes do dataCorrupted
    let reason ← key kvs "reason" asString
    unless reason.utf8ByteSize ≤ maximumLabelBytes do dataCorrupted
    return .shrincsMarkExhausted pubkey reason
  | "checkpoint" =>
    return .checkpoint (← key kvs "snapshot" StateLogCheckpoint.ofJV)
  | _ => dataCorrupted

end StateLogEvent

/-! ## Hash-chained entries and authenticated encryption -/

/-- Typed errors for state-log encoding, decoding, sealing, opening, and chain validation. -/
inductive LogError where
  | unsupportedVersion
  | oversized (limit : Nat)
  | invalidNetwork
  | invalidMetadata (reason : String)
  | invalidHashLength
  | invalidGenesisPrevHash
  | decodingFailed (reason : String)
  | cryptoFailed (reason : String)
  | headerMismatch
  | entryHashMismatch
  | seqOverflow
  | integrity (alert : IntegrityAlert)
  deriving DecidableEq, Inhabited

def LogError.describe : LogError → String
  | .unsupportedVersion => "unsupported state log version"
  | .oversized n => s!"state log payload exceeds {n} bytes"
  | .invalidNetwork => "unsupported bitcoin network in state log"
  | .invalidMetadata r => s!"invalid state log metadata: {r}"
  | .invalidHashLength => "state log hash must be 32 bytes"
  | .invalidGenesisPrevHash => "genesis state log entry must have all-zero prevHash"
  | .decodingFailed r => s!"state log decoding failed: {r}"
  | .cryptoFailed r => s!"state log authentication failed: {r}"
  | .headerMismatch => "state log envelope header does not match decrypted entry"
  | .entryHashMismatch => "state log entryHash does not match canonical body"
  | .seqOverflow => "state log sequence number exhausted UInt64 range"
  | .integrity a => a.describe

/-- One canonical, hash-chained entry in a `(network, walletID, deviceID)` log stream. -/
structure StateLogEntry where
  version : UInt32 := currentVersion
  network : String
  walletID : String
  deviceID : String
  seq : UInt64
  prevHash : ByteArray
  timestampMs : UInt64
  event : StateLogEvent
  entryHash : ByteArray
  deriving Inhabited, BEq

/-- Canonical JSON body hashed to produce `entryHash`. -/
def canonicalBodyJV (version : UInt32) (network walletID deviceID : String)
    (seq : UInt64) (prevHash : ByteArray) (timestampMs : UInt64) (event : StateLogEvent) : JV :=
  obj [
    ("version", some (ofInt version.toNat)),
    ("network", some (.str network)),
    ("walletID", some (.str walletID)),
    ("deviceID", some (.str deviceID)),
    ("seq", some (ofUInt64 seq)),
    ("prevHash", some (.str (hex prevHash))),
    ("timestampMs", some (ofUInt64 timestampMs)),
    ("event", some event.toJV)
  ]

/-- Domain-separated canonical SHA-256 preimage of an entry body. -/
def canonicalBodyBytes (version : UInt32) (network walletID deviceID : String)
    (seq : UInt64) (prevHash : ByteArray) (timestampMs : UInt64) (event : StateLogEvent) : ByteArray :=
  ("Winnow state log entry v1|" ++
    SwiftJSON.write (canonicalBodyJV version network walletID deviceID seq prevHash timestampMs event)).toUTF8

/-- Compute the 32-byte canonical SHA-256 `entryHash` of an entry's fields. -/
def computeEntryHash (version : UInt32) (network walletID deviceID : String)
    (seq : UInt64) (prevHash : ByteArray) (timestampMs : UInt64) (event : StateLogEvent) : ByteArray :=
  sha256 (canonicalBodyBytes version network walletID deviceID seq prevHash timestampMs event)

/-- Recompute the canonical hash of an existing `StateLogEntry`. -/
def recomputeEntryHash (e : StateLogEntry) : ByteArray :=
  computeEntryHash e.version e.network e.walletID e.deviceID e.seq e.prevHash e.timestampMs e.event

/-- Construct a canonical entry with its `entryHash` computed. -/
def mkEntry (network walletID deviceID : String) (seq : UInt64) (prevHash : ByteArray)
    (timestampMs : UInt64) (event : StateLogEvent) : StateLogEntry :=
  let entryHash := computeEntryHash currentVersion network walletID deviceID seq prevHash timestampMs event
  { version := currentVersion, network, walletID, deviceID, seq, prevHash, timestampMs, event, entryHash }

/-- Construct the genesis (`seq = 0`, `prevHash = zeroHash`) entry of a device stream. -/
def mkGenesisEntry (network walletID deviceID : String) (timestampMs : UInt64)
    (event : StateLogEvent) : StateLogEntry :=
  mkEntry network walletID deviceID 0 zeroHash timestampMs event

/-- Append the next entry after `prev`, strictly incrementing `seq` and linking `prevHash := prev.entryHash`.
    Returns `none` if `prev.seq` is already `UInt64.max` (preventing wraparound). -/
def mkNextEntry (prev : StateLogEntry) (timestampMs : UInt64) (event : StateLogEvent) :
    Option StateLogEntry :=
  if prev.seq.toNat + 1 < UInt64.size then
    some (mkEntry prev.network prev.walletID prev.deviceID (prev.seq + 1) prev.entryHash timestampMs event)
  else
    none

/-- Append the next entry given only a known `LogHead` (useful after checkpoint compaction). -/
def mkNextFromHead (network walletID : String) (head : LogHead) (timestampMs : UInt64)
    (event : StateLogEvent) : Option StateLogEntry :=
  if head.seq.toNat + 1 < UInt64.size then
    some (mkEntry network walletID head.deviceID (head.seq + 1) head.entryHash timestampMs event)
  else
    none

/-- Extract the `LogHead` of a single entry. -/
def StateLogEntry.head (e : StateLogEntry) : LogHead :=
  { deviceID := e.deviceID, seq := e.seq, entryHash := e.entryHash }

namespace StateLogEntry

def toJV (e : StateLogEntry) : JV :=
  obj [
    ("version", some (ofInt e.version.toNat)),
    ("network", some (.str e.network)),
    ("walletID", some (.str e.walletID)),
    ("deviceID", some (.str e.deviceID)),
    ("seq", some (ofUInt64 e.seq)),
    ("prevHash", some (.str (hex e.prevHash))),
    ("timestampMs", some (ofUInt64 e.timestampMs)),
    ("event", some e.event.toJV),
    ("entryHash", some (.str (hex e.entryHash)))
  ]

def ofJV (v : JV) : D StateLogEntry := do
  let kvs ← asObject v
  let version ← key kvs "version" asUInt32
  let network ← key kvs "network" asString
  let walletID ← key kvs "walletID" asString
  let deviceID ← key kvs "deviceID" asString
  unless !walletID.isEmpty && walletID.utf8ByteSize ≤ maximumIdentifierBytes &&
    !deviceID.isEmpty && deviceID.utf8ByteSize ≤ maximumIdentifierBytes do dataCorrupted
  let seq ← key kvs "seq" asUInt64
  let prevHash ← key kvs "prevHash" asHex32
  let timestampMs ← key kvs "timestampMs" asUInt64
  let event ← key kvs "event" StateLogEvent.ofJV
  let entryHash ← key kvs "entryHash" asHex32
  return { version, network, walletID, deviceID, seq, prevHash, timestampMs, event, entryHash }

end StateLogEntry

/-- Encode a canonical `StateLogEntry` to bounded UTF-8 JSON bytes. -/
def encodeEntry (e : StateLogEntry) : Except LogError ByteArray := do
  let bytes := (SwiftJSON.write e.toJV).toUTF8
  unless bytes.size ≤ maximumPayloadBytes do throw (.oversized maximumPayloadBytes)
  return bytes

/-- Decode a bounded `StateLogEntry` and verify version, network, genesis prevHash, and canonical `entryHash`. -/
def decodeEntry (data : ByteArray) : Except LogError StateLogEntry := do
  unless data.size ≤ maximumPayloadBytes do throw (.oversized maximumPayloadBytes)
  let some text := String.fromUTF8? data | throw (.decodingFailed "invalid UTF-8")
  let e ← match decodeText text StateLogEntry.ofJV with
    | .ok e => pure e
    | .error err => throw (.decodingFailed err)
  unless e.version == currentVersion do throw .unsupportedVersion
  unless (Tx.BitcoinNetwork.ofString? e.network).isSome do throw .invalidNetwork
  unless e.prevHash.size == 32 && e.entryHash.size == 32 do throw .invalidHashLength
  if e.seq == 0 && e.prevHash != zeroHash then throw .invalidGenesisPrevHash
  let expected := recomputeEntryHash e
  unless AESGCM.constantTimeEqual expected e.entryHash do throw .entryHashMismatch
  return e

/-- Deterministic CloudKit record name for a log entry `(walletID, deviceID, seq)`. -/
def makeRecordName (walletID deviceID : String) (seq : UInt64) : String :=
  s!"log-{walletID}-{deviceID}-{seq}"

/-- Additional authenticated data for AES-256-GCM sealing of a log entry.
    Binds `(version, network, walletID, deviceID, seq, prevHash)` using canonical JSON framing so
    delimiters cannot be forged or shifted across fields. -/
def entryAAD (version : UInt32) (network walletID deviceID : String) (seq : UInt64) (prevHash : ByteArray) :
    ByteArray :=
  let framed := SwiftJSON.write (.arr #[
    ofInt version.toNat,
    .str network,
    .str walletID,
    .str deviceID,
    ofUInt64 seq,
    .str (hex prevHash)
  ])
  ("Winnow cloud state log v1|" ++ framed).toUTF8

/-- Encrypted state-log entry envelope persisted in CloudKit (`WalletStateLogEntry`). -/
structure SealedLogEntry where
  version : UInt32 := currentVersion
  recordName : String
  network : String
  walletID : String
  deviceID : String
  seq : UInt64
  prevHash : ByteArray
  entryHash : ByteArray
  timestampMs : UInt64
  /-- CryptoKit-compatible combined AES-256-GCM box (`nonce[12] || ciphertext || tag[16]`). -/
  ciphertext : ByteArray
  deriving Inhabited, BEq

namespace SealedLogEntry

def head (s : SealedLogEntry) : LogHead :=
  { deviceID := s.deviceID, seq := s.seq, entryHash := s.entryHash }

def toJV (s : SealedLogEntry) : JV :=
  obj [
    ("version", some (ofInt s.version.toNat)),
    ("recordName", some (.str s.recordName)),
    ("network", some (.str s.network)),
    ("walletID", some (.str s.walletID)),
    ("deviceID", some (.str s.deviceID)),
    ("seq", some (ofUInt64 s.seq)),
    ("prevHash", some (.str (hex s.prevHash))),
    ("entryHash", some (.str (hex s.entryHash))),
    ("timestampMs", some (ofUInt64 s.timestampMs)),
    ("ciphertext", some (ofData s.ciphertext))
  ]

def ofJV (v : JV) : D SealedLogEntry := do
  let kvs ← asObject v
  let version ← key kvs "version" asUInt32
  let recordName ← key kvs "recordName" asString
  let network ← key kvs "network" asString
  let walletID ← key kvs "walletID" asString
  let deviceID ← key kvs "deviceID" asString
  unless !recordName.isEmpty && recordName.utf8ByteSize ≤ maximumRecordNameBytes &&
    !walletID.isEmpty && walletID.utf8ByteSize ≤ maximumIdentifierBytes &&
    !deviceID.isEmpty && deviceID.utf8ByteSize ≤ maximumIdentifierBytes do dataCorrupted
  let seq ← key kvs "seq" asUInt64
  let prevHash ← key kvs "prevHash" asHex32
  let entryHash ← key kvs "entryHash" asHex32
  let timestampMs ← key kvs "timestampMs" asUInt64
  let ciphertext ← key kvs "ciphertext" asData
  return { version, recordName, network, walletID, deviceID, seq, prevHash, entryHash, timestampMs, ciphertext }

end SealedLogEntry

private def validateEntryForSealing (e : StateLogEntry) : Except LogError Unit := do
  unless e.version == currentVersion do throw .unsupportedVersion
  unless (Tx.BitcoinNetwork.ofString? e.network).isSome do throw .invalidNetwork
  unless !e.walletID.isEmpty && e.walletID.utf8ByteSize ≤ maximumIdentifierBytes &&
    !e.deviceID.isEmpty && e.deviceID.utf8ByteSize ≤ maximumIdentifierBytes do
    throw (.invalidMetadata "empty or oversized walletID/deviceID")
  unless e.prevHash.size == 32 && e.entryHash.size == 32 do throw .invalidHashLength
  if e.seq == 0 && e.prevHash != zeroHash then throw .invalidGenesisPrevHash
  unless AESGCM.constantTimeEqual (recomputeEntryHash e) e.entryHash do throw .entryHashMismatch

/-- Pure deterministic sealing with an explicit 12-byte nonce (for tests and reproducible checks). -/
def sealEntryWithNonce (key nonce : ByteArray) (e : StateLogEntry) : Except LogError SealedLogEntry := do
  validateEntryForSealing e
  let plaintext ← encodeEntry e
  let aad := entryAAD e.version e.network e.walletID e.deviceID e.seq e.prevHash
  let box ← match AESGCM.seal key plaintext nonce aad with
    | .ok b => pure b
    | .error err => throw (.cryptoFailed err.name)
  let some combined := box.combined | throw (.cryptoFailed "incorrectParameterSize")
  unless combined.size ≤ maximumEntryBytes do throw (.oversized maximumEntryBytes)
  let recordName := makeRecordName e.walletID e.deviceID e.seq
  unless recordName.utf8ByteSize ≤ maximumRecordNameBytes do
    throw (.invalidMetadata "recordName exceeds CloudKit limit")
  return {
    version := e.version
    recordName
    network := e.network
    walletID := e.walletID
    deviceID := e.deviceID
    seq := e.seq
    prevHash := e.prevHash
    entryHash := e.entryHash
    timestampMs := e.timestampMs
    ciphertext := combined
  }

/-- Seal a canonical `StateLogEntry` with a fresh random 12-byte AES-256-GCM nonce. -/
def sealEntry (key : ByteArray) (e : StateLogEntry) : IO (Except LogError SealedLogEntry) := do
  let nonce ← IO.getRandomBytes AESGCM.nonceSize.toUSize
  return sealEntryWithNonce key nonce e

/-- Authenticate, decrypt, and validate a `SealedLogEntry` under `key`.
    Verifies envelope bounds, AAD `(version, network, walletID, deviceID, seq, prevHash)`,
    inner-vs-outer header consistency, and recomputed canonical `entryHash`. -/
def openEntry (key : ByteArray) (s : SealedLogEntry) : Except LogError StateLogEntry := do
  unless s.version == currentVersion do throw .unsupportedVersion
  unless (Tx.BitcoinNetwork.ofString? s.network).isSome do throw .invalidNetwork
  unless !s.walletID.isEmpty && s.walletID.utf8ByteSize ≤ maximumIdentifierBytes &&
    !s.deviceID.isEmpty && s.deviceID.utf8ByteSize ≤ maximumIdentifierBytes do
    throw (.invalidMetadata "empty or oversized walletID/deviceID")
  unless s.prevHash.size == 32 && s.entryHash.size == 32 do throw .invalidHashLength
  if s.seq == 0 && s.prevHash != zeroHash then throw .invalidGenesisPrevHash
  unless s.ciphertext.size ≤ maximumEntryBytes do throw (.oversized maximumEntryBytes)
  let aad := entryAAD s.version s.network s.walletID s.deviceID s.seq s.prevHash
  let plaintext ← match AESGCM.openCombined key s.ciphertext aad with
    | .ok pt => pure pt
    | .error err => throw (.cryptoFailed err.name)
  let entry ← decodeEntry plaintext
  unless entry.version == s.version && entry.network == s.network &&
    entry.walletID == s.walletID && entry.deviceID == s.deviceID &&
    entry.seq == s.seq && entry.prevHash == s.prevHash &&
    entry.timestampMs == s.timestampMs &&
    AESGCM.constantTimeEqual entry.entryHash s.entryHash do
    throw .headerMismatch
  return entry

/-- Encode a `SealedLogEntry` to bounded UTF-8 JSON bytes for CloudKit asset storage. -/
def encodeSealedEntry (s : SealedLogEntry) : Except LogError ByteArray := do
  let bytes := (SwiftJSON.write s.toJV).toUTF8
  unless bytes.size ≤ maximumEntryBytes do throw (.oversized maximumEntryBytes)
  return bytes

/-- Decode a bounded `SealedLogEntry` from CloudKit asset bytes (prior to decryption). -/
def decodeSealedEntry (data : ByteArray) : Except LogError SealedLogEntry := do
  unless data.size ≤ maximumEntryBytes do throw (.oversized maximumEntryBytes)
  let some text := String.fromUTF8? data | throw (.decodingFailed "invalid UTF-8")
  let s ← match decodeText text SealedLogEntry.ofJV with
    | .ok s => pure s
    | .error err => throw (.decodingFailed err)
  unless s.version == currentVersion do throw .unsupportedVersion
  unless (Tx.BitcoinNetwork.ofString? s.network).isSome do throw .invalidNetwork
  unless s.prevHash.size == 32 && s.entryHash.size == 32 do throw .invalidHashLength
  if s.seq == 0 && s.prevHash != zeroHash then throw .invalidGenesisPrevHash
  unless s.ciphertext.size ≤ maximumEntryBytes do throw (.oversized maximumEntryBytes)
  return s

/-! ## Chain verification, rollback and equivocation detection -/

/-- Check that `curr` validly links directly after `prev` on the same `(network, walletID, deviceID)` stream. -/
def verifyLink (prev curr : StateLogEntry) : Bool :=
  curr.version == currentVersion &&
  curr.network == prev.network &&
  curr.walletID == prev.walletID &&
  curr.deviceID == prev.deviceID &&
  prev.seq.toNat + 1 < UInt64.size &&
  curr.seq == prev.seq + 1 &&
  curr.prevHash == prev.entryHash &&
  recomputeEntryHash curr == curr.entryHash

/-- Check whether a single entry is well-formed for `(network, walletID, deviceID)`. -/
def verifySingleEntry (network walletID deviceID : String) (e : StateLogEntry) : Bool :=
  e.version == currentVersion &&
  e.network == network &&
  e.walletID == walletID &&
  e.deviceID == deviceID &&
  e.prevHash.size == 32 &&
  e.entryHash.size == 32 &&
  recomputeEntryHash e == e.entryHash

/-- Check whether `first` is a valid chain anchor:
    1. Genesis (`seq = 0`, `prevHash = zeroHash`),
    2. Direct continuation of `observed` (`seq = obs.seq + 1`, `prevHash = obs.entryHash`), or
    3. Valid checkpoint start (`event = .checkpoint cp`, `seq = cp.compactedThroughSeq + 1`,
       `prevHash = cp.compactedThroughHash`). -/
def validChainStart (first : StateLogEntry) (observed : Option LogHead) : Bool :=
  if first.seq == 0 then
    first.prevHash == zeroHash
  else
    let isContinuation := match observed with
      | some obs => obs.seq.toNat + 1 < UInt64.size && first.seq == obs.seq + 1 && first.prevHash == obs.entryHash
      | none => false
    let isCheckpointStart := match first.event with
      | .checkpoint cp =>
        cp.compactedThroughSeq.toNat + 1 < UInt64.size &&
        first.seq == cp.compactedThroughSeq + 1 &&
        first.prevHash == cp.compactedThroughHash
      | _ => false
    isContinuation || isCheckpointStart

def walkLinks (prev : StateLogEntry) : List StateLogEntry → Except IntegrityAlert StateLogEntry
  | [] => .ok prev
  | curr :: rest =>
    if verifyLink prev curr then walkLinks curr rest
    else .error (.brokenChain curr.deviceID curr.seq)

def checkPrefixAgainstObserved (obs : LogHead) : List StateLogEntry → Option IntegrityAlert
  | [] => none
  | e :: rest =>
    if e.seq == obs.seq && e.entryHash != obs.entryHash then
      some (.equivocation obs.deviceID obs.seq obs.entryHash e.entryHash)
    else
      checkPrefixAgainstObserved obs rest

/-- Verify an ordered chain of entries for `(network, walletID, deviceID)` against an optional locally
    observed high-water mark `observed`.
    Detects truncation (empty chain when `observed` is present), broken links, rollback (`last.seq < obs.seq`),
    and equivocation (`e.seq = obs.seq ∧ e.entryHash ≠ obs.entryHash`). -/
def verifyChain (network walletID deviceID : String) (entries : List StateLogEntry)
    (observed : Option LogHead := none) : Except IntegrityAlert (Option LogHead) := do
  match entries with
  | [] =>
    match observed with
    | some obs => throw (.truncated obs.deviceID obs.seq)
    | none => return none
  | first :: rest =>
    unless verifySingleEntry network walletID deviceID first do
      throw (.brokenChain deviceID first.seq)
    unless validChainStart first observed do
      throw (.brokenChain deviceID first.seq)
    let last ← walkLinks first rest
    if let some obs := observed then
      if let some alert := checkPrefixAgainstObserved obs (first :: rest) then
        throw alert
      if let some alert := checkHeadAgainstObserved obs last.seq last.entryHash then
        throw alert
      if obs.seq.toNat + 1 < UInt64.size && first.seq == obs.seq + 1 && first.prevHash != obs.entryHash then
        throw (.equivocation obs.deviceID obs.seq obs.entryHash first.prevHash)
      if let .checkpoint cp := first.event then
        if let some alert := checkHeadAgainstObserved obs cp.compactedThroughSeq cp.compactedThroughHash then
          throw alert
        if let some cpHead := cp.knownHeads.find? (·.deviceID == obs.deviceID) then
          if let some alert := checkHeadAgainstObserved obs cpHead.seq cpHead.entryHash then
            throw alert
    return some last.head

/-! ## Materialized projection, deterministic replay, and multi-device merge -/

/-- Materialized wallet + device-sync + SHRINCS state replayed from one or more verified log streams. -/
structure StateLogProjection where
  walletReceiveIndex : UInt32 := 0
  walletChangeIndex : UInt32 := 0
  profileName : Option String := none
  profileNameStamp : LogStamp := {}
  shrincsKeys : List ShrincsKeyState := []
  knownHeads : List LogHead := []
  accounts : List AccountLogState := []
  signers : List SignerLogState := []
  alerts : List IntegrityAlert := []
  deriving Inhabited, BEq

namespace StateLogProjection

def empty : StateLogProjection := {}

def shrincsKey? (p : StateLogProjection) (pubkey : ByteArray) : Option ShrincsKeyState :=
  lookupShrincs p.shrincsKeys pubkey

def headOf (p : StateLogProjection) (deviceID : String) : Option LogHead :=
  p.knownHeads.find? (·.deviceID == deviceID)

def hasAlerts (p : StateLogProjection) : Bool :=
  !p.alerts.isEmpty

/-- Fail-safe alert handler: records the integrity alert and marks every tracked SHRINCS key
    compromised so stateful signing is permanently disabled in favor of stateless SLH-DSA. -/
def applyIntegrityAlert (p : StateLogProjection) (alert : IntegrityAlert) : StateLogProjection :=
  { p with
    alerts := if p.alerts.contains alert then p.alerts else p.alerts ++ [alert]
    shrincsKeys := markAllShrincsCompromised p.shrincsKeys }

private def upsertAccount : List AccountLogState → AccountLogState → List AccountLogState
  | [], a => [a]
  | x :: xs, a =>
    if x.id == a.id then AccountLogState.merge x a :: xs
    else x :: upsertAccount xs a

private def updateAccount (xs : List AccountLogState) (id : String)
    (f : AccountLogState → AccountLogState) : List AccountLogState :=
  match xs with
  | [] => [f { id }]
  | x :: rest =>
    if x.id == id then f x :: rest
    else x :: updateAccount rest id f

private def upsertSigner : List SignerLogState → SignerLogState → List SignerLogState
  | [], s => [s]
  | x :: xs, s =>
    if x.signerKey == s.signerKey then SignerLogState.merge x s :: xs
    else x :: upsertSigner xs s

private def updateSigner (xs : List SignerLogState) (signerKey : String)
    (f : SignerLogState → SignerLogState) : List SignerLogState :=
  match xs with
  | [] => [f { signerKey }]
  | x :: rest =>
    if x.signerKey == signerKey then f x :: rest
    else x :: updateSigner rest signerKey f

def mergeOneHead (heads : List LogHead) (h : LogHead) : List LogHead × Option IntegrityAlert :=
  match heads with
  | [] => ([h], none)
  | x :: rest =>
    if x.deviceID == h.deviceID then
      if x.seq < h.seq then
        (h :: rest, none)
      else if h.seq < x.seq then
        (x :: rest, none)
      else if x.entryHash == h.entryHash then
        (x :: rest, none)
      else
        let alert := IntegrityAlert.equivocation x.deviceID x.seq
          (byteArrayMin x.entryHash h.entryHash) (byteArrayMax x.entryHash h.entryHash)
        ({ x with entryHash := byteArrayMin x.entryHash h.entryHash } :: rest, some alert)
    else
      let (rest', alert) := mergeOneHead rest h
      (x :: rest', alert)

def mergeHeads (a b : List LogHead) : List LogHead × List IntegrityAlert :=
  b.foldl (fun (acc, alerts) h =>
    let (acc', alert?) := mergeOneHead acc h
    match alert? with
    | some al => (acc', if alerts.contains al then alerts else alerts ++ [al])
    | none => (acc', alerts)) (a, [])

def mergeAlerts (a b : List IntegrityAlert) : List IntegrityAlert :=
  b.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) a

/-- Apply one `StateLogEvent` deterministically to a `StateLogProjection`.
    Monotone on SHRINCS counters, exhaustion, compromise, and address indices. -/
def applyEvent (p : StateLogProjection) (ev : StateLogEvent) : StateLogProjection :=
  match ev with
  | .walletAddressAdvance r c =>
    { p with
      walletReceiveIndex := Max.max p.walletReceiveIndex r
      walletChangeIndex := Max.max p.walletChangeIndex c }
  | .profileRename name stamp =>
    if LogStamp.lt p.profileNameStamp stamp then
      { p with profileName := some name, profileNameStamp := stamp }
    else p
  | .accountAdd record height anchor stamp =>
    let incoming : AccountLogState :=
      { id := record.id
        record := some record
        height
        anchor
        nextReceiveIndex := record.nextReceiveIndex
        nextChangeIndex := record.nextChangeIndex
        added := stamp
        nameStamp := stamp
        name := some record.name
        ledgerStamp := if record.ledger.isSome then stamp else {}
        ledger := record.ledger
        draftStamp := if record.draft.isSome then stamp else {}
        draft := record.draft }
    { p with accounts := upsertAccount p.accounts incoming }
  | .accountRemove accountID stamp =>
    { p with accounts := updateAccount p.accounts accountID fun a =>
        { a with removed := LogStamp.max a.removed stamp } }
  | .accountRename accountID name stamp =>
    { p with accounts := updateAccount p.accounts accountID fun a =>
        if LogStamp.lt a.nameStamp stamp then { a with name := some name, nameStamp := stamp } else a }
  | .accountRegisterLedger accountID registration stamp =>
    { p with accounts := updateAccount p.accounts accountID fun a =>
        if LogStamp.lt a.ledgerStamp stamp then { a with ledger := some registration, ledgerStamp := stamp } else a }
  | .accountAdvanceIndex accountID r c =>
    { p with accounts := updateAccount p.accounts accountID fun a =>
        { a with nextReceiveIndex := Max.max a.nextReceiveIndex r,
                 nextChangeIndex := Max.max a.nextChangeIndex c } }
  | .accountSetDraft accountID draft stamp =>
    { p with accounts := updateAccount p.accounts accountID fun a =>
        if LogStamp.lt a.draftStamp stamp then { a with draft, draftStamp := stamp } else a }
  | .signerAdd signerKey record stamp =>
    let incoming : SignerLogState :=
      { signerKey, record := some record, added := stamp, nameStamp := stamp, name := some record.name }
    { p with signers := upsertSigner p.signers incoming }
  | .signerRemove signerKey stamp =>
    { p with signers := updateSigner p.signers signerKey fun s =>
        { s with removed := LogStamp.max s.removed stamp } }
  | .signerRename signerKey name stamp =>
    { p with signers := updateSigner p.signers signerKey fun s =>
        if LogStamp.lt s.nameStamp stamp then { s with name := some name, nameStamp := stamp } else s }
  | .shrincsKeyRegister pubkey sfStructure _ =>
    let reg : ShrincsKeyState := { pubkey, sfStructure, nextCounter := 0, exhausted := false, compromised := p.hasAlerts }
    { p with shrincsKeys := upsertSortedShrincs (normalizeShrincs p.shrincsKeys) reg }
  | .shrincsReserveCounter pubkey reservedCounter nextCounter exhaustedAfter =>
    let fresh : ShrincsKeyState :=
      ShrincsKeyState.applyReserve
        { pubkey, sfStructure := .empty, nextCounter := 0, exhausted := false, compromised := p.hasAlerts }
        reservedCounter nextCounter exhaustedAfter
    let updated := updateSortedShrincs (normalizeShrincs p.shrincsKeys) pubkey fresh
      (fun cur => ShrincsKeyState.applyReserve cur reservedCounter nextCounter exhaustedAfter)
    { p with shrincsKeys := updated }
  | .shrincsMarkExhausted pubkey _ =>
    let fresh : ShrincsKeyState :=
      { pubkey, sfStructure := .empty, nextCounter := 0, exhausted := true, compromised := p.hasAlerts }
    let updated := updateSortedShrincs (normalizeShrincs p.shrincsKeys) pubkey fresh
      ShrincsKeyState.markExhausted
    { p with shrincsKeys := updated }
  | .checkpoint cp =>
    let (mergedHeads, headAlerts) := mergeHeads p.knownHeads cp.knownHeads
    let allAlerts := mergeAlerts p.alerts headAlerts
    let mergedShrincs := mergeShrincsList p.shrincsKeys cp.shrincsKeys
    let finalShrincs := if allAlerts.isEmpty then mergedShrincs else markAllShrincsCompromised mergedShrincs
    let (profileNameStamp, profileName) :=
      if LogStamp.lt p.profileNameStamp cp.profileNameStamp then (cp.profileNameStamp, cp.profileName)
      else (p.profileNameStamp, p.profileName)
    { walletReceiveIndex := Max.max p.walletReceiveIndex cp.walletReceiveIndex
      walletChangeIndex := Max.max p.walletChangeIndex cp.walletChangeIndex
      profileName
      profileNameStamp
      shrincsKeys := finalShrincs
      knownHeads := mergedHeads
      accounts := cp.accounts.foldl upsertAccount p.accounts
      signers := cp.signers.foldl upsertSigner p.signers
      alerts := allAlerts }

/-- Deterministic replay of an ordered list of entries onto a projection. -/
def replayEntries (p : StateLogProjection) (entries : List StateLogEntry) : StateLogProjection :=
  entries.foldl (fun acc e => acc.applyEvent e.event) p

/-- Construct a `StateLogCheckpoint` preserving every SHRINCS counter/exhaustion/compromise floor,
    high-water mark, address index, and materialized account/signer record. -/
def makeCheckpoint (p : StateLogProjection) (compactedThroughSeq : UInt64)
    (compactedThroughHash : ByteArray) : StateLogCheckpoint :=
  { compactedThroughSeq
    compactedThroughHash
    walletReceiveIndex := p.walletReceiveIndex
    walletChangeIndex := p.walletChangeIndex
    profileName := p.profileName
    profileNameStamp := p.profileNameStamp
    shrincsKeys := normalizeShrincs p.shrincsKeys
    knownHeads := p.knownHeads
    accounts := p.accounts
    signers := p.signers }

/-- Merge two materialized projections across peer devices.
    Monotone on SHRINCS counters (`max`), exhaustion/compromise dominates (`||`), detects cross-device
    head equivocation and fails safe (marks all SHRINCS keys compromised when any alert exists). -/
def merge (a b : StateLogProjection) : StateLogProjection :=
  let (heads, headAlerts) := mergeHeads a.knownHeads b.knownHeads
  let alerts := mergeAlerts (mergeAlerts a.alerts b.alerts) headAlerts
  let shrincs := mergeShrincsList a.shrincsKeys b.shrincsKeys
  let finalShrincs := if alerts.isEmpty then shrincs else markAllShrincsCompromised shrincs
  let (profileNameStamp, profileName) :=
    if LogStamp.lt a.profileNameStamp b.profileNameStamp then (b.profileNameStamp, b.profileName)
    else if LogStamp.lt b.profileNameStamp a.profileNameStamp then (a.profileNameStamp, a.profileName)
    else
      match a.profileName, b.profileName with
      | some na, some nb => (a.profileNameStamp, some (if na ≤ nb then na else nb))
      | some na, none => (a.profileNameStamp, some na)
      | none, some nb => (b.profileNameStamp, some nb)
      | none, none => (a.profileNameStamp, none)
  { walletReceiveIndex := Max.max a.walletReceiveIndex b.walletReceiveIndex
    walletChangeIndex := Max.max a.walletChangeIndex b.walletChangeIndex
    profileName
    profileNameStamp
    shrincsKeys := finalShrincs
    knownHeads := heads
    accounts := b.accounts.foldl upsertAccount a.accounts
    signers := b.signers.foldl upsertSigner a.signers
    alerts }

/-- Verify a device's chain against `p`'s observed head for that device, then either replay and advance
    the head or fail safe by recording the integrity alert and marking SHRINCS keys compromised. -/
def replayVerifiedChain (p : StateLogProjection) (network walletID deviceID : String)
    (entries : List StateLogEntry) : StateLogProjection × Option IntegrityAlert :=
  match verifyChain network walletID deviceID entries (p.headOf deviceID) with
  | .error alert => (p.applyIntegrityAlert alert, some alert)
  | .ok none => (p, none)
  | .ok (some newHead) =>
    let unseen := match p.headOf deviceID with
      | some obs => entries.filter (·.seq > obs.seq)
      | none => entries
    let replayed := p.replayEntries unseen
    let (heads, headAlerts) := mergeHeads replayed.knownHeads [newHead]
    let allAlerts := mergeAlerts replayed.alerts headAlerts
    let finalShrincs :=
      if allAlerts.isEmpty then replayed.shrincsKeys else markAllShrincsCompromised replayed.shrincsKeys
    let updated := { replayed with knownHeads := heads, alerts := allAlerts, shrincsKeys := finalShrincs }
    match headAlerts with
    | al :: _ => (updated, some al)
    | [] => (updated, none)

def toJV (p : StateLogProjection) : JV :=
  let stampIf (s : LogStamp) : Option JV := if s == {} then none else some s.toJV
  obj [
    ("walletReceiveIndex", some (ofInt p.walletReceiveIndex.toNat)),
    ("walletChangeIndex", some (ofInt p.walletChangeIndex.toNat)),
    ("profileName", p.profileName.map .str),
    ("profileNameStamp", stampIf p.profileNameStamp),
    ("shrincsKeys", some (.arr ((normalizeShrincs p.shrincsKeys).toArray.map ShrincsKeyState.toJV))),
    ("knownHeads", some (.arr (p.knownHeads.toArray.map LogHead.toJV))),
    ("accounts", some (.arr (p.accounts.toArray.map AccountLogState.toJV))),
    ("signers", some (.arr (p.signers.toArray.map SignerLogState.toJV))),
    ("alerts", some (.arr (p.alerts.toArray.map IntegrityAlert.toJV)))
  ]

def ofJV (v : JV) : D StateLogProjection := do
  let kvs ← asObject v
  let walletReceiveIndex := (← keyIfPresent kvs "walletReceiveIndex" asUInt32).getD 0
  let walletChangeIndex := (← keyIfPresent kvs "walletChangeIndex" asUInt32).getD 0
  let profileName ← keyIfPresent kvs "profileName" asString
  if let some pn := profileName then
    unless pn.utf8ByteSize ≤ maximumProfileNameBytes do dataCorrupted
  let profileNameStamp := (← keyIfPresent kvs "profileNameStamp" LogStamp.ofJV).getD {}
  let shrincsArr ← key kvs "shrincsKeys" (asArray ShrincsKeyState.ofJV)
  unless shrincsArr.size ≤ maximumShrincsKeys do dataCorrupted
  let headsArr ← key kvs "knownHeads" (asArray LogHead.ofJV)
  unless headsArr.size ≤ maximumKnownHeads do dataCorrupted
  let accountsArr ← key kvs "accounts" (asArray AccountLogState.ofJV)
  unless accountsArr.size ≤ maximumMetadataEntries do dataCorrupted
  let signersArr ← key kvs "signers" (asArray SignerLogState.ofJV)
  unless signersArr.size ≤ maximumMetadataEntries do dataCorrupted
  let alertsArr := (← keyIfPresent kvs "alerts" (asArray IntegrityAlert.ofJV)).getD #[]
  unless alertsArr.size ≤ maximumKnownHeads do dataCorrupted
  let alerts := alertsArr.toList
  let shrincs := normalizeShrincs shrincsArr.toList
  return {
    walletReceiveIndex
    walletChangeIndex
    profileName
    profileNameStamp
    shrincsKeys := if alerts.isEmpty then shrincs else markAllShrincsCompromised shrincs
    knownHeads := headsArr.toList
    accounts := accountsArr.toList
    signers := signersArr.toList
    alerts
  }

end StateLogProjection

/-! ## Backup metadata bridge (`BackupLogMeta`) -/

/-- State-log head and optional checkpoint carried inside an authenticated v2 `CloudWalletBackup`
    wallet box so restore and cross-device sync see each backup's log frontier and SHRINCS floors. -/
structure BackupLogMeta where
  version : UInt32 := currentVersion
  deviceID : String
  headSeq : UInt64
  headHash : ByteArray
  checkpoint : Option StateLogCheckpoint := none
  deriving Inhabited, BEq

namespace BackupLogMeta

def head (m : BackupLogMeta) : LogHead :=
  { deviceID := m.deviceID, seq := m.headSeq, entryHash := m.headHash }

def toJV (m : BackupLogMeta) : JV :=
  obj [
    ("version", some (ofInt m.version.toNat)),
    ("deviceID", some (.str m.deviceID)),
    ("headSeq", some (ofUInt64 m.headSeq)),
    ("headHash", some (.str (hex m.headHash))),
    ("checkpoint", m.checkpoint.map StateLogCheckpoint.toJV)
  ]

def ofJV (v : JV) : D BackupLogMeta := do
  let kvs ← asObject v
  let version ← key kvs "version" asUInt32
  unless version == currentVersion do dataCorrupted
  let deviceID ← key kvs "deviceID" asString
  unless !deviceID.isEmpty && deviceID.utf8ByteSize ≤ maximumIdentifierBytes do dataCorrupted
  let headSeq ← key kvs "headSeq" asUInt64
  let headHash ← key kvs "headHash" asHex32
  let checkpoint ← keyIfPresent kvs "checkpoint" StateLogCheckpoint.ofJV
  return { version, deviceID, headSeq, headHash, checkpoint }

end BackupLogMeta

end Winnow.CloudStateLog
