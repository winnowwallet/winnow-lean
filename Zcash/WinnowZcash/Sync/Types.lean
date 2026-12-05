import Lean.Data.Json
import Winnow.Text.Json
import Winnow.Bytes
import Winnow.Net.Wire
import WinnowZcash.Params
import WinnowZcash.Net.CompactBlock

/-! # Zcash sync types, policy, and JSON serialization

Defines `ServerPolicy`, `CrossCheckOutcome`, `BlockAnchor`, `SyncState` (`schemaVersion := 1`), and
`SyncReport`. JSON serialization is deterministic (sorted keys via `Lean.Json.mkObj`) and compatible
with both local disk persistence (`Sync/Store.lean`) and future CloudKit Zcash backup. -/

namespace Winnow.Zcash.Sync

open Lean (Json)
open Winnow Winnow.Zcash Winnow.Zcash.Net

/-- Server selection and cross-check policy for Zaino sync. -/
structure ServerPolicy where
  customServer : Option String := none
  crossCheckEnabled : Bool := true
  maxTipSkew : Nat := 2
  deriving BEq, Repr, Inhabited

namespace ServerPolicy

/-- Cross-checking is active only when using default servers and `crossCheckEnabled` is `true`. -/
def effectiveCrossCheck (p : ServerPolicy) : Bool :=
  p.customServer.isNone && p.crossCheckEnabled

end ServerPolicy

/-- Outcome of multi-server tip cross-check during a sync pass. -/
inductive CrossCheckOutcome where
  | verified (commonHeight : UInt64) (commonHash : ByteArray)
  | skippedCustomServer
  | disabled
  | warnSecondaryUnreachable (reason : String)
  deriving BEq, Inhabited

/-- Verified block header anchor kept in a rolling reorg window. -/
structure BlockAnchor where
  height : UInt64
  hash : ByteArray
  prevHash : ByteArray
  time : UInt32
  deriving BEq, Inhabited

namespace BlockAnchor

def ofCompactBlock (b : CompactBlock) : BlockAnchor :=
  { height := b.height, hash := b.hash, prevHash := b.prevHash, time := b.time }

end BlockAnchor

/-- Persisted Zcash wallet sync state (`schemaVersion := 1`). -/
structure SyncState where
  network : Network
  birthdayHeight : UInt64 := 0
  birthdayTreeState : Option TreeState := none
  syncedHeight : UInt64 := 0
  syncedHash : ByteArray := .empty
  anchors : Array BlockAnchor := #[]
  transparentEnabled : Bool := false
  customServer : Option String := none
  crossCheckEnabled : Bool := true
  eagerMemos : Bool := false
  deriving BEq, Inhabited

namespace SyncState

def schemaVersion : Nat := 1
def maxReorgDepth : Nat := 100

def serverPolicy (s : SyncState) (maxTipSkew : Nat := 2) : ServerPolicy :=
  { customServer := s.customServer, crossCheckEnabled := s.crossCheckEnabled, maxTipSkew }

def effectiveCrossCheck (s : SyncState) : Bool :=
  s.serverPolicy.effectiveCrossCheck

/-- Keeps at most the trailing `maxDepth` anchors. -/
def trimAnchors (anchors : Array BlockAnchor) (maxDepth : Nat := maxReorgDepth) : Array BlockAnchor :=
  if anchors.size ≤ maxDepth then anchors
  else anchors.extract (anchors.size - maxDepth) anchors.size

/-- Parses a 64-char display-order hex hash from `TreeState.hash` into 32-byte wire order. -/
def parseTreeStateHash? (hexStr : String) : Option ByteArray := do
  let raw ← Winnow.ofHex? hexStr
  if raw.size != 32 then none
  return Winnow.ByteArray.reverse raw

private def jsonUInt64 (j : Json) (key : String) : Except String UInt64 := do
  let n ← match j.getObjValAs? Nat key with
    | .ok v => pure v
    | .error e => throw s!"field '{key}': {e}"
  if n > 0xFFFFFFFFFFFFFFFF then
    throw s!"field '{key}' out of UInt64 range"
  return n.toUInt64

private def jsonUInt32 (j : Json) (key : String) : Except String UInt32 := do
  let n ← match j.getObjValAs? Nat key with
    | .ok v => pure v
    | .error e => throw s!"field '{key}': {e}"
  if n > 0xFFFFFFFF then
    throw s!"field '{key}' out of UInt32 range"
  return n.toUInt32

private def jsonString (j : Json) (key : String) : Except String String :=
  match j.getObjValAs? String key with
  | .ok v => pure v
  | .error e => throw s!"field '{key}': {e}"

private def jsonBool (j : Json) (key : String) : Except String Bool :=
  match j.getObjValAs? Bool key with
  | .ok v => pure v
  | .error e => throw s!"field '{key}': {e}"

private def jsonOptString (j : Json) (key : String) : Except String (Option String) :=
  match j.getObjVal? key with
  | .error _ | .ok .null => pure none
  | .ok (.str s) => pure (some s)
  | .ok _ => throw s!"field '{key}': expected string or null"

private def jsonHexBytes (j : Json) (key : String) : Except String ByteArray := do
  let s ← jsonString j key
  match Winnow.ofHex? s with
  | some b => pure b
  | none => throw s!"field '{key}': invalid hex"

private def treeStateToJson (ts : TreeState) : Json :=
  Json.mkObj [
    ("network", Json.str ts.network),
    ("height", Lean.toJson ts.height.toNat),
    ("hash", Json.str ts.hash),
    ("time", Lean.toJson ts.time.toNat),
    ("saplingTree", Json.str ts.saplingTree),
    ("orchardTree", Json.str ts.orchardTree),
    ("ironwoodTree", Json.str ts.ironwoodTree)
  ]

private def treeStateOfJson (j : Json) : Except String TreeState := do
  let network ← jsonString j "network"
  let height ← jsonUInt64 j "height"
  let hash ← jsonString j "hash"
  let time ← jsonUInt32 j "time"
  let saplingTree ← jsonString j "saplingTree"
  let orchardTree ← jsonString j "orchardTree"
  let ironwoodTree ← jsonString j "ironwoodTree"
  return { network, height, hash, time, saplingTree, orchardTree, ironwoodTree }

private def blockAnchorToJson (a : BlockAnchor) : Json :=
  Json.mkObj [
    ("height", Lean.toJson a.height.toNat),
    ("hash", Json.str (Winnow.hex a.hash)),
    ("prevHash", Json.str (Winnow.hex a.prevHash)),
    ("time", Lean.toJson a.time.toNat)
  ]

private def blockAnchorOfJson (j : Json) : Except String BlockAnchor := do
  let height ← jsonUInt64 j "height"
  let hash ← jsonHexBytes j "hash"
  let prevHash ← jsonHexBytes j "prevHash"
  let time ← jsonUInt32 j "time"
  return { height, hash, prevHash, time }

/-- Encodes `SyncState` as deterministic JSON (`schemaVersion := 1`). -/
def toJson (s : SyncState) : Json :=
  Json.mkObj [
    ("schemaVersion", Lean.toJson schemaVersion),
    ("network", Json.str s.network.name),
    ("birthdayHeight", Lean.toJson s.birthdayHeight.toNat),
    ("birthdayTreeState", match s.birthdayTreeState with
      | some ts => treeStateToJson ts
      | none => Json.null),
    ("syncedHeight", Lean.toJson s.syncedHeight.toNat),
    ("syncedHash", Json.str (Winnow.hex s.syncedHash)),
    ("anchors", Json.arr (s.anchors.map blockAnchorToJson)),
    ("transparentEnabled", Json.bool s.transparentEnabled),
    ("customServer", match s.customServer with
      | some url => Json.str url
      | none => Json.null),
    ("crossCheckEnabled", Json.bool s.crossCheckEnabled),
    ("eagerMemos", Json.bool s.eagerMemos)
  ]

/-- Encodes `SyncState` as compact UTF-8 JSON text. -/
def encodeJsonText (s : SyncState) : String :=
  s.toJson.compress

/-- Decodes `SyncState` from a parsed `Lean.Json` object, verifying `schemaVersion == 1`. -/
def ofJson (j : Json) : Except String SyncState := do
  let version ← match j.getObjValAs? Nat "schemaVersion" with
    | .ok v => pure v
    | .error e => throw s!"field 'schemaVersion': {e}"
  if version != schemaVersion then
    throw s!"unsupported SyncState schemaVersion {version} (expected {schemaVersion})"
  let netName ← jsonString j "network"
  let some network := Network.ofString? netName
    | throw s!"unknown network '{netName}'"
  let birthdayHeight ← jsonUInt64 j "birthdayHeight"
  let birthdayTreeState ← match j.getObjVal? "birthdayTreeState" with
    | .error _ | .ok .null => pure none
    | .ok tsJson => some <$> treeStateOfJson tsJson
  let syncedHeight ← jsonUInt64 j "syncedHeight"
  let syncedHash ← jsonHexBytes j "syncedHash"
  let anchorsArr ← match j.getObjVal? "anchors" with
    | .ok (.arr xs) => pure xs
    | .ok _ => throw "field 'anchors': expected array"
    | .error e => throw s!"field 'anchors': {e}"
  let mut anchors := Array.mkEmpty anchorsArr.size
  for item in anchorsArr do
    anchors := anchors.push (← blockAnchorOfJson item)
  let transparentEnabled ← jsonBool j "transparentEnabled"
  let customServer ← jsonOptString j "customServer"
  let crossCheckEnabled ← jsonBool j "crossCheckEnabled"
  let eagerMemos ← jsonBool j "eagerMemos"
  return {
    network
    birthdayHeight
    birthdayTreeState
    syncedHeight
    syncedHash
    anchors
    transparentEnabled
    customServer
    crossCheckEnabled
    eagerMemos
  }

/-- Decodes `SyncState` from bounded JSON text (`Winnow.Text.parseJson`). -/
def decodeJsonText (text : String) : Except String SyncState := do
  let j ← Winnow.Text.parseJson text
  ofJson j

end SyncState

/-- Summary returned by one `Engine.sync` execution. -/
structure SyncReport where
  startHeight : UInt64
  endHeight : UInt64
  blocksProcessed : Nat
  reorgsHandled : Nat
  rollbackTo : Option UInt64 := none
  crossCheck : CrossCheckOutcome
  upgradeRequired : Option String := none
  state : SyncState
  deriving BEq, Inhabited

end Winnow.Zcash.Sync
