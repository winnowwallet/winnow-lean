import Winnow.IO.Base
import WinnowZcash.Sync.Types

/-! # Atomic persisted `SyncState` store

Reads and writes `SyncState` JSON atomically via `Winnow.IO.writeAtomic` and bounded `Winnow.IO.readUpTo`
(4 MiB cap), enforcing `schemaVersion == 1`, network match, and strict `BlockAnchor` chain continuity. -/

namespace Winnow.Zcash.Sync.Store

open Winnow Winnow.IO Winnow.Zcash Winnow.Zcash.Sync

def maxStoreBytes : Nat := 4 * 1024 * 1024

/-- Validates `SyncState` invariants: optional network match, `birthdayTreeState` consistency,
contiguous 32-byte `BlockAnchor` chain ascending by 1 with matching `prevHash` links, bounded by
`SyncState.maxReorgDepth`, and trailing anchor matching `syncedHeight`/`syncedHash`. -/
def validate (state : SyncState) (expectedNetwork : Option Network := none) : Except String Unit := do
  if let some net := expectedNetwork then
    if state.network != net then
      throw s!"sync state network mismatch: expected {net.name}, got {state.network.name}"
  if let some ts := state.birthdayTreeState then
    if ts.network != state.network.chainName then
      throw s!"birthday TreeState network mismatch: expected {state.network.chainName}, got {ts.network}"
    if ts.height == 0 then
      throw "birthday TreeState height must be > 0"
    if (SyncState.parseTreeStateHash? ts.hash).isNone then
      throw "birthday TreeState hash must be 32-byte hex"
  if state.syncedHeight == 0 then
    if !state.syncedHash.isEmpty then
      throw "unsynced state must have empty syncedHash"
    if !state.anchors.isEmpty then
      throw "unsynced state must have empty anchors"
    return ()
  if state.syncedHash.size != 32 then
    throw s!"invalid syncedHash length {state.syncedHash.size}, expected 32"
  if state.anchors.isEmpty then
    throw s!"synced state at height {state.syncedHeight} must contain at least one anchor"
  if state.anchors.size > SyncState.maxReorgDepth then
    throw s!"anchor window size {state.anchors.size} exceeds maxReorgDepth {SyncState.maxReorgDepth}"
  for h : i in [:state.anchors.size] do
    let a := state.anchors[i]'h.2.1
    if a.hash.size != 32 then
      throw s!"anchor at height {a.height} has invalid hash length {a.hash.size}"
    if a.prevHash.size != 32 then
      throw s!"anchor at height {a.height} has invalid prevHash length {a.prevHash.size}"
    if hPrev : i > 0 then
      have hi : i < state.anchors.size := h.2.1
      let prev := state.anchors[i - 1]'(by omega)
      if a.height != prev.height + 1 then
        throw s!"anchor height discontinuity: {prev.height} followed by {a.height}"
      if a.prevHash != prev.hash then
        throw s!"anchor prevHash mismatch at height {a.height}"
  match state.anchors.back? with
  | none => throw "missing trailing anchor"
  | some last =>
    if last.height != state.syncedHeight then
      throw s!"trailing anchor height {last.height} does not match syncedHeight {state.syncedHeight}"
    if last.hash != state.syncedHash then
      throw s!"trailing anchor hash does not match syncedHash at height {state.syncedHeight}"

/-- Encodes and validates `SyncState` into bounded UTF-8 JSON bytes. -/
def encode (state : SyncState) : Except String ByteArray := do
  validate state
  let bytes := state.encodeJsonText.toUTF8
  if bytes.size > maxStoreBytes then
    throw s!"sync state exceeds {maxStoreBytes} bytes"
  return bytes

/-- Decodes and validates `SyncState` from UTF-8 JSON bytes, enforcing `maxStoreBytes`,
`schemaVersion == 1`, optional network match, and anchor continuity. -/
def decode (bytes : ByteArray) (expectedNetwork : Option Network := none) : Except String SyncState := do
  if bytes.size > maxStoreBytes then
    throw s!"sync state exceeds {maxStoreBytes} bytes"
  let some text := String.fromUTF8? bytes
    | throw "sync state is not valid UTF-8"
  let state ← SyncState.decodeJsonText text
  validate state expectedNetwork
  return state

/-- Loads and validates persisted `SyncState` from `path`, returning `none` if the file does not
exist. Corrupt, oversized, wrong-version, wrong-network, or discontinuous files fail loudly. -/
def load? (path : System.FilePath) (expectedNetwork : Option Network := none) : IO (Option SyncState) := do
  if !(← path.pathExists) then
    return none
  let bytes ← Winnow.IO.readUpTo path maxStoreBytes
  if bytes.size > maxStoreBytes then
    throw (IO.userError s!"sync state file exceeds {maxStoreBytes} bytes")
  match decode bytes expectedNetwork with
  | .ok state => return some state
  | .error e => throw (IO.userError s!"corrupt sync state at {path}: {e}")

/-- Atomically writes validated `SyncState` JSON to `path` via `Winnow.IO.writeAtomic`. -/
def save (path : System.FilePath) (state : SyncState) : IO Unit := do
  let bytes ← match encode state with
    | .ok b => pure b
    | .error e => throw (IO.userError s!"refusing to save invalid sync state: {e}")
  if let some parent := path.parent then
    let pStr := parent.toString
    if !pStr.isEmpty && pStr != "." then
      IO.FS.createDirAll parent
  Winnow.IO.writeAtomic path bytes

end Winnow.Zcash.Sync.Store
