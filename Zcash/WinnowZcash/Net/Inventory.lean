import Winnow.Net.Wire

/-! # Inventory: what `inv`, `getdata` and `notfound` name

A transaction of version 5 or later has two hashes: its identifier, which does not cover signatures and
proofs, and an authorizing-data hash, which covers only those. Zcash names such a transaction to peers by both
together (ZIP 239's `MSG_WTX`, type 5, 64 bytes), so an entry is 36 or 68 bytes long depending on its type,
where Bitcoin's is always 36. Zebra announces and serves every v5 and v6 transaction this way. -/

namespace Winnow.Zcash.Net
open Winnow Winnow.Net

inductive InventoryItem where
  /-- Type 0: nothing; its 32 bytes are ignored. -/
  | error
  /-- Type 1: a transaction by its identifier alone (versions 4 and below). -/
  | tx (txid : ByteArray)
  /-- Type 2. -/
  | block (hash : ByteArray)
  /-- Type 3: a block filtered by a Bloom filter. Zebra does not serve these; read only so that an `inv`
  that names one is not thrown away whole. -/
  | filteredBlock (hash : ByteArray)
  /-- Type 5: a transaction by its identifier and its authorizing-data hash. -/
  | wtx (txid authDigest : ByteArray)
  deriving BEq, Inhabited

namespace InventoryItem

def serialized : InventoryItem → ByteArray
  | .error => u32LE 0 ++ ByteArray.mk (Array.replicate 32 0)
  | .tx h => u32LE 1 ++ h
  | .block h => u32LE 2 ++ h
  | .filteredBlock h => u32LE 3 ++ h
  | .wtx t a => u32LE 5 ++ t ++ a

def read : Wire InventoryItem := do
  match ← Wire.u32 with
  | 0 => discard <| Wire.bytes 32; return .error
  | 1 => return .tx (← Wire.bytes 32)
  | 2 => return .block (← Wire.bytes 32)
  | 3 => return .filteredBlock (← Wire.bytes 32)
  | 5 => return .wtx (← Wire.bytes 32) (← Wire.bytes 32)
  | t => throw (.malformed s!"inventory type {t}")

end InventoryItem

/-- The most entries a message from a peer may hold (Zebra's `MAX_INV_IN_RECEIVED_MESSAGE`). -/
def maxInventory : UInt64 := 50_000

def inventorySerialized (items : Array InventoryItem) : ByteArray :=
  items.foldl (fun d v => d ++ v.serialized) (compactSize items.size.toUInt64)

def inventoryDecode (payload : ByteArray) : Except WireError (Array InventoryItem) := Wire.eval (do
  let count ← Wire.varInt
  if count > maxInventory then throw (.malformed s!"inventory count {count}")
  let mut items : Array InventoryItem := Array.mkEmpty count.toNat
  for _ in [0:count.toNat] do items := items.push (← InventoryItem.read)
  Wire.requireEnd
  return items) payload

end Winnow.Zcash.Net
