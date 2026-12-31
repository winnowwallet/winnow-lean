import Secp.Bytes

/-! # Bytes: hex, fixed-width integers, CompactSize, and a reader

`ByteArray` is Winnow's `Data`. Integers are written little-endian unless the name says `BE`. -/

namespace Winnow

def hex (b : ByteArray) : String := Secp.toHex b
def ofHex? (s : String) : Option ByteArray := Secp.ofHex? s
def ofHex! (s : String) : ByteArray := (ofHex? s).getD .empty

def u16LE (n : UInt16) : ByteArray := ⟨#[n.toUInt8, (n >>> 8).toUInt8]⟩
def u32LE (n : UInt32) : ByteArray := ⟨#[n.toUInt8, (n >>> 8).toUInt8, (n >>> 16).toUInt8, (n >>> 24).toUInt8]⟩
def u64LE (n : UInt64) : ByteArray :=
  ByteArray.emptyWithCapacity 8
    |>.push n.toUInt8 |>.push (n >>> 8).toUInt8 |>.push (n >>> 16).toUInt8 |>.push (n >>> 24).toUInt8
    |>.push (n >>> 32).toUInt8 |>.push (n >>> 40).toUInt8 |>.push (n >>> 48).toUInt8 |>.push (n >>> 56).toUInt8
def u32BE (n : UInt32) : ByteArray := ⟨#[(n >>> 24).toUInt8, (n >>> 16).toUInt8, (n >>> 8).toUInt8, n.toUInt8]⟩
def i32LE (n : Int32) : ByteArray := u32LE n.toUInt32
def i64LE (n : Int64) : ByteArray := u64LE n.toUInt64

/-- Bitcoin's CompactSize (varint). -/
def compactSize (n : UInt64) : ByteArray :=
  if n < 0xfd then ⟨#[n.toUInt8]⟩
  else if n ≤ 0xffff then ⟨#[0xfd]⟩ ++ u16LE n.toUInt16
  else if n ≤ 0xffffffff then ⟨#[0xfe]⟩ ++ u32LE n.toUInt32
  else ⟨#[0xff]⟩ ++ u64LE n

/-- A length-prefixed byte string. -/
def varBytes (b : ByteArray) : ByteArray := compactSize b.size.toUInt64 ++ b

@[inline] def readLE (b : @& ByteArray) (off n : Nat) : UInt64 :=
  let s := ByteSpan.whole b
  let offU := off.toUSize
  if n == 1 && off + 1 ≤ b.size then (s.getU8 b offU).toUInt64
  else if n == 2 && off + 2 ≤ b.size then (s.getU16LE b offU).toUInt64
  else if n == 4 && off + 4 ≤ b.size then (s.getU32LE b offU).toUInt64
  else if n == 8 && off + 8 ≤ b.size then s.getU64LE b offU
  else Id.run do
    let nU := n.toUSize
    let mut i : USize := 0
    let mut v : UInt64 := 0
    while i < nU do
      let idx := offU + i
      let byte : UInt8 := if idx < s.len then s.getU8 b idx else 0
      v := v ||| (byte.toUInt64 <<< (i.toUInt64 <<< 3))
      i := i + 1
    return v

@[inline] def readBE (b : @& ByteArray) (off n : Nat) : UInt64 :=
  let s := ByteSpan.whole b
  let offU := off.toUSize
  if n == 1 && off + 1 ≤ b.size then (s.getU8 b offU).toUInt64
  else if n == 2 && off + 2 ≤ b.size then (s.getU16BE b offU).toUInt64
  else if n == 4 && off + 4 ≤ b.size then (s.getU32BE b offU).toUInt64
  else if n == 8 && off + 8 ≤ b.size then s.getU64BE b offU
  else Id.run do
    let nU := n.toUSize
    let mut i : USize := 0
    let mut v : UInt64 := 0
    while i < nU do
      let idx := offU + i
      let byte : UInt8 := if idx < s.len then s.getU8 b idx else 0
      v := (v <<< 8) ||| byte.toUInt64
      i := i + 1
    return v

def ByteArray.reverse (b : ByteArray) : ByteArray := ⟨b.data.reverse⟩

/-- Equality of two byte strings: an ordinary comparison, which stops at the first byte that differs. Not for
secrets; a tag or a MAC is compared by the constant-time function beside its use (`AESGCM`, the store seal). -/
def ByteArray.eq (a b : ByteArray) : Bool := a.data == b.data

instance : BEq ByteArray := ⟨ByteArray.eq⟩

/-- Bytewise lexicographic `<` (`Data.lexicographicallyPrecedes`), without heap allocation or `!`-indexing. -/
def ByteArray.lexLt (a b : @& ByteArray) : Bool :=
  let rec go (i : Nat) : Nat → Bool
    | 0 => a.size < b.size
    | fuel + 1 =>
      if h : i < a.size ∧ i < b.size then
        let ai := a[i]'h.1
        let bi := b[i]'h.2
        if ai < bi then true
        else if bi < ai then false
        else go (i + 1) fuel
      else a.size < b.size
  go 0 (min a.size b.size)

/-! ## Reading -/

/-- A cursor over bytes; every read fails with a message rather than panicking. -/
abbrev Reader := StateT Nat (ExceptT String (ReaderM ByteArray))

namespace Reader

def run {α} (r : Reader α) (b : ByteArray) : Except String (α × Nat) := ((StateT.run r 0).run).run b

/-- Run and require that every byte was consumed. -/
def runAll {α} (r : Reader α) (b : ByteArray) (what : String := "data") : Except String α := do
  let (a, pos) ← r.run b
  if pos != b.size then throw s!"{what}: {b.size - pos} trailing bytes"
  pure a

def remaining : Reader Nat := do return (← read).size - (← get)

def span (n : Nat) : Reader ByteSpan := do
  let b ← read
  let pos ← get
  if pos + n > b.size then throw s!"unexpected end of data (need {n} bytes at {pos}, have {b.size - pos})"
  set (pos + n)
  return ByteSpan.ofOffLen b pos.toUSize n.toUSize

def bytes (n : Nat) : Reader ByteArray := do
  let b ← read
  let pos ← get
  if pos + n > b.size then throw s!"unexpected end of data (need {n} bytes at {pos}, have {b.size - pos})"
  set (pos + n)
  return b.extract pos (pos + n)

def u8 : Reader UInt8 := do
  let b ← read
  let pos ← get
  if pos + 1 > b.size then throw s!"unexpected end of data (need 1 bytes at {pos}, have {b.size - pos})"
  set (pos + 1)
  return (ByteSpan.whole b).getU8 b pos.toUSize

def le (n : Nat) : Reader UInt64 := do
  let b ← read
  let pos ← get
  if pos + n > b.size then throw s!"unexpected end of data (need {n} bytes at {pos}, have {b.size - pos})"
  set (pos + n)
  return readLE b pos n

/-- CompactSize, rejecting non-canonical encodings (as Bitcoin Core does). -/
def compact : Reader UInt64 := do
  let tag ← u8
  if tag < 0xfd then return tag.toUInt64
  else if tag == 0xfd then
    let v ← le 2
    if v < 0xfd then throw "non-canonical CompactSize"
    return v
  else if tag == 0xfe then
    let v ← le 4
    if v ≤ 0xffff then throw "non-canonical CompactSize"
    return v
  else
    let v ← le 8
    if v ≤ 0xffffffff then throw "non-canonical CompactSize"
    return v

end Reader
end Winnow
