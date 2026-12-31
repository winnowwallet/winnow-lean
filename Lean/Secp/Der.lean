/-! # A signature as Bitcoin's scripts want it written: DER (BIP 66)

`der` writes the 64 bytes `r`, `s` of an ECDSA signature the one way BIP 66 allows, and `parseDer` reads
that form and no other. Bytes in and bytes out: nothing here knows the curve, and every byte read is
in-bounds by construction (`Init.Data.ByteSpan`, zero non-escaping `extract` slices). -/

namespace Secp.Ecdsa

/-- Appends `n` zero bytes to `out` in place. -/
def pushZeros : Nat → ByteArray → ByteArray
  | 0, out => out
  | n + 1, out => pushZeros n (out.push 0)

/-- Copies `dlen ≤ 32` bytes starting at `start` in borrowed `b` right-aligned into one zero-padded
32-byte `ByteArray` (`0` intermediate `extract` allocations). -/
@[inline] def pad32At (b : @& ByteArray) (start dlen : Nat) : ByteArray :=
  let pre := pushZeros (32 - dlen) (ByteArray.emptyWithCapacity 32)
  b.copySlice start pre pre.size dlen true

/-- Copies a `ByteSpan` (`s.size ≤ 32`) right-aligned into one zero-padded 32-byte `ByteArray`. -/
@[inline] def pad32Span (b : @& ByteArray) (s : @& ByteSpan) : ByteArray :=
  pad32At b s.off.toNat s.size.toNat

/-- A number's 32 bytes as DER writes an integer: the tag, the length, and the number with no zero bytes in
front, but for one put back where the first bit would otherwise read as a minus sign. -/
def derInteger (number : ByteArray) : ByteArray :=
  let digits := number.toList.dropWhile (· == 0)
  let body := match digits with
    | [] => [0]
    | first :: _ => if first ≥ 0x80 then 0 :: digits else digits
  ByteArray.mk (#[0x02, body.length.toUInt8] ++ body.toArray)

/-- Zero-copy DER integer encoder over a `ByteSpan` view of borrowed `b` (`0` `extract` or `List` allocations). -/
def derIntegerSpan (b : @& ByteArray) (rawSpan : @& ByteSpan) : ByteArray :=
  let s := ByteSpan.ofOffLen b rawSpan.off rawSpan.len
  let rec skipZeros (i : Nat) : Nat :=
    if _h : i < s.len.toNat then
      if s.getU8 b (USize.ofNat i) == 0 then skipZeros (i + 1) else i
    else s.len.toNat
  termination_by s.len.toNat - i
  let start := skipZeros 0
  let rem := s.len.toNat - start
  if rem == 0 then
    ByteArray.mk #[0x02, 0x01, 0x00]
  else
    let first := s.getU8 b (USize.ofNat start)
    let needZero := first ≥ 0x80
    let bodyLen := if needZero then rem + 1 else rem
    let out := (ByteArray.emptyWithCapacity (2 + bodyLen)).push 0x02 |>.push bodyLen.toUInt8
    let out := if needZero then out.push 0 else out
    b.copySlice (s.off.toNat + start) out out.size rem true

/-- The signature `r`, `s` (64 bytes) in DER, as BIP66 lays it down: a sequence of the two integers. At
most 72 bytes, so every length fits in one byte. -/
def der (signature : ByteArray) : ByteArray :=
  let (r, s) :=
    if signature.size ≤ 64 then
      (derIntegerSpan signature (ByteSpan.ofOffLen signature 0 32),
       derIntegerSpan signature (ByteSpan.ofOffLen signature 32 32))
    else
      (derInteger (signature.extract 0 32),
       derInteger (signature.extract 32 64))
  ByteArray.mk #[0x30, (r.size + s.size).toUInt8] ++ r ++ s

/-- One DER integer at `offset`, as BIP66 allows it: the tag, a length of at least one, not negative, no zero
byte in front that the sign does not need, and a value of at most 32 bytes. The value as 32 bytes and the
offset just past it. -/
def parseDerInteger (b : ByteArray) (offset : Nat) : Option (ByteArray × Nat) :=
  if h1 : offset + 2 ≤ b.size then do
    guard (b[offset]'(by omega) == 0x02)
    let length := (b[offset + 1]'(by omega)).toNat
    if h2 : 1 ≤ length ∧ offset + 2 + length ≤ b.size then
      let b0 := b[offset + 2]'(by omega)
      guard (b0 &&& 0x80 == 0)
      if h3 : 1 < length then
        if b0 == 0 then guard ((b[offset + 3]'(by omega)) &&& 0x80 != 0)
      let start := if b0 == 0 then offset + 3 else offset + 2
      let dlen := if b0 == 0 then length - 1 else length
      guard (dlen ≤ 32)
      return (pad32At b start dlen, offset + 2 + length)
    else none
  else none

/-- Zero-copy BIP66 DER integer reader over `(b, s)` at relative `USize` cursor `relOff`. -/
def parseDerIntegerSpan (b : @& ByteArray) (s : @& ByteSpan) (relOff : USize) : Option (ByteArray × USize) :=
  if (2 : USize) ≤ s.len && relOff ≤ s.len - 2 then do
    guard (s.getU8 b relOff == 0x02)
    let length := (s.getU8 b (relOff + 1)).toUSize
    if (1 : USize) ≤ length && length ≤ (s.len - 2) - relOff then
      let b0 := s.getU8 b (relOff + 2)
      guard (b0 &&& 0x80 == 0)
      if (1 : USize) < length then
        if b0 == 0 then guard ((s.getU8 b (relOff + 3)) &&& 0x80 != 0)
      let start := if b0 == 0 then relOff + 3 else relOff + 2
      let dlen := if b0 == 0 then length - 1 else length
      guard (dlen ≤ 32)
      return (pad32Span b (s.slice start dlen), relOff + 2 + length)
    else none
  else none

/-- The 64 bytes `r`, `s` of a signature in DER, read strictly (BIP66): exactly the form `der` writes, and
nothing after it. -/
def parseDer (b : ByteArray) : Option ByteArray :=
  if _h : 8 ≤ b.size ∧ b.size ≤ 72 then do
    let s := ByteSpan.whole b
    guard (s.getU8 b 0 == 0x30 && (s.getU8 b 1).toUSize == s.len - 2)
    let (r, afterR) ← parseDerIntegerSpan b s 2
    let (sVal, afterS) ← parseDerIntegerSpan b s afterR
    guard (afterS == s.len)
    return r ++ sVal
  else none

end Secp.Ecdsa
