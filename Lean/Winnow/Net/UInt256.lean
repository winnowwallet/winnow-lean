import Winnow.Bytes

/-! # 256-bit unsigned integers for proof-of-work targets and chainwork (`Network/Headers/UInt256.swift`)

A `UInt256` is four 64-bit limbs (`w0..w3`, least significant first; `4 <= maxUnboxFields`, auto-unboxed by
`compiler.unboxScalars` in `UInt256`, `Option UInt256`, and `UInt256 × UInt256` with zero heap allocation),
implementing the Swift type's operations: wrapping add/subtract/multiply, shifts, long division, the compact
("bits") encoding and block work. -/

namespace Winnow.Net

structure UInt256 where
  w0 : UInt64
  w1 : UInt64
  w2 : UInt64
  w3 : UInt64
  deriving BEq, Inhabited, Repr, DecidableEq

namespace UInt256

def modulus : Nat := 2 ^ 256

def ofNat (n : Nat) : UInt256 :=
  ⟨UInt64.ofNat n, UInt64.ofNat (n >>> 64), UInt64.ofNat (n >>> 128), UInt64.ofNat (n >>> 192)⟩

@[inline] def ofUInt64 (w : UInt64) : UInt256 := ⟨w, 0, 0, 0⟩

def zero : UInt256 := ⟨0, 0, 0, 0⟩
def one : UInt256 := ⟨1, 0, 0, 0⟩
def max : UInt256 := ⟨0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF⟩

@[inline] def lt (a b : UInt256) : Bool :=
  if a.w3 != b.w3 then a.w3 < b.w3
  else if a.w2 != b.w2 then a.w2 < b.w2
  else if a.w1 != b.w1 then a.w1 < b.w1
  else a.w0 < b.w0

@[inline] def le (a b : UInt256) : Bool := !lt b a

instance : LT UInt256 := ⟨fun a b => a.lt b = true⟩
instance : LE UInt256 := ⟨fun a b => a.le b = true⟩
instance (a b : UInt256) : Decidable (a < b) := inferInstanceAs (Decidable (a.lt b = true))
instance (a b : UInt256) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.le b = true))
instance : Min UInt256 := ⟨fun a b => if a.le b then a else b⟩

@[inline] private def carry64 (a b s : UInt64) : UInt64 :=
  ((a &&& b) ||| ((a ||| b) &&& ~~~s)) >>> 63

@[inline] private def adc64 (a b c : UInt64) : UInt64 × UInt64 :=
  let s := a + b + c
  (s, carry64 a b s)

@[inline] private def borrow64 (a b d : UInt64) : UInt64 :=
  ((~~~a &&& b) ||| ((~~~a ||| b) &&& d)) >>> 63

@[inline] private def sbb64 (a b c : UInt64) : UInt64 × UInt64 :=
  let d := a - b - c
  (d, borrow64 a b d)

/-- Wrapping (mod 2^256) addition and subtraction. -/
@[inline] def add (a b : UInt256) : UInt256 :=
  let (s0, c0) := adc64 a.w0 b.w0 0
  let (s1, c1) := adc64 a.w1 b.w1 c0
  let (s2, c2) := adc64 a.w2 b.w2 c1
  let s3 := a.w3 + b.w3 + c2
  ⟨s0, s1, s2, s3⟩

@[inline] def sub (a b : UInt256) : UInt256 :=
  let (d0, c0) := sbb64 a.w0 b.w0 0
  let (d1, c1) := sbb64 a.w1 b.w1 c0
  let (d2, c2) := sbb64 a.w2 b.w2 c1
  let d3 := a.w3 - b.w3 - c2
  ⟨d0, d1, d2, d3⟩

instance : Add UInt256 := ⟨add⟩
instance : Sub UInt256 := ⟨sub⟩

@[inline] private def mulU32Add (w f carry : UInt64) : UInt64 × UInt64 :=
  let m32 : UInt64 := 0xffffffff
  let p0 := (w &&& m32) * f + (carry &&& m32)
  let p1 := (w >>> 32) * f + (carry >>> 32) + (p0 >>> 32)
  ((p0 &&& m32) ||| (p1 <<< 32), p1 >>> 32)

/-- Wrapping multiplication by a 32-bit factor, like Core's arith_uint256. -/
@[inline] def multiplied (x : UInt256) (factor : UInt32) : UInt256 :=
  let f := factor.toUInt64
  let (m0, c0) := mulU32Add x.w0 f 0
  let (m1, c1) := mulU32Add x.w1 f c0
  let (m2, c2) := mulU32Add x.w2 f c1
  let (m3, _)  := mulU32Add x.w3 f c2
  ⟨m0, m1, m2, m3⟩

/-- From a 32-byte `ByteSpan`, big-endian (display order), with 0 heap allocations. -/
@[inline] def ofBigEndianSpan (b : @& ByteArray) (rawSpan : @& ByteSpan) : UInt256 :=
  let s := ByteSpan.ofOffLen b rawSpan.off rawSpan.len
  if s.len == 32 then
    ⟨s.getU64BE b 24, s.getU64BE b 16, s.getU64BE b 8, s.getU64BE b 0⟩
  else Id.run do
    let mut acc := zero
    let mut i : USize := 0
    while i < s.len do
      acc := acc.multiplied 256 + ofUInt64 (s.getU8 b i).toUInt64
      i := i + 1
    return acc

/-- From 32 bytes, big-endian (display order). -/
@[inline] def ofBigEndian (b : @& ByteArray) : UInt256 :=
  ofBigEndianSpan b (ByteSpan.whole b)

/-- From a 32-byte `ByteSpan`, little-endian (internal hash order), with 0 heap allocations. -/
@[inline] def ofLittleEndianSpan (b : @& ByteArray) (rawSpan : @& ByteSpan) : UInt256 :=
  let s := ByteSpan.ofOffLen b rawSpan.off rawSpan.len
  if s.len == 32 then
    ⟨s.getU64LE b 0, s.getU64LE b 8, s.getU64LE b 16, s.getU64LE b 24⟩
  else Id.run do
    let mut acc := zero
    let mut i : USize := s.len
    while i > 0 do
      i := i - 1
      acc := acc.multiplied 256 + ofUInt64 (s.getU8 b i).toUInt64
    return acc

/-- From 32 bytes, little-endian (internal hash order). -/
@[inline] def ofLittleEndian (b : @& ByteArray) : UInt256 :=
  ofLittleEndianSpan b (ByteSpan.whole b)

@[inline] private def pushU64BE (out : ByteArray) (x : UInt64) : ByteArray :=
  out.push (x >>> 56).toUInt8 |>.push (x >>> 48).toUInt8 |>.push (x >>> 40).toUInt8 |>.push (x >>> 32).toUInt8
    |>.push (x >>> 24).toUInt8 |>.push (x >>> 16).toUInt8 |>.push (x >>> 8).toUInt8 |>.push x.toUInt8

/-- Big-endian 32-byte representation. -/
def bigEndianData (x : UInt256) : ByteArray :=
  pushU64BE (pushU64BE (pushU64BE (pushU64BE (ByteArray.emptyWithCapacity 32) x.w3) x.w2) x.w1) x.w0

@[inline] def isZero (x : UInt256) : Bool :=
  (x.w0 ||| x.w1 ||| x.w2 ||| x.w3) == 0

def shiftedLeft (x : UInt256) (bits : Nat) : UInt256 :=
  if bits ≥ 256 then zero
  else
    let words := bits / 64
    let rem := (bits % 64).toUInt64
    let (a0, a1, a2, a3) :=
      if words == 0 then (x.w0, x.w1, x.w2, x.w3)
      else if words == 1 then (0, x.w0, x.w1, x.w2)
      else if words == 2 then (0, 0, x.w0, x.w1)
      else (0, 0, 0, x.w0)
    if rem == 0 then ⟨a0, a1, a2, a3⟩
    else
      let r := 64 - rem
      ⟨a0 <<< rem, (a1 <<< rem) ||| (a0 >>> r), (a2 <<< rem) ||| (a1 >>> r), (a3 <<< rem) ||| (a2 >>> r)⟩

@[inline] private def shrLow64 (x : UInt256) (bits : Nat) : UInt64 :=
  if bits ≥ 256 then 0
  else
    let words := bits / 64
    let rem := (bits % 64).toUInt64
    let (lo, hi) : UInt64 × UInt64 :=
      if words == 0 then (x.w0, x.w1)
      else if words == 1 then (x.w1, x.w2)
      else if words == 2 then (x.w2, x.w3)
      else (x.w3, 0)
    if rem == 0 then lo else (lo >>> rem) ||| (hi <<< (64 - rem))

@[inline] private def bitWidth64 (w : UInt64) : UInt32 :=
  if w == 0 then 0 else Id.run do
    let mut v := w
    let mut n : UInt32 := 0
    if v >>> 32 != 0 then n := n + 32; v := v >>> 32
    if v >>> 16 != 0 then n := n + 16; v := v >>> 16
    if v >>> 8  != 0 then n := n + 8;  v := v >>> 8
    if v >>> 4  != 0 then n := n + 4;  v := v >>> 4
    if v >>> 2  != 0 then n := n + 2;  v := v >>> 2
    if v >>> 1  != 0 then n := n + 1
    return n + 1

def bitWidth (x : UInt256) : Nat :=
  if x.w3 != 0 then (192 + bitWidth64 x.w3).toNat
  else if x.w2 != 0 then (128 + bitWidth64 x.w2).toNat
  else if x.w1 != 0 then (64 + bitWidth64 x.w1).toNat
  else (bitWidth64 x.w0).toNat

/-- Positive target encoding, including Core's sign-bit normalization. -/
def compact (x : UInt256) : UInt32 :=
  let size := (x.bitWidth + 7) / 8
  let word : UInt64 :=
    if size ≤ 3 then x.w0 <<< (8 * (3 - size)).toUInt64
    else shrLow64 x (8 * (size - 3))
  let (word, size) := if word &&& (0x800000 : UInt64) != 0 then (word >>> 8, size + 1) else (word, size)
  (word.toUInt32 &&& (0x007FFFFF : UInt32)) ||| (size.toUInt32 <<< 24)

/-- Long division in 64-bit registers (`8 <= maxUnboxFields`, 0 heap allocations). -/
def quotientAndRemainder (x d : UInt256) : UInt256 × UInt256 :=
  if d.isZero then (zero, x)
  else Id.run do
    let mut q0 : UInt64 := 0; let mut q1 : UInt64 := 0; let mut q2 : UInt64 := 0; let mut q3 : UInt64 := 0
    let mut r0 : UInt64 := 0; let mut r1 : UInt64 := 0; let mut r2 : UInt64 := 0; let mut r3 : UInt64 := 0
    let mut remBits : UInt64 := 256
    while remBits > 0 do
      let idx := remBits - 1
      let xw := if idx < 64 then x.w0 else if idx < 128 then x.w1 else if idx < 192 then x.w2 else x.w3
      let bit := (xw >>> (idx &&& 63)) &&& 1
      let top := r3 >>> 63
      r3 := (r3 <<< 1) ||| (r2 >>> 63)
      r2 := (r2 <<< 1) ||| (r1 >>> 63)
      r1 := (r1 <<< 1) ||| (r0 >>> 63)
      r0 := (r0 <<< 1) ||| bit
      let rVal : UInt256 := ⟨r0, r1, r2, r3⟩
      if top != 0 || le d rVal then
        let diff := rVal - d
        r0 := diff.w0; r1 := diff.w1; r2 := diff.w2; r3 := diff.w3
        let m : UInt64 := (1 : UInt64) <<< (idx &&& 63)
        if idx < 64 then q0 := q0 ||| m
        else if idx < 128 then q1 := q1 ||| m
        else if idx < 192 then q2 := q2 ||| m
        else q3 := q3 ||| m
      remBits := idx
    return (⟨q0, q1, q2, q3⟩, ⟨r0, r1, r2, r3⟩)

/-- Decodes compact bits into a target, refusing negative and overflowing encodings (Core's SetCompact). -/
def target (bits : UInt32) : Option UInt256 :=
  let size := (bits >>> 24).toNat
  let word := (bits &&& 0x007FFFFF).toUInt64
  if bits &&& 0x00800000 != 0 then none
  else if word != 0 && (size > 34 || (word > 0xFF && size > 33) || (word > 0xFFFF && size > 32)) then none
  else if size ≤ 3 then some (ofUInt64 (word >>> (8 * (3 - size)).toUInt64))
  else some ((ofUInt64 word).shiftedLeft (8 * (size - 3)))

/-- Work of one block at `target` (Core's GetBlockProof): ~target / (target + 1) + 1; none for zero. -/
def blockWork (t : UInt256) : Option UInt256 :=
  if t.isZero then none
  else
    let num := max - t
    let den := t + one
    if den.isZero then none -- unreachable from the chain (targets sit below powLimit); Swift traps
    else some ((num.quotientAndRemainder den).1 + one)

end UInt256
end Winnow.Net
