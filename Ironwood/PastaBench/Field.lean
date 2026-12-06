import PastaCt.Word

/-! # Two candidate layouts for the Pasta fields

Both fields are 2²⁵⁴ + (a 126-bit number) + 1, so neither has secp256k1's shortcut for reduction: an element is
kept in Montgomery form (`x·2²⁵⁶ mod m`), four words, least significant first, always below the modulus.

Lean has no 64×64→128 multiply, so the question this file exists to answer is which way of getting one costs
least once compiled:

* `Mont64`: 64-bit limbs, each product built from four 32-bit products (`mulWide`), as SecpCt does.
* `Mont32`: the same four words split into eight 32-bit limbs for the multiplication, where a limb product
  plus two limbs fits a word and no carry has to be reconstructed.
* `MontW`: 64-bit limbs on the processor's own widening multiply, which `PastaCt.mulHi` hands to compiled code
  as one C expression, with `mulWide`'s four products as what it means.
* `MontX`: `MontW` with each multiply-and-add summed in 128 bits (`PastaCt.mulAddHi`). On an M5 Max a
  multiplication is 26 ns by `Mont32`, 19 by `MontW` and 14 by `MontX`, so `MontX` is the one the curve and the
  FFT use; all four are timed, since a phone may answer differently.

Each core takes the modulus limbs as arguments and is inlined into the two fields, so the compiler sees them as
constants (a zero limb, a limb that is a power of two, a limb that is 1). Nothing here is proved. -/

namespace PastaBench
open PastaCt

structure Fe where
  a0 : UInt64
  a1 : UInt64
  a2 : UInt64
  a3 : UInt64
  deriving Inhabited, BEq

namespace Fe

def toNat (a : Fe) : Nat := a.a0.toNat + (a.a1.toNat <<< 64) + (a.a2.toNat <<< 128) + (a.a3.toNat <<< 192)

def ofNat (n : Nat) : Fe := ⟨n.toUInt64, (n >>> 64).toUInt64, (n >>> 128).toUInt64, (n >>> 192).toUInt64⟩

@[inline] def isZero (a : Fe) : Bool := (a.a0 ||| a.a1 ||| a.a2 ||| a.a3) == 0

end Fe

/-- `x − m` when `x ≥ m`, else `x`, for `x < 2m`, given bitwise-negated modulus limbs `np = ~~~p`.
Branchless selection is kept for ARM64 performance (avoiding ~50%-mispredicted branches on uniform
field elements), not for constant-time guarantees. -/
@[inline] def canon (np0 np1 np2 np3 u0 u1 u2 u3 : UInt64) : Fe :=
  let (v0, k) := adc u0 np0 1
  let (v1, k) := adc u1 np1 k
  let (v2, k) := adc u2 np2 k
  let (v3, k) := adc u3 np3 k
  let m := mask k
  ⟨select m v0 u0, select m v1 u1, select m v2 u2, select m v3 u3⟩

/-- `a + b`: both are below the modulus, which is below 2²⁵⁵, so the sum cannot carry out. -/
@[inline] def addCore (np0 np1 np2 np3 : UInt64) (a b : Fe) : Fe :=
  let (s0, k) := adc a.a0 b.a0 0
  let (s1, k) := adc a.a1 b.a1 k
  let (s2, k) := adc a.a2 b.a2 k
  let (s3, _) := adc a.a3 b.a3 k
  canon np0 np1 np2 np3 s0 s1 s2 s3

/-- `a − b`: on a borrow the modulus is added back. -/
@[inline] def subCore (p0 p1 p2 p3 : UInt64) (a b : Fe) : Fe :=
  let (d0, k) := adc a.a0 (~~~b.a0) 1
  let (d1, k) := adc a.a1 (~~~b.a1) k
  let (d2, k) := adc a.a2 (~~~b.a2) k
  let (d3, k) := adc a.a3 (~~~b.a3) k
  let m := k - 1
  let (d0, k) := adc d0 (p0 &&& m) 0
  let (d1, k) := adc d1 (p1 &&& m) k
  let (d2, k) := adc d2 (p2 &&& m) k
  let (d3, _) := adc d3 (p3 &&& m) k
  ⟨d0, d1, d2, d3⟩

namespace Mont64

/-- One round: `(t + aᵢ·b + m·p) / 2⁶⁴`, with `m` chosen so the low word vanishes. `t < 2p` going in and
coming out, so four words hold it. -/
@[inline] def step (p0 p1 p2 p3 inv ai b0 b1 b2 b3 t0 t1 t2 t3 : UInt64) : UInt64 × UInt64 × UInt64 × UInt64 :=
  let (s0, s1, s2, s3, s4) := mulRow ai b0 b1 b2 b3 t0 t1 t2 t3
  let m := s0 * inv
  let (k, _) := mulAdd m p0 s0 0
  let (k, r0) := mulAdd m p1 s1 k
  let (k, r1) := mulAdd m p2 s2 k
  let (k, r2) := mulAdd m p3 s3 k
  (r0, r1, r2, s4 + k)

@[inline] def mul (p0 p1 p2 p3 inv np0 np1 np2 np3 : UInt64) (a b : Fe) : Fe :=
  let (t0, t1, t2, t3) := step p0 p1 p2 p3 inv a.a0 b.a0 b.a1 b.a2 b.a3 0 0 0 0
  let (t0, t1, t2, t3) := step p0 p1 p2 p3 inv a.a1 b.a0 b.a1 b.a2 b.a3 t0 t1 t2 t3
  let (t0, t1, t2, t3) := step p0 p1 p2 p3 inv a.a2 b.a0 b.a1 b.a2 b.a3 t0 t1 t2 t3
  let (t0, t1, t2, t3) := step p0 p1 p2 p3 inv a.a3 b.a0 b.a1 b.a2 b.a3 t0 t1 t2 t3
  canon np0 np1 np2 np3 t0 t1 t2 t3

end Mont64

/- `Mont64` with each product from the processor's widening multiply (`mulHi`) in place of four 32-bit
products: 16 low and 16 high multiplications where `Mont64` and `Mont32` do 88. -/
namespace MontW

@[inline] def step (p0 p1 p2 p3 inv ai b0 b1 b2 b3 t0 t1 t2 t3 : UInt64) : UInt64 × UInt64 × UInt64 × UInt64 :=
  let (k, s0) := mulAddW ai b0 t0 0
  let (k, s1) := mulAddW ai b1 t1 k
  let (k, s2) := mulAddW ai b2 t2 k
  let (s4, s3) := mulAddW ai b3 t3 k
  let m := s0 * inv
  let (k, _) := mulAddW m p0 s0 0
  let (k, r0) := mulAddW m p1 s1 k
  let (k, r1) := mulAddW m p2 s2 k
  let (k, r2) := mulAddW m p3 s3 k
  (r0, r1, r2, s4 + k)

@[inline] def mul (p0 p1 p2 p3 inv np0 np1 np2 np3 : UInt64) (a b : Fe) : Fe :=
  let (t0, t1, t2, t3) := step p0 p1 p2 p3 inv a.a0 b.a0 b.a1 b.a2 b.a3 0 0 0 0
  let (t0, t1, t2, t3) := step p0 p1 p2 p3 inv a.a1 b.a0 b.a1 b.a2 b.a3 t0 t1 t2 t3
  let (t0, t1, t2, t3) := step p0 p1 p2 p3 inv a.a2 b.a0 b.a1 b.a2 b.a3 t0 t1 t2 t3
  let (t0, t1, t2, t3) := step p0 p1 p2 p3 inv a.a3 b.a0 b.a1 b.a2 b.a3 t0 t1 t2 t3
  canon np0 np1 np2 np3 t0 t1 t2 t3

end MontW

/- `MontW` with each multiply-and-add summed in 128 bits (`mulAddHi`). -/
namespace MontX

@[inline] def step (p0 p1 p2 p3 inv ai b0 b1 b2 b3 t0 t1 t2 t3 : UInt64) : UInt64 × UInt64 × UInt64 × UInt64 :=
  let (k, s0) := mulAddX ai b0 t0 0
  let (k, s1) := mulAddX ai b1 t1 k
  let (k, s2) := mulAddX ai b2 t2 k
  let (s4, s3) := mulAddX ai b3 t3 k
  let m := s0 * inv
  let (k, _) := mulAddX m p0 s0 0
  let (k, r0) := mulAddX m p1 s1 k
  let (k, r1) := mulAddX m p2 s2 k
  let (k, r2) := mulAddX m p3 s3 k
  (r0, r1, r2, s4 + k)

@[inline] def mul (p0 p1 p2 p3 inv np0 np1 np2 np3 : UInt64) (a b : Fe) : Fe :=
  let (t0, t1, t2, t3) := step p0 p1 p2 p3 inv a.a0 b.a0 b.a1 b.a2 b.a3 0 0 0 0
  let (t0, t1, t2, t3) := step p0 p1 p2 p3 inv a.a1 b.a0 b.a1 b.a2 b.a3 t0 t1 t2 t3
  let (t0, t1, t2, t3) := step p0 p1 p2 p3 inv a.a2 b.a0 b.a1 b.a2 b.a3 t0 t1 t2 t3
  let (t0, t1, t2, t3) := step p0 p1 p2 p3 inv a.a3 b.a0 b.a1 b.a2 b.a3 t0 t1 t2 t3
  canon np0 np1 np2 np3 t0 t1 t2 t3

end MontX

namespace Mont32

/-- `t + x·y + c` for 32-bit `t`, `x`, `y`, `c`: it fits a word. The low half and what is carried. -/
@[inline] def acc (t x y c : UInt64) : UInt64 × UInt64 :=
  let v := t + x * y + c
  (v &&& 0xFFFFFFFF, v >>> 32)

/-- `t + x·(y0..y7)` in nine limbs. -/
@[inline] def row (x y0 y1 y2 y3 y4 y5 y6 y7 t0 t1 t2 t3 t4 t5 t6 t7 t8 : UInt64) :
    UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 :=
  let (t0, c) := acc t0 x y0 0
  let (t1, c) := acc t1 x y1 c
  let (t2, c) := acc t2 x y2 c
  let (t3, c) := acc t3 x y3 c
  let (t4, c) := acc t4 x y4 c
  let (t5, c) := acc t5 x y5 c
  let (t6, c) := acc t6 x y6 c
  let (t7, c) := acc t7 x y7 c
  (t0, t1, t2, t3, t4, t5, t6, t7, t8 + c)

/-- `(t + m·q) / 2³²`, with `m` chosen so the low limb vanishes. -/
@[inline] def red (q0 q1 q2 q3 q4 q5 q6 q7 inv t0 t1 t2 t3 t4 t5 t6 t7 t8 : UInt64) :
    UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 :=
  let m := (t0 * inv) &&& 0xFFFFFFFF
  let (_, c) := acc t0 m q0 0
  let (r0, c) := acc t1 m q1 c
  let (r1, c) := acc t2 m q2 c
  let (r2, c) := acc t3 m q3 c
  let (r3, c) := acc t4 m q4 c
  let (r4, c) := acc t5 m q5 c
  let (r5, c) := acc t6 m q6 c
  let (r6, c) := acc t7 m q7 c
  let v := t8 + c
  (r0, r1, r2, r3, r4, r5, r6, v &&& 0xFFFFFFFF, v >>> 32)

@[inline] def mul (q0 q1 q2 q3 q4 q5 q6 q7 inv : UInt64) (np0 np1 np2 np3 : UInt64) (a b : Fe) : Fe :=
  let x0 := a.a0 &&& 0xFFFFFFFF; let x1 := a.a0 >>> 32
  let x2 := a.a1 &&& 0xFFFFFFFF; let x3 := a.a1 >>> 32
  let x4 := a.a2 &&& 0xFFFFFFFF; let x5 := a.a2 >>> 32
  let x6 := a.a3 &&& 0xFFFFFFFF; let x7 := a.a3 >>> 32
  let y0 := b.a0 &&& 0xFFFFFFFF; let y1 := b.a0 >>> 32
  let y2 := b.a1 &&& 0xFFFFFFFF; let y3 := b.a1 >>> 32
  let y4 := b.a2 &&& 0xFFFFFFFF; let y5 := b.a2 >>> 32
  let y6 := b.a3 &&& 0xFFFFFFFF; let y7 := b.a3 >>> 32
  let (t0, t1, t2, t3, t4, t5, t6, t7, t8) := row x0 y0 y1 y2 y3 y4 y5 y6 y7 0 0 0 0 0 0 0 0 0
  let (t0, t1, t2, t3, t4, t5, t6, t7, t8) := red q0 q1 q2 q3 q4 q5 q6 q7 inv t0 t1 t2 t3 t4 t5 t6 t7 t8
  let (t0, t1, t2, t3, t4, t5, t6, t7, t8) := row x1 y0 y1 y2 y3 y4 y5 y6 y7 t0 t1 t2 t3 t4 t5 t6 t7 t8
  let (t0, t1, t2, t3, t4, t5, t6, t7, t8) := red q0 q1 q2 q3 q4 q5 q6 q7 inv t0 t1 t2 t3 t4 t5 t6 t7 t8
  let (t0, t1, t2, t3, t4, t5, t6, t7, t8) := row x2 y0 y1 y2 y3 y4 y5 y6 y7 t0 t1 t2 t3 t4 t5 t6 t7 t8
  let (t0, t1, t2, t3, t4, t5, t6, t7, t8) := red q0 q1 q2 q3 q4 q5 q6 q7 inv t0 t1 t2 t3 t4 t5 t6 t7 t8
  let (t0, t1, t2, t3, t4, t5, t6, t7, t8) := row x3 y0 y1 y2 y3 y4 y5 y6 y7 t0 t1 t2 t3 t4 t5 t6 t7 t8
  let (t0, t1, t2, t3, t4, t5, t6, t7, t8) := red q0 q1 q2 q3 q4 q5 q6 q7 inv t0 t1 t2 t3 t4 t5 t6 t7 t8
  let (t0, t1, t2, t3, t4, t5, t6, t7, t8) := row x4 y0 y1 y2 y3 y4 y5 y6 y7 t0 t1 t2 t3 t4 t5 t6 t7 t8
  let (t0, t1, t2, t3, t4, t5, t6, t7, t8) := red q0 q1 q2 q3 q4 q5 q6 q7 inv t0 t1 t2 t3 t4 t5 t6 t7 t8
  let (t0, t1, t2, t3, t4, t5, t6, t7, t8) := row x5 y0 y1 y2 y3 y4 y5 y6 y7 t0 t1 t2 t3 t4 t5 t6 t7 t8
  let (t0, t1, t2, t3, t4, t5, t6, t7, t8) := red q0 q1 q2 q3 q4 q5 q6 q7 inv t0 t1 t2 t3 t4 t5 t6 t7 t8
  let (t0, t1, t2, t3, t4, t5, t6, t7, t8) := row x6 y0 y1 y2 y3 y4 y5 y6 y7 t0 t1 t2 t3 t4 t5 t6 t7 t8
  let (t0, t1, t2, t3, t4, t5, t6, t7, t8) := red q0 q1 q2 q3 q4 q5 q6 q7 inv t0 t1 t2 t3 t4 t5 t6 t7 t8
  let (t0, t1, t2, t3, t4, t5, t6, t7, t8) := row x7 y0 y1 y2 y3 y4 y5 y6 y7 t0 t1 t2 t3 t4 t5 t6 t7 t8
  let (t0, t1, t2, t3, t4, t5, t6, t7, _) := red q0 q1 q2 q3 q4 q5 q6 q7 inv t0 t1 t2 t3 t4 t5 t6 t7 t8
  canon np0 np1 np2 np3 (t0 ||| (t1 <<< 32)) (t2 ||| (t3 <<< 32)) (t4 ||| (t5 <<< 32)) (t6 ||| (t7 <<< 32))

end Mont32

/-! ## The two fields, each in both layouts

Constants are from `scripts/pasta-constants`. `r2` is 2⁵¹² mod m, which takes a number into Montgomery form;
`one` is 2²⁵⁶ mod m. -/

namespace Fp

def r2 : Fe := ⟨0x8c78ecb30000000f, 0xd7d30dbd8b0de0e7, 0x7797a99bc3c95d18, 0x096d41af7b9cb714⟩
def one : Fe := ⟨0x34786d38fffffffd, 0x992c350be41914ad, 0xffffffffffffffff, 0x3fffffffffffffff⟩
def zero : Fe := ⟨0, 0, 0, 0⟩
def modulus : Nat := 0x40000000000000000000000000000000224698fc094cf91b992d30ed00000001

@[inline] def add (a b : Fe) : Fe := addCore 0x66d2cf12fffffffe 0xddb96703f6b306e4 0xffffffffffffffff 0xbfffffffffffffff a b
@[inline] def sub (a b : Fe) : Fe := subCore 0x992d30ed00000001 0x224698fc094cf91b 0 0x4000000000000000 a b

def mul64 (a b : Fe) : Fe :=
  Mont64.mul 0x992d30ed00000001 0x224698fc094cf91b 0 0x4000000000000000 0x992d30ecffffffff
    0x66d2cf12fffffffe 0xddb96703f6b306e4 0xffffffffffffffff 0xbfffffffffffffff a b

def mul32 (a b : Fe) : Fe :=
  Mont32.mul 0x00000001 0x992d30ed 0x094cf91b 0x224698fc 0 0 0 0x40000000 0xffffffff
    0x66d2cf12fffffffe 0xddb96703f6b306e4 0xffffffffffffffff 0xbfffffffffffffff a b

def mulW (a b : Fe) : Fe :=
  MontW.mul 0x992d30ed00000001 0x224698fc094cf91b 0 0x4000000000000000 0x992d30ecffffffff
    0x66d2cf12fffffffe 0xddb96703f6b306e4 0xffffffffffffffff 0xbfffffffffffffff a b

@[inline] def mulX (a b : Fe) : Fe :=
  MontX.mul 0x992d30ed00000001 0x224698fc094cf91b 0 0x4000000000000000 0x992d30ecffffffff
    0x66d2cf12fffffffe 0xddb96703f6b306e4 0xffffffffffffffff 0xbfffffffffffffff a b

end Fp

namespace Fq

def r2 : Fe := ⟨0xfc9678ff0000000f, 0x67bb433d891a16e3, 0x7fae231004ccf590, 0x096d41af7ccfdaa9⟩
def one : Fe := ⟨0x5b2b3e9cfffffffd, 0x992c350be3420567, 0xffffffffffffffff, 0x3fffffffffffffff⟩
def zero : Fe := ⟨0, 0, 0, 0⟩
def modulus : Nat := 0x40000000000000000000000000000000224698fc0994a8dd8c46eb2100000001

@[inline] def add (a b : Fe) : Fe := addCore 0x73b914defffffffe 0xddb96703f66b5722 0xffffffffffffffff 0xbfffffffffffffff a b
@[inline] def sub (a b : Fe) : Fe := subCore 0x8c46eb2100000001 0x224698fc0994a8dd 0 0x4000000000000000 a b

def mul64 (a b : Fe) : Fe :=
  Mont64.mul 0x8c46eb2100000001 0x224698fc0994a8dd 0 0x4000000000000000 0x8c46eb20ffffffff
    0x73b914defffffffe 0xddb96703f66b5722 0xffffffffffffffff 0xbfffffffffffffff a b

def mul32 (a b : Fe) : Fe :=
  Mont32.mul 0x00000001 0x8c46eb21 0x0994a8dd 0x224698fc 0 0 0 0x40000000 0xffffffff
    0x73b914defffffffe 0xddb96703f66b5722 0xffffffffffffffff 0xbfffffffffffffff a b

def mulW (a b : Fe) : Fe :=
  MontW.mul 0x8c46eb2100000001 0x224698fc0994a8dd 0 0x4000000000000000 0x8c46eb20ffffffff
    0x73b914defffffffe 0xddb96703f66b5722 0xffffffffffffffff 0xbfffffffffffffff a b

@[inline] def mulX (a b : Fe) : Fe :=
  MontX.mul 0x8c46eb2100000001 0x224698fc0994a8dd 0 0x4000000000000000 0x8c46eb20ffffffff
    0x73b914defffffffe 0xddb96703f66b5722 0xffffffffffffffff 0xbfffffffffffffff a b

end Fq

end PastaBench

/-! ## What the curve and the FFT need beyond the three operations

`MontX` is the multiplication from here on (see the benchmark's first lines for why), and it, the addition
and the subtraction are inlined where they are used: a point operation then works on words and makes its three
coordinates at the end, where each call made a cell for every step between (a doubling 147 ns to 111). -/

namespace PastaBench

/-- `a ^ e` for an exponent that is not secret. -/
@[specialize] def powWith (mul : Fe → Fe → Fe) (one : Fe) (a : Fe) (e : Nat) : Fe := Id.run do
  let mut r := one
  let bits := e.log2 + 1
  for i' in [0:bits] do
    let i := bits - 1 - i'
    r := mul r r
    if e.testBit i then r := mul r a
  r

theorem ui32_pred_lt {i : UInt32} (h : i ≠ 0) : (i - 1).toNat < i.toNat := by
  have hi : 1 ≤ i.toNat := Nat.pos_of_ne_zero fun h0 => h (UInt32.toNat_inj.mp h0)
  rw [UInt32.toNat_sub_of_le _ _ hi]
  exact Nat.sub_lt hi Nat.zero_lt_one

@[specialize] private def powLoopStarted (mul : Fe → Fe → Fe) (a : Fe) (w : UInt64) (i : UInt32) (r : Fe) : Fe :=
  if h : i = 0 then r
  else
    let i' := i - 1
    let r := mul r r
    let r := if ((w >>> i'.toUInt64) &&& 1) != 0 then mul a r else r
    powLoopStarted mul a w i' r
termination_by i.toNat
decreasing_by exact ui32_pred_lt h

@[specialize] private def powFindTop (one a : Fe) (w : UInt64) (i : UInt32) : UInt32 × Fe :=
  if h : i = 0 then (0, one)
  else
    let i' := i - 1
    if ((w >>> i'.toUInt64) &&& 1) != 0 then (i', a)
    else powFindTop one a w i'
termination_by i.toNat
decreasing_by exact ui32_pred_lt h

/-- `a ^ e` over the four `UInt64` limbs of `e` (least significant first), without `Nat`. -/
@[specialize] def powFe (mul : Fe → Fe → Fe) (one a e : Fe) : Fe :=
  if e.a3 != 0 then
    let (i, r) := powFindTop one a e.a3 64
    let r := powLoopStarted mul a e.a3 i r
    let r := powLoopStarted mul a e.a2 64 r
    let r := powLoopStarted mul a e.a1 64 r
    powLoopStarted mul a e.a0 64 r
  else if e.a2 != 0 then
    let (i, r) := powFindTop one a e.a2 64
    let r := powLoopStarted mul a e.a2 i r
    let r := powLoopStarted mul a e.a1 64 r
    powLoopStarted mul a e.a0 64 r
  else if e.a1 != 0 then
    let (i, r) := powFindTop one a e.a1 64
    let r := powLoopStarted mul a e.a1 i r
    powLoopStarted mul a e.a0 64 r
  else if e.a0 != 0 then
    let (i, r) := powFindTop one a e.a0 64
    powLoopStarted mul a e.a0 i r
  else one

@[specialize] private def sqPow (mul : Fe → Fe → Fe) (x : Fe) (k : UInt32) : Fe :=
  if h : k = 0 then x
  else sqPow mul (mul x x) (k - 1)
termination_by k.toNat
decreasing_by exact ui32_pred_lt h

@[specialize] private def findOrder (mul : Fe → Fe → Fe) (one bb : Fe) (i m : UInt32) : UInt32 :=
  if h : i < m then
    if bb == one then i
    else findOrder mul one (mul bb bb) (i + 1) m
  else i
termination_by m.toNat - i.toNat
decreasing_by
  have hlt : i.toNat < m.toNat := h
  have hm : m.toNat < 2^32 := UInt32.toNat_lt_size m
  have h11 : (1 : UInt32).toNat = 1 := rfl
  have h1 : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt32.toNat_add, h11, Nat.mod_eq_of_lt (by omega)]
  omega

@[specialize] private def sqrtLoop (mul : Fe → Fe → Fe) (one x b c : Fe) (m fuel : UInt32) : Option Fe :=
  if h : fuel = 0 then none
  else if b == one then some x
  else
    let i := findOrder mul one b 0 m
    if i == m then none
    else
      let wv := sqPow mul c (m - i - 1)
      let x' := mul wv x
      let c' := mul wv wv
      let b' := mul c' b
      sqrtLoop mul one x' b' c' i (fuel - 1)
termination_by fuel.toNat
decreasing_by exact ui32_pred_lt h

/-- Tonelli–Shanks for a field whose `m − 1 = 2³² · t`: a square root, or none. Not constant-time: for points
that arrive in the open. `root` has order exactly 2³². `tHalf` is `(t − 1) / 2` in `Fe` form. -/
@[specialize] def sqrtWith (mul : Fe → Fe → Fe) (one root : Fe) (tHalf : Fe) (a : Fe) : Option Fe :=
  if a.isZero then some a
  else
    let w := powFe mul one a tHalf
    let x := mul a w
    let b := mul x w
    sqrtLoop mul one x b root 32 33

namespace Fp
@[inline] def mul (a b : Fe) : Fe := mulX a b
def ofNatM (n : Nat) : Fe := mul (Fe.ofNat (n % modulus)) r2
def toNatM (a : Fe) : Nat := (mul a (Fe.ofNat 1)).toNat
def neg (a : Fe) : Fe := sub zero a
def pow (a : Fe) (e : Nat) : Fe := powWith mul one a e
private def invExp : Fe := Fe.ofNat (modulus - 2)
private def sqrtExp : Fe := Fe.ofNat (((modulus - 1) >>> 32 - 1) / 2)
def inv (a : Fe) : Fe := powFe mul one a invExp
/-- Of order exactly 2³² (`scripts/pasta-constants`). -/
def root : Fe := ofNatM 0x2bce74deac30ebda362120830561f81aea322bf2b7bb7584bdad6fabd87ea32f
def sqrt? (a : Fe) : Option Fe := sqrtWith mul one root sqrtExp a
end Fp

namespace Fq
@[inline] def mul (a b : Fe) : Fe := mulX a b
def ofNatM (n : Nat) : Fe := mul (Fe.ofNat (n % modulus)) r2
def toNatM (a : Fe) : Nat := (mul a (Fe.ofNat 1)).toNat
def neg (a : Fe) : Fe := sub zero a
def pow (a : Fe) (e : Nat) : Fe := powWith mul one a e
private def invExp : Fe := Fe.ofNat (modulus - 2)
private def sqrtExp : Fe := Fe.ofNat (((modulus - 1) >>> 32 - 1) / 2)
def inv (a : Fe) : Fe := powFe mul one a invExp
def root : Fe := ofNatM 0x2de6a9b8746d3f589e5c4dfd492ae26e9bb97ea3c106f049a70e2c1102b6d05f
def sqrt? (a : Fe) : Option Fe := sqrtWith mul one root sqrtExp a
end Fq

end PastaBench
