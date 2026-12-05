import PastaBench.Field

/-! # Vesta for the benchmark: y² = x³ + 5 over Fq, of order p

Halo 2 commits on Vesta, so the multi-scalar multiplication is timed here. Pallas has the same equation over a
field of the same shape (the two multiplications cost the same to within a percent), so the ladder timed on
Vesta stands for the one that scanning runs on Pallas.

Two sets of formulas, as the real code will have:

* `Jac`: Jacobian coordinates with the usual special cases, for work on numbers that are not secret (MSM).
* `Proj`: the complete formulas of Renes, Costello and Batina for a = 0 (the ones SecpCt/Point.lean proves for
  secp256k1, with 3b = 15), with no cases, for the ladder that carries a secret scalar.

Where a result is kept. Compiled, an operation writes its result into the cells of one of its arguments when
nothing else holds them, and allocates new ones otherwise. Which argument is fixed here by marking the other
`@&`: the point that is only read. So the running value of a loop goes where the cells are taken from (the
first argument of `double` and `addMixed`, the second of `add'` and `addIf`), and a loop written the other way
round allocates four cells a step. lean-unique's checker, given `@*` on that argument, names each call that
does. -/

namespace PastaBench
open PastaCt
open Fq (mul add sub)

structure Aff where
  x : Fe
  y : Fe
  deriving Inhabited, BEq

structure Jac where
  x : Fe
  y : Fe
  z : Fe
  deriving Inhabited

namespace Jac

def identity : Jac := ⟨Fq.one, Fq.one, Fq.zero⟩
def ofAff (p : Aff) : Jac := ⟨p.x, p.y, Fq.one⟩
@[inline] def isIdentity (p : Jac) : Bool := p.z.isZero

/-- dbl-2009-l for a = 0. -/
def double (p : Jac) : Jac :=
  let a := mul p.x p.x
  let b := mul p.y p.y
  let c := mul b b
  let xb := add p.x b
  let d := sub (sub (mul xb xb) a) c
  let d := add d d
  let e := add (add a a) a
  let f := mul e e
  let x3 := sub f (add d d)
  let c8 := add c c; let c8 := add c8 c8; let c8 := add c8 c8
  let y3 := sub (mul e (sub d x3)) c8
  let yz := mul p.y p.z
  ⟨x3, y3, add yz yz⟩

/-- madd-2007-bl: a Jacobian point plus an affine one, kept in `p`'s cells. Where the two are the same point
it doubles `q`, not `p`: a use of `p` that late keeps `p` holding its coordinates through the whole function,
and a cell with a second holder is never written in place (three cells a call, when this said `double p`). -/
def addMixed (p : Jac) (q : @& Aff) : Jac :=
  if p.isIdentity then ofAff q else
  let ⟨x, y, z⟩ := p
  let z1z1 := mul z z
  let u2 := mul q.x z1z1
  let s2 := mul (mul q.y z) z1z1
  let h := sub u2 x
  let rr := sub s2 y
  if h.isZero then (if rr.isZero then double (ofAff q) else identity) else
  let hh := mul h h
  let i := add hh hh; let i := add i i
  let j := mul h i
  let r := add rr rr
  let v := mul x i
  let x3 := sub (sub (mul r r) j) (add v v)
  let yj := mul y j
  let y3 := sub (mul r (sub v x3)) (add yj yj)
  let zh := add z h
  let z3 := sub (sub (mul zh zh) z1z1) hh
  ⟨x3, y3, z3⟩

/-- add-2007-bl, kept in `q`'s cells. -/
def add' (p : @& Jac) (q : Jac) : Jac :=
  if p.isIdentity then q else if q.isIdentity then p else
  let z1z1 := mul p.z p.z
  let z2z2 := mul q.z q.z
  let u1 := mul p.x z2z2
  let u2 := mul q.x z1z1
  let s1 := mul (mul p.y q.z) z2z2
  let s2 := mul (mul q.y p.z) z1z1
  let h := sub u2 u1
  let rr := sub s2 s1
  if h.isZero then (if rr.isZero then double p else identity) else
  let h2 := add h h
  let i := mul h2 h2
  let j := mul h i
  let r := add rr rr
  let v := mul u1 i
  let x3 := sub (sub (mul r r) j) (add v v)
  let sj := mul s1 j
  let y3 := sub (mul r (sub v x3)) (add sj sj)
  let zz := add p.z q.z
  let z3 := mul (sub (sub (mul zz zz) z1z1) z2z2) h
  ⟨x3, y3, z3⟩

def toAff? (p : Jac) : Option Aff :=
  if p.isIdentity then none else
  let zi := Fq.inv p.z
  let zi2 := mul zi zi
  some ⟨mul p.x zi2, mul p.y (mul zi2 zi)⟩

/-- Double and add over a `Nat`, for checking the faster roads against. -/
def mulNat (k : Nat) (p : Aff) : Jac := Id.run do
  let mut r := identity
  let bits := k.log2 + 1
  for i' in [0:bits] do
    let i := bits - 1 - i'
    r := double r
    if k.testBit i then r := addMixed r p
  r

private def mulLoopStarted (w : UInt64) (i : UInt32) (p : @& Aff) (r : Jac) : Jac :=
  if h : i = 0 then r
  else
    let i' := i - 1
    let r := double r
    let r := if ((w >>> i'.toUInt64) &&& 1) != 0 then addMixed r p else r
    mulLoopStarted w i' p r
termination_by i.toNat
decreasing_by exact ui32_pred_lt h

private def mulFindTop (w : UInt64) (i : UInt32) (p : @& Aff) : UInt32 × Jac :=
  if h : i = 0 then (0, identity)
  else
    let i' := i - 1
    if ((w >>> i'.toUInt64) &&& 1) != 0 then (i', ofAff p)
    else mulFindTop w i' p
termination_by i.toNat
decreasing_by exact ui32_pred_lt h

/-- Double and add over the four `UInt64` limbs of `k` (least significant first), without `Nat`. -/
def mul (k : Fe) (p : @& Aff) : Jac :=
  if k.a3 != 0 then
    let (i, r) := mulFindTop k.a3 64 p
    let r := mulLoopStarted k.a3 i p r
    let r := mulLoopStarted k.a2 64 p r
    let r := mulLoopStarted k.a1 64 p r
    mulLoopStarted k.a0 64 p r
  else if k.a2 != 0 then
    let (i, r) := mulFindTop k.a2 64 p
    let r := mulLoopStarted k.a2 i p r
    let r := mulLoopStarted k.a1 64 p r
    mulLoopStarted k.a0 64 p r
  else if k.a1 != 0 then
    let (i, r) := mulFindTop k.a1 64 p
    let r := mulLoopStarted k.a1 i p r
    mulLoopStarted k.a0 64 p r
  else if k.a0 != 0 then
    let (i, r) := mulFindTop k.a0 64 p
    mulLoopStarted k.a0 i p r
  else identity

end Jac

structure Proj where
  x : Fe
  y : Fe
  z : Fe
  deriving Inhabited

namespace Proj

def identity : Proj := ⟨Fq.zero, Fq.one, Fq.zero⟩
def ofAff (p : Aff) : Proj := ⟨p.x, p.y, Fq.one⟩
def b3 : Fe := Fq.ofNatM 15

/-- The three coordinates of the complete sum (a = 0): fourteen multiplications, no cases. -/
@[inline] def sum (p q : Proj) : Fe × Fe × Fe :=
  let xx := mul p.x q.x
  let yy := mul p.y q.y
  let zz := mul p.z q.z
  let xy := sub (mul (add p.x p.y) (add q.x q.y)) (add xx yy)
  let yz := sub (mul (add p.y p.z) (add q.y q.z)) (add yy zz)
  let xz := sub (mul (add p.x p.z) (add q.x q.z)) (add xx zz)
  let xx3 := add (add xx xx) xx
  let bzz := mul b3 zz
  let plus := add yy bzz
  let minus := sub yy bzz
  let bxz := mul b3 xz
  (sub (mul xy minus) (mul yz bxz), add (mul plus minus) (mul bxz xx3), add (mul yz plus) (mul xx3 xy))

/-- Complete addition, kept in `q`'s cells. -/
def add' (p : @& Proj) (q : Proj) : Proj :=
  let (x, y, z) := sum p q
  ⟨x, y, z⟩

/-- `p + q` where the mask is all ones and `q` where it is all zeros, kept in `q`'s cells: the sum is always
worked out, and the mask keeps one of the two. What a step of the ladder does after its doubling, without a
second point to hold the sum. -/
def addIf (m : UInt64) (p : @& Proj) (q : Proj) : Proj :=
  let (x, y, z) := sum p q
  ⟨Fe.choose m x q.x, Fe.choose m y q.y, Fe.choose m z q.z⟩

/-- Complete doubling: X₃ = 2XY(Y² − 9bZ²), Y₃ = (Y² − 9bZ²)(Y² + 3bZ²) + 24bY²Z², Z₃ = 8Y³Z. -/
def double (p : Proj) : Proj :=
  let yy := mul p.y p.y
  let bzz := mul b3 (mul p.z p.z)
  let bzz3 := add (add bzz bzz) bzz
  let minus := sub yy bzz3
  let plus := add yy bzz
  let xy := mul p.x p.y
  let t := mul yy bzz
  let t8 := add t t; let t8 := add t8 t8; let t8 := add t8 t8
  let yz := mul p.y p.z
  let yyyz := mul yy yz
  let z8 := add yyyz yyyz; let z8 := add z8 z8; let z8 := add z8 z8
  let x3 := mul xy minus
  ⟨add x3 x3, add (mul minus plus) t8, z8⟩

def choose (m : UInt64) (p q : Proj) : Proj := ⟨Fe.choose m p.x q.x, Fe.choose m p.y q.y, Fe.choose m p.z q.z⟩

private def mulCtWord (w : UInt64) (i : UInt32) (p : @& Proj) (r : Proj) : Proj :=
  if h : i = 0 then r
  else
    let i' := i - 1
    let r := double r
    let bit := (w >>> i'.toUInt64) &&& 1
    mulCtWord w i' p (addIf (mask bit) p r)
termination_by i.toNat
decreasing_by exact ui32_pred_lt h

/-- The ladder for a secret scalar (four words, least significant first): every bit does a doubling and an
addition, and a mask keeps one of the two results. -/
def mulCt (k : Fe) (p : @& Proj) : Proj :=
  let r := mulCtWord k.a3 64 p identity
  let r := mulCtWord k.a2 64 p r
  let r := mulCtWord k.a1 64 p r
  mulCtWord k.a0 64 p r

def toAff? (p : Proj) : Option Aff :=
  if p.z.isZero then none else
  let zi := Fq.inv p.z
  some ⟨mul p.x zi, mul p.y zi⟩

end Proj

/-- (−1, 2). -/
def generator : Aff := ⟨Fq.neg Fq.one, Fq.ofNatM 2⟩

def onCurve (p : Aff) : Bool :=
  mul p.y p.y == add (mul (mul p.x p.x) p.x) (Fq.ofNatM 5)

/-- A point from its x coordinate and the parity of y, as the 32-byte encoding gives them: what scanning does
to every `epk` before the ladder. -/
def decompress? (x : Fe) (odd : Bool) : Option Aff :=
  match Fq.sqrt? (add (mul (mul x x) x) (Fq.ofNatM 5)) with
  | none => none
  | some y =>
    let isOdd := Fq.toNatM y % 2 == 1
    some ⟨x, if isOdd == odd then y else Fq.neg y⟩

/-- The `c` bits of a scalar (standard form) starting at bit `pos`. -/
@[inline] def digit (s : Fe) (pos c : Nat) : Nat :=
  let w := pos / 64
  let off := (pos % 64).toUInt64
  let word (i : Nat) : UInt64 := if i == 0 then s.a0 else if i == 1 then s.a1 else if i == 2 then s.a2 else if i == 3 then s.a3 else 0
  let lo := word w >>> off
  let hi := if off == 0 then 0 else word (w + 1) <<< (64 - off)
  ((lo ||| hi) &&& ((1 <<< c.toUInt64) - 1)).toNat

/-- Pippenger's bucket method: Σ kᵢ·Pᵢ for scalars in standard form, `c` bits at a time. -/
def msm (bases : Array Aff) (scalars : Array Fe) (c : Nat := 8) : Jac := Id.run do
  let windows := (255 + c - 1) / c
  let mut acc := Jac.identity
  for w' in [0:windows] do
    let w := windows - 1 - w'
    for _ in [0:c] do
      acc := acc.double
    let mut buckets : Array Jac := Array.replicate ((1 <<< c) - 1) Jac.identity
    for i in [0:bases.size] do
      let d := digit scalars[i]! (w * c) c
      if d != 0 then
        buckets := buckets.modify (d - 1) (·.addMixed bases[i]!)
    let mut running := Jac.identity
    let mut sum := Jac.identity
    for j' in [0:buckets.size] do
      running := buckets[buckets.size - 1 - j']!.add' running
      sum := running.add' sum
    acc := acc.add' sum
  acc

end PastaBench
