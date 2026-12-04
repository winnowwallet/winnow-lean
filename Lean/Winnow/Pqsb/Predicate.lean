import Secp.Der
import SecpCt.Keys
import Winnow.Pqsb.Params

/-! # The distance test of a position, and the three items that show it passed

A position of a lock has two digests, `z1` and `z0`, the transaction's digests either side of the
position's OP_CODESEPARATOR. Put `d = 2·(z0 − z1)` modulo the order. An opening with the secret number `s`
passes the position with the sign `e` (+1 or −1) when

    t = d + e·s,  u = the smaller of t and −t,  and (r, u) with its type byte is exactly the position's length,

that is, when `d` lies within a short distance of `−s` or of `s`: how short is what the length says
(`bounds`). The script cannot read a digest or subtract. It checks four signatures instead, the opening
`Σ = (r, s)` and `T = (r, u)`, each under two keys `A` and `B` that the signer makes for the purpose:

    c = e·s/2      a = (c − z1)/r      b = (−c − z0)/r      A = a·G      B = b·G

    Σ under A at z1:  (z1 + r·a)/s = e/2          T under B at z1:  (z1 + r·b)/u = −t/(2u) = ∓1/2
    Σ under B at z0:  (z0 + r·b)/s = −e/2         T under A at z0:  (z0 + r·a)/u =  t/(2u) = ±1/2

and each of those times G is G/2 or its negation, whose x coordinate is `r`. Four checks pass for a `T` with
the first number `r` only if `u = ±(d + e·s)`, and the script holds `T` to its length.

`short?` is the test on plain numbers, for the search. `items` makes `T`, `A` and `B` on `SecpCt`'s scalars
and its generator multiplication, the same code every other key of the wallet is made by: `a` and `b` each
give `s` away to whoever has the digests, so they are secrets until the spend is published. -/

namespace Winnow
namespace Pqsb
open SecpCt (Sc)

/-- `d = 2·(z0 − z1)` modulo the order, for two digests as numbers. -/
def difference (z1 z0 : Nat) : Nat := (2 * (z0 % order + order - z1 % order)) % order

/-- The second number of `T` when the opening with the secret number `s` passes a position that asks for
`length` bytes, with the sign `plus` for +1: `u`, the smaller of `d ± s` and its negation, if a signature
with it is exactly that long. -/
def short? (length d s : Nat) (plus : Bool) : Option Nat :=
  let t := (if plus then d + s else d + order - s) % order
  let u := min t (order - t)
  let (least, greatest) := bounds length
  if least ≤ u && u ≤ greatest then some u else none

/-- An opening that passes a position. -/
structure Match where
  /-- The pool place of the opening. -/
  place : Nat
  /-- The sign: `true` for `d + s`, `false` for `d − s`. -/
  plus : Bool
  deriving BEq, Repr, Inhabited

/-- The opening that passes a position of `length` for the digests `z1` and `z0`, if one does: the lowest
pool place, and the sign +1 before −1. A lock's numbers are far enough apart that no two places pass at once
(`KeyGen.lean`); the highest number of a lock can pass with either sign, and then +1 is taken. -/
def matchAt (scalars : Array Nat) (length z1 z0 : Nat) : Option Match :=
  let d := difference z1 z0
  (List.range scalars.size).findSome? fun place =>
    match scalars[place]? with
    | none => none
    | some s =>
      if (short? length d s true).isSome then some { place, plus := true }
      else if (short? length d s false).isSome then some { place, plus := false }
      else none

/-! ## The same test by a lookup

`matchAt` asks every number of the lock in turn. The search asks millions of times, so it keeps the 158
numbers a digest pair could lie near, each `s` and each `−s`, in order, and looks `d` up among them. Any two
are more than twice the reach apart but for the highest number and its negation, which lie side by side
around half the order: so only the two either side of `d` on each hand can be near it. -/

/-- The numbers `d` may lie near, ascending, each with its pool place and the sign it passes with: `−s` for
+1 (`d + s` is short) and `s` for −1. -/
structure Lookup where
  centres : Array (Nat × Match)
  deriving Inhabited

def Lookup.ofScalars (scalars : Array Nat) : Lookup :=
  let both := (List.range scalars.size).flatMap fun place =>
    match scalars[place]? with
    | some s => [((order - s) % order, { place, plus := true : Match }), (s % order, { place, plus := false })]
    | none => []
  { centres := (both.mergeSort fun a b => a.1 ≤ b.1).toArray }

/-- The first index whose centre is `d` or more, or the size if there is none: a search by halves. -/
def Lookup.firstAtLeast (lookup : Lookup) (d : Nat) : Nat :=
  let rec go : Nat → Nat → Nat → Nat
    | 0, low, _ => low
    | fuel + 1, low, high =>
      if low ≥ high then low
      else
        let mid := (low + high) / 2
        match lookup.centres[mid]? with
        | some (centre, _) => if centre < d then go fuel (mid + 1) high else go fuel low mid
        | none => low
  go (lookup.centres.size + 1) 0 lookup.centres.size

/-- `matchAt`, by the lookup: the same answer for every pair of digests, the lowest place and +1 before −1
included. -/
def Lookup.matchAt (lookup : Lookup) (length z1 z0 : Nat) : Option Match :=
  let size := lookup.centres.size
  if size == 0 then none else
  let d := difference z1 z0
  let (least, greatest) := bounds length
  let at_ := lookup.firstAtLeast d
  let near := [size + at_ - 2, size + at_ - 1, at_, at_ + 1].filterMap fun i =>
    match lookup.centres[i % size]? with
    | some (centre, found) =>
      let u := min ((d + order - centre) % order) ((centre + order - d) % order)
      if least ≤ u && u ≤ greatest then some found else none
    | none => none
  near.foldl (init := none) fun best found =>
    match best with
    | none => some found
    | some b => if found.place < b.place || (found.place == b.place && found.plus && !b.plus) then some found else best

private def two : Sc := ⟨2, 0, 0, 0⟩

/-- `T`, `A` and `B` for the opening with the secret number `s` and the sign `plus`, at a position whose
digests are `z1` and `z0` (32 bytes each): the signature `(r, u)` with its type byte, and the two keys,
compressed. `none` if a key would be the point at infinity. Whether `T` has the position's length is for the
caller to have tested (`short?`), and for the script. -/
def items (z1 z0 : ByteArray) (s : Nat) (plus : Bool) : Option (ByteArray × ByteArray × ByteArray) := do
  guard (z1.size == 32 && z0.size == 32)
  let (z1, z0) := (Sc.ofBytes z1, Sc.ofBytes z0)
  let signed := Sc.negIf (if plus then 0 else 1) (Sc.ofBytes (Secp.toBE32 s))
  let t := Sc.add (Sc.mul two (Sc.add z0 (Sc.neg z1))) signed
  let u := Sc.negIf (Sc.isHigh t) t
  let c := Sc.mul signed (Sc.inv two)
  let rInverse := Sc.inv (Sc.ofBytes r32)
  let a ← SecpCt.publicPoint (Sc.mul (Sc.add c (Sc.neg z1)) rInverse)
  let b ← SecpCt.publicPoint (Sc.mul (Sc.neg (Sc.add c z0)) rInverse)
  return (Secp.Ecdsa.der (r32 ++ u.bytes) ++ ⟨#[0x01]⟩, a.compressed, b.compressed)

end Pqsb
end Winnow
