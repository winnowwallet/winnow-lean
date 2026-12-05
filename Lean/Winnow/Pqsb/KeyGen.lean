import Secp.Der
import SecpCt.Keys
import Winnow.Pqsb.LockScript

/-! # A lock's secrets, from its seed

A lock is 79 secret numbers and one ordinary key. Each number `s` is the second number of a signature
`(r, s)` with the lock's public first number; that signature with its type byte, 60 bytes, is the number's
opening, and the HASH160 of the opening is its commitment in the script.

A position passes when a number made from the transaction's digests lies within `reach` of `s` or of `−s`.
The paper asks that those 158 windows be apart, so that a position has at most one opening that passes. The
range the numbers may take, from `reach + 1` to half the order, is cut into 79 cells; each number is drawn in
the upper part of a cell of its own, which leaves more than twice the reach between it and the number of the
cell below. Which cell a pool place gets is a secret order of its own: the place of a commitment in the script
says nothing of how large its number is.

Everything is a function of the seed and the level:

    lock    = hash_Winnow/Pqsb/Lock(seed ‖ level)
    order   = a shuffle of the 79 cells, each step drawn from hash_Winnow/Pqsb/Order(lock ‖ ser32(step))
    s_j     = the cell's lowest number + (hash_Winnow/Pqsb/Scalar(lock ‖ ser32(j) ‖ 0) ‖ …(‖ 1)) mod its width
    key     = hash_Winnow/Pqsb/Key(lock ‖ ser32(n)) for the first n that gives a key

so a level has secrets of its own, and the same seed gives the same lock on every device.

The numbers are plain `Nat`s and nothing here runs in constant time. A lock's numbers are compared, sorted
and looked up by the search that spends it, which cannot be constant-time either (`Search.lean`); what they
protect is one coin, once. The ordinary key is a key like any other and goes through `SecpCt`.

`checkSetup` tests what the paper's `check_setup` tests, on the result and not on how it was made. -/

namespace Winnow
namespace Pqsb

/-- What only the owner of a lock knows. -/
structure Secrets where
  level : Level
  /-- The secret numbers, by pool place. -/
  scalars : Array Nat
  /-- The ordinary key, 32 bytes. -/
  key : ByteArray
  deriving Inhabited

/-- The opening of a secret number: the signature `(r, s)` in DER and the type byte for ALL. -/
def opening (s : Nat) : ByteArray := Secp.Ecdsa.der (r32 ++ Secp.toBE32 s) ++ ⟨#[0x01]⟩

/-- The tag of a secret number: the SHA-256 of its opening, whose RIPEMD-160 is its commitment. -/
def tagOf (s : Nat) : ByteArray := sha256 (opening s)

/-- The lock these secrets open; `none` if the ordinary key is no key. -/
def Secrets.lock (secrets : Secrets) : Option Lock := do
  guard (secrets.key.size == 32 && SecpCt.Sc.isKey secrets.key == 1)
  let point ← SecpCt.publicPoint (SecpCt.Sc.ofBytes secrets.key)
  return { level := secrets.level, commitments := secrets.scalars.map fun s => hash160 (opening s), key := point.compressed }

/-- The lowest number a lock may use, the width of a cell, and how many numbers of a cell may be drawn: all
but the lowest `2·reach + 1`. -/
def cells : Nat × Nat × Nat :=
  let lowest := reach + 1
  let width := (halfOrder - lowest + 1) / poolSize
  (lowest, width, width - (2 * reach + 1))

private def ser32 (n : Nat) : ByteArray := u32BE n.toUInt32

/-- The cells in the order the pool places get them: a shuffle from the last place down, each step choosing
among the places not yet settled. Sixteen bytes a step leave the choice as good as even. -/
def cellOrder (lock : ByteArray) : Array Nat := Id.run do
  let mut order := Array.range poolSize
  for step in [0:poolSize - 1] do
    let i := poolSize - 1 - step
    let drawn := Secp.fromBE ((taggedHash "Winnow/Pqsb/Order" (lock ++ ser32 step)).extract 0 16) % (i + 1)
    let (a, b) := (order[i]?.getD 0, order[drawn]?.getD 0)
    order := (order.setIfInBounds i b).setIfInBounds drawn a
  return order

/-- A lock's secrets from its 32-byte seed; `none` only if four hashes in a row are no key, which does not
happen. -/
def generate (seed : ByteArray) (level : Level) : Option Secrets := do
  guard (seed.size == 32)
  let lock := taggedHash "Winnow/Pqsb/Lock" (seed ++ ⟨#[level.bits.toUInt8]⟩)
  let (lowest, width, room) := cells
  let scalars := (cellOrder lock).mapIdx fun place cell =>
    let wide := taggedHash "Winnow/Pqsb/Scalar" (lock ++ ser32 place ++ ⟨#[0]⟩) ++
      taggedHash "Winnow/Pqsb/Scalar" (lock ++ ser32 place ++ ⟨#[1]⟩)
    lowest + cell * width + (2 * reach + 1) + Secp.fromBE wide % room
  let key ← (List.range 4).findSome? fun n =>
    let candidate := taggedHash "Winnow/Pqsb/Key" (lock ++ ser32 n)
    if SecpCt.Sc.isKey candidate == 1 then some candidate else none
  return { level, scalars, key }

/-- What the ordinary signature's secret number is made with: a function of the key, so that the same spend
signed twice is the same bytes. -/
def Secrets.aux (secrets : Secrets) : ByteArray := taggedHash "Winnow/Pqsb/Aux" secrets.key

/-- Whether secrets are fit to lock a coin: 79 numbers above the reach and no higher than half the order,
any two more than twice the reach apart, each opening 60 bytes, no two commitments the same, and a script of
this wallet's own that reads back as this lock. -/
def checkSetup (secrets : Secrets) : Bool :=
  let sorted := secrets.scalars.toList.mergeSort
  secrets.scalars.size == poolSize &&
  sorted.all (fun s => reach < s && s ≤ halfOrder) &&
  (sorted.zip (sorted.drop 1)).all (fun (low, high) => high - low > 2 * reach) &&
  secrets.scalars.all (fun s => (opening s).size == openingSize) &&
  match secrets.lock with
  | none => false
  | some lock =>
    lock.commitments.toList.eraseDups.length == poolSize && lock.wellFormed &&
    lock.script.size == scriptSize && recognise lock.script == some lock

end Pqsb
end Winnow
