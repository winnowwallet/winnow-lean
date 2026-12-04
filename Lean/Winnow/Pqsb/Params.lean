import Winnow.Bytes

/-! # A PQSB lock's numbers: its layout, its levels, and the lengths a signature must have

A PQSB lock (*Practical Quantum Safe Bitcoin*, Espresso Systems, 2026-12-04) is a P2WSH output whose script
holds a pool of hash commitments. A spend opens one commitment at each of the script's positions, and the
script tests, with ordinary signature checks, that a number made from the transaction's digests lies within a
fixed distance of the secret number behind the opening. Whoever knows every secret number tries transactions
until each position has one in reach; whoever has seen a spend knows nine of them, and must be much luckier.

This wallet builds one layout, the paper's lock with pins: 9 positions, a pool of 79 commitments and 4
pinned positions. A level names how many bits a forger's try is short by; the four levels differ in one
number, the length the first position asks of its signature.

Everything here is public. The numbers are plain `Nat`s: nothing in this file is a secret. -/

namespace Winnow
namespace Pqsb

/-- The positions of a lock: how many openings a spend shows. -/
def positions : Nat := 9
/-- The commitments in a lock's script. -/
def poolSize : Nat := 79
/-- The first positions, each of which takes a second commitment out of the pool by its tag. -/
def pins : Nat := 4
/-- The length, type byte included, of the signature T at every position but the first. -/
def looseLength : Nat := 59
/-- The length of an opening: a signature whose two numbers take 21 and 32 bytes, and its type byte. -/
def openingSize : Nat := 60

/-- How hard one try is for a forger who holds the openings and tags of one spend: at most 2^-64.09, 2^-72.09,
2^-80.09 and 2^-88.09 (the paper's bound, with the 120 arrangements a published spend leaves). -/
inductive Level where
  | l64 | l72 | l80 | l88
  deriving BEq, Repr, Inhabited, DecidableEq

namespace Level

def all : List Level := [.l64, .l72, .l80, .l88]

def bits : Level → Nat
  | .l64 => 64 | .l72 => 72 | .l80 => 80 | .l88 => 88

def ofBits? (n : Nat) : Option Level := all.find? (·.bits == n)

/-- The length the first position asks of T: a byte less for each eight bits of the level. -/
def firstLength : Level → Nat
  | .l64 => 58 | .l72 => 57 | .l80 => 56 | .l88 => 55

/-- The transactions a signer expects to try, as a hundred times the power of two: 2^15.79 at level 64, and
eight more bits for each level after it (the paper's figure, which counts the solutions a signer drops for
leaving a forger more than 120 arrangements). -/
def logTries : Level → Nat
  | .l64 => 1579 | .l72 => 2379 | .l80 => 3179 | .l88 => 3979

end Level

/-- The length of T at each position, the strictest first. -/
def lengths (level : Level) : Array Nat :=
  #[level.firstLength] ++ Array.replicate (positions - 1) looseLength

/-- The first number of every signature a lock's script checks, 21 bytes: the x coordinate of G/2, the point
whose multiple by two is the generator. It is short by nature, not by search, which is what leaves room in a
signature of 59 bytes for a second number of 31. -/
def r : ByteArray :=
  ⟨#[0x3b, 0x78, 0xce, 0x56, 0x3f, 0x89, 0xa0, 0xed, 0x94, 0x14, 0xf5, 0xaa, 0x28, 0xad, 0x0d, 0x96, 0xd6, 0x79,
     0x5f, 0x9c, 0x63]⟩

/-- `r` as the 32 bytes of a number below the curve's order. -/
def r32 : ByteArray := ⟨Array.replicate 11 0⟩ ++ r

/-- The number of points on the curve. -/
def order : Nat := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141

/-- The largest second number a signature may carry and be relayed: half the order, rounded down. -/
def halfOrder : Nat := (order - 1) / 2

/-- The second numbers `u` for which a signature `(r, u)` with its type byte is exactly `length` bytes, as the
least and the greatest. The sequence takes 2 bytes, `r` with its header 23, the header of `u` 2 and the type
byte 1, which leaves `length − 28` for `u` as DER writes it: no zero bytes in front, but for one where the
first bit would otherwise read as a sign. So `u` is a number of `8b − 1` bits at most and `8b − 8` at least,
for `b = length − 28`. -/
def bounds (length : Nat) : Nat × Nat :=
  let b := length - 28
  (2 ^ (8 * b - 9), 2 ^ (8 * b - 1) - 1)

/-- How far a digest's number may lie from a secret number at the loosest position: the greatest `u` of a
signature of 59 bytes. A lock's secret numbers are kept further apart than twice this. -/
def reach : Nat := (bounds looseLength).2

/-- The most arrangements a spend may leave a forger and be published: the orders of the openings at the
positions that have no pin. -/
def cutoff : Nat := 120

/-- A number as a script reads one off the stack: nothing for zero, else its bytes from the least, with one
more where the last would read as a sign. -/
def numberBytes (n : Nat) : ByteArray :=
  let rec digits : Nat → Nat → ByteArray → ByteArray
    | 0, _, acc => acc
    | fuel + 1, m, acc => if m == 0 then acc else digits fuel (m / 256) (acc.push (m % 256).toUInt8)
  let body := digits 9 n .empty
  match body.data.back? with
  | some top => if top &&& 0x80 != 0 then body.push 0 else body
  | none => body

end Pqsb
end Winnow
