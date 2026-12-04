import Winnow.Pqsb.Params
import Winnow.Crypto
import Winnow.Tx.Script

/-! # A PQSB lock's script and witness, written and read back

The script of the paper's lock with pins, byte for byte what the two mainnet spends of it carry (pqsb-test
rebuilds both), and the witness that satisfies it.

    <C_79> … <C_1>                       the pool: 79 commitments, the first on top
    for each position i, the first four pinned:
        pinned:    <depth> OP_PICK       copy the index, which the pin needs again
        otherwise: <depth> OP_ROLL       take the index
        OP_ROLL                          take the commitment at that depth out of the pool
        <depth> OP_PICK OP_HASH160 OP_EQUALVERIFY      the opening hashes to it
        pinned:    <depth> OP_ROLL [<i> OP_ADD] OP_ROLL   take the commitment now i places below as well
                   <depth> OP_ROLL OP_RIPEMD160 OP_EQUALVERIFY   and it is opened by its tag
    33 × OP_2DROP                        the 66 commitments nobody took
    for each position, its length D:
        OP_OVER 3 OP_PICK OP_CHECKSIGVERIFY            the opening under key A, digest z1
        3 OP_PICK OP_SIZE <D> OP_EQUALVERIFY           T is exactly D bytes
        OP_OVER OP_CHECKSIGVERIFY                      T under key B, digest z1
        OP_CODESEPARATOR
        OP_CHECKSIGVERIFY                              the opening under key B, digest z0
        OP_CHECKSIGVERIFY                              T under key A, digest z0
    <ordinary key> OP_CHECKSIG

1,985 bytes and 201 operations, the most a script may have. The witness, from the bottom: the ordinary
signature, then for the positions from the last to the first `[tag] T A opening B index`, then the script.

A commitment is the HASH160 of an opening, and the tag of an opening is its SHA-256: the RIPEMD-160 of a tag
is the commitment, so a tag takes a commitment out of the pool without showing the opening behind it. That is
what a pin is for. A forger who saw a spend holds its nine openings and may try them at the positions in any
order; a pinned position also needs the tag of its opening's neighbour in the pool, and the forger has four
tags. `arrangements` counts the orders that leaves, and `picks` is what the signer shows.

Nothing here is secret: commitments, a public key, and what a spend publishes. -/

namespace Winnow
namespace Pqsb
open Script

/-- A lock as its script shows it. -/
structure Lock where
  level : Level
  /-- The pool, 79 commitments of 20 bytes, the one on top of the stack first. -/
  commitments : Array ByteArray
  /-- The ordinary key the last check is made under, 33 bytes. -/
  key : ByteArray
  deriving Inhabited

instance : BEq Lock := ⟨fun a b => a.level == b.level && a.commitments == b.commitments && a.key == b.key⟩

/-- Whether the parts have the sizes a script is built from. -/
def Lock.wellFormed (lock : Lock) : Bool :=
  lock.commitments.size == poolSize && lock.commitments.all (·.size == 20) && lock.key.size == 33

/-- The length of every lock's script. -/
def scriptSize : Nat := 1985

private def ops (s : Script) (codes : List UInt8) : Script := codes.foldl Script.appendOpcode s

/-- The script. Each depth is counted from what lies above the item when it is fetched: the commitments left
in the pool, the four items each earlier position leaves for its checks, and the items of the position's own
group above it. -/
def Lock.script (lock : Lock) : ByteArray := Id.run do
  let mut s := Script.empty
  for c in lock.commitments.reverse do s := s.appendPush c
  let mut pool := lock.commitments.size
  for i in [0:positions] do
    let under := pool + 4 * i
    if i < pins then
      s := ops (s.appendScriptNumber under) [Op.pick, Op.roll]
      s := ops (s.appendScriptNumber (under + 2)) [Op.pick, Op.hash160, Op.equalVerify]
      s := ops (s.appendScriptNumber (under - 1)) [Op.roll]
      if i > 0 then s := ops (s.appendScriptNumber i) [Op.add]
      s := ops s [Op.roll]
      s := ops (s.appendScriptNumber (under + 3)) [Op.roll, Op.ripemd160, Op.equalVerify]
      pool := pool - 2
    else
      s := ops (s.appendScriptNumber under) [Op.roll, Op.roll]
      s := ops (s.appendScriptNumber (under + 1)) [Op.pick, Op.hash160, Op.equalVerify]
      pool := pool - 1
  for _ in [0:pool / 2] do s := ops s [Op.twoDrop]
  for length in lengths lock.level do
    s := ops ((ops s [Op.over]).appendScriptNumber 3) [Op.pick, Op.checkSigVerify]
    s := ops (s.appendScriptNumber 3) [Op.pick, Op.size]
    s := ops (s.appendScriptNumber length) [Op.equalVerify, Op.over, Op.checkSigVerify]
    s := ops s [Op.codeSeparator, Op.checkSigVerify, Op.checkSigVerify]
  return (ops (s.appendPush lock.key) [Op.checkSig]).bytes

/-- The 32 bytes a lock's output pays: the SHA-256 of its script. -/
def Lock.program (lock : Lock) : ByteArray := sha256 lock.script

/-- The output script of a lock: version 0 and the program. -/
def Lock.scriptPubKey (lock : Lock) : ByteArray := ⟨#[0x00, 0x20]⟩ ++ lock.program

/-- The lock a script is the script of, if it is one: the commitments and the key are read where a lock's
script has them, and the script built again from them, at each level in turn, must be the same bytes. So a
script is recognised exactly when this wallet would have written it. -/
def recognise (script : ByteArray) : Option Lock := do
  guard (script.size == scriptSize)
  let mut pushed : Array ByteArray := #[]
  for i in [0:poolSize] do
    guard (script.data[21 * i]? == some 20)
    pushed := pushed.push (script.extract (21 * i + 1) (21 * i + 21))
  let key := script.extract (script.size - 34) (script.size - 1)
  Level.all.findSome? fun level =>
    let lock : Lock := { level, commitments := pushed.reverse, key }
    if lock.wellFormed && lock.script == script then some lock else none

/-- Where in the script each digest's script code begins: the whole script for the first, and just after each
OP_CODESEPARATOR for the ten that follow it, one more than a lock has positions. -/
def Lock.codeStarts (lock : Lock) : Array Nat := Id.run do
  let size := lock.script.size
  -- every position's checks are 15 bytes that end two bytes after its OP_CODESEPARATOR; the key and the
  -- last check are the 35 bytes after them
  let first := size - 35 - 15 * positions
  let mut starts := #[0]
  for i in [0:positions] do starts := starts.push (first + 15 * i + 13)
  return starts

/-! ## The witness -/

/-- What a spend shows at one position. -/
structure Opened where
  /-- How deep the position's commitment lies among those left in the pool when it is taken. -/
  index : Nat
  /-- The opening: a signature of 60 bytes with the lock's first number and a secret second one. -/
  opening : ByteArray
  /-- The two keys the position's four checks are made under, 33 bytes each. -/
  a : ByteArray
  b : ByteArray
  /-- The signature whose length is the test. -/
  t : ByteArray
  /-- At a pinned position, the tag of the commitment the pin takes. -/
  tag : Option ByteArray := none
  deriving Inhabited

instance : BEq Opened := ⟨fun x y => x.index == y.index && x.opening == y.opening && x.a == y.a && x.b == y.b &&
  x.t == y.t && x.tag == y.tag⟩

/-- The witness of a spend: the ordinary signature at the bottom, the positions from the last to the first,
and the script. -/
def witness (ordinary : ByteArray) (opened : Array Opened) (script : ByteArray) : Array ByteArray :=
  let groups := opened.reverse.flatMap fun o =>
    (match o.tag with | some tag => #[tag] | none => #[]) ++ #[o.t, o.a, o.opening, o.b, numberBytes o.index]
  #[ordinary] ++ groups ++ #[script]

/-- How many items a spend's witness has, the script among them. -/
def witnessItems : Nat := 1 + 5 * positions + pins + 1

/-- An index as a witness carries one: nothing for zero, one byte up to 127. No pool is deeper. -/
def indexOf? (item : ByteArray) : Option Nat :=
  match item.data with
  | #[] => some 0
  | #[x] => if 1 ≤ x && x < 0x80 then some x.toNat else none
  | _ => none

/-- A witness of this layout, taken apart: the ordinary signature, the positions from the first, the script.
Only the shape is read: whether the parts satisfy the script is the interpreter's question. -/
def readWitness (items : Array ByteArray) : Option (ByteArray × Array Opened × ByteArray) := do
  guard (items.size == witnessItems)
  let ordinary ← items[0]?
  let script ← items.back?
  let mut at_ := 1
  let mut opened : Array Opened := #[]
  for step in [0:positions] do
    let pinned := positions - 1 - step < pins
    let mut tag := none
    if pinned then
      tag := some (← items[at_]?)
      at_ := at_ + 1
    let index ← indexOf? (← items[at_ + 4]?)
    opened := opened.push
      { index, opening := ← items[at_ + 2]?, a := ← items[at_ + 1]?, b := ← items[at_ + 3]?, t := ← items[at_]?, tag }
    at_ := at_ + 5
  return (ordinary, opened.reverse, script)

/-! ## The picks and the pins

A pool place is a commitment's rank in the pool as the script pushes it: place 0 is on top. -/

/-- What the script takes for a choice of commitments. -/
structure Picks where
  /-- The index each position shows. -/
  indexes : Array Nat
  /-- The place each pin takes, whose tag the pinned position shows. -/
  pinned : Array Nat
  deriving BEq, Repr, Inhabited

/-- The indexes and the pins' places when position `i` opens the commitment at place `entries[i]`, as the
script takes them from a pool of `pool`; `none` when a place is taken twice, a pin finds nothing that far
below, or a pin would take a commitment a later position opens. -/
def picks (pool : Nat) (entries : Array Nat) : Option Picks := do
  let mut left := List.range pool
  let mut indexes := #[]
  let mut pinned := #[]
  for i in [0:entries.size] do
    let entry ← entries[i]?
    let depth ← left.findIdx? (· == entry)
    left := left.eraseIdx depth
    indexes := indexes.push depth
    if i < pins then
      let place ← left[depth + i]?
      guard !((entries.extract (i + 1) entries.size).contains place)
      left := left.eraseIdx (depth + i)
      pinned := pinned.push place
  return { indexes, pinned }

/-- The places a spend's indexes take from a pool of `pool`, read as the script reads them: what each
position opens, and what each pin takes. `none` for an index deeper than the pool. -/
def placesOf (pool : Nat) (indexes : Array Nat) : Option (Array Nat × Array Nat) := do
  let mut left := List.range pool
  let mut entries := #[]
  let mut pinned := #[]
  for i in [0:indexes.size] do
    let depth ← indexes[i]?
    entries := entries.push (← left[depth]?)
    left := left.eraseIdx depth
    if i < pins then
      pinned := pinned.push (← left[depth + i]?)
      left := left.eraseIdx (depth + i)
  return (entries, pinned)

private def factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factorial n

/-- The place `skip` places below `gate` among those of a pool of `pool` that are not `gone`. -/
private def below (pool : Nat) (gone : List Nat) (gate skip : Nat) : Option Nat :=
  ((List.range pool).filter fun place => place > gate && !gone.contains place)[skip]?

/-- The orders with `left` pinned positions still to fill, the gates in `used` already placed and the tags of
`shown` already spent on them. -/
private def orders (pool : Nat) (gates tags : List Nat) : Nat → List Nat → List Nat → Nat
  | 0, _, _ => factorial (gates.length - pins)
  | left + 1, used, shown =>
    (gates.filter (!used.contains ·)).foldl (init := 0) fun total gate =>
      match below pool (used ++ shown) gate (pins - (left + 1)) with
      | some place =>
        if tags.contains place && !shown.contains place then total + orders pool gates tags left (gate :: used) (place :: shown)
        else total
      | none => total

/-- In how many orders the script would take a spend's openings from someone who holds only what the spend
shows: the openings of the places in `gates` and the tags of the places in `tags`. Every opening is needed at
a position, so no opening's own tag is to spare for a pin; a pinned position can be filled only by an opening
whose pin lands on one of the spend's tags, and the positions without a pin take the rest in any order.
Never fewer than 120 for a spend of this layout, the orders of its five positions without a pin. -/
def arrangements (pool : Nat) (gates tags : Array Nat) : Nat :=
  orders pool gates.toList tags.toList pins [] []

end Pqsb
end Winnow
