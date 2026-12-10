import Winnow.Pqsb.LockScript

/-! # The lock with tags over groups: its numbers, its script, its witness and its pool rule

The second layout of a PQSB lock, beside the lock with pins (`Params.lean`, `LockScript.lean`): SegWit PQSB as
the paper's update of 2026-12-07 gives it (*Practical Quantum Safe Bitcoin*, Espresso Systems, section
"PQSB-segwit" and the appendix "PQSB-segwit implementation"), 8 positions over a pool of 113 commitments, with
3 tags that each cover a group of two or three positions. Upstream calls it `AllBlCllllf 422`. The lock with
pins is untouched by this file: its script, its secrets and its records are what they were.

    <C_113> … <C_1>                      the pool: 113 commitments, the first on top
    tag 1:      <143> ROLL <119> ROLL <115> ROLL      the numbers of positions 7, 2 and 1
                3DUP SUB SUB ROLL                      w7 − w2 + w1 takes a commitment out of the pool
                <155> ROLL RIPEMD160 EQUALVERIFY       and it is opened by its tag
    positions 1, 2:   ROLL <115|117> PICK HASH160 EQUALVERIFY
    tag 2:      <134> ROLL <120> ROLL 2DUP SUB ABS ROLL <149> ROLL RIPEMD160 EQUALVERIFY      |w6 − w3|
    position 3:       ROLL <120> PICK HASH160 EQUALVERIFY
    tag 3:      <127> ROLL <123> ROLL 2DUP SUB ABS ROLL <145> ROLL RIPEMD160 EQUALVERIFY      |w5 − w4|
    positions 4 to 7: ROLL <123|125|127|129> PICK HASH160 EQUALVERIFY
    position 8:       <131> ROLL ROLL <132> PICK HASH160 EQUALVERIFY
    51 × OP_2DROP                        the 102 commitments nobody took
    for each position, its length D: the eleven operations of the lock with pins' positions
    <ordinary key> OP_CHECKSIG

2,686 bytes and 201 operations. The witness, from the bottom: the ordinary signature, the three tags, then for
the positions from the last to the first `T A opening B number`, then the script: 45 items.

A commitment is the HASH160 of an opening and the tag of an opening is its SHA-256, as in the lock with pins.
What is new is what a tag is asked for. A position's number `w` is a raw depth on the stack: how deep its
commitment lies in the pool when it is taken, and the numbers still above the pool at that moment. The
numbers of a group are joined into one, and the joined number takes a further commitment out of the pool,
which the group's tag must open. A forger who moves a group's openings to other positions changes the group's
numbers, and needs the tag of whatever the joined number then points at; it has the three tags of one spend.

`run` is the pool rule as a check, `solveTags` the signer's search for three tags that fit (not every choice
of eight openings has them), `placesOf` what a spend's numbers took, read as the script reads them, and
`arrangements` in how many ways the script would take a spend's openings and tags from someone who holds
nothing else. A spend is published only if that is 1 (`cap`).

The script's depths and the pool rule are the paper's. The order in which `solveTags` tries tags is upstream's
(`qsb2/p2wsh_tags.py`, MIT licence, © 2026 Espresso Systems), so that the same eight openings get the same
tags here as there; pqsb-test holds this file to that implementation's answers.

Nothing here is secret: commitments, a public key, and what a spend publishes. -/

namespace Winnow
namespace Pqsb
namespace Tags
open Script

/-- The positions of a lock with tags. -/
def positions : Nat := 8
/-- The commitments in its script. -/
def poolSize : Nat := 113
/-- The groups, each with a tag. -/
def groups : Nat := 3
/-- The most arrangements a spend may leave a forger and be published. -/
def cap : Nat := 1
/-- The length of every lock's script. -/
def scriptSize : Nat := 2686

/-- The length of T at each position, the strictest first: the level's first length (the same byte for each
eight bits as in the lock with pins), then seven of 59. -/
def lengths (level : Level) : Array Nat :=
  #[level.firstLength] ++ Array.replicate (positions - 1) looseLength

/-- The transactions a signer expects to try, as a hundred times the power of two: 2^11.46 at level 64 and
eight more bits for each level after it. The paper's figure: one over `(113)_8 · ∏ a_ℓ · 0.3274`, the last
being the part of the signer's solutions that have tags and leave one arrangement, from 60,000 draws. -/
def logTries : Level → Nat
  | .l64 => 1146 | .l72 => 1946 | .l80 => 2746 | .l88 => 3546

/-- A lock with tags as its script shows it. -/
structure Lock where
  level : Level
  /-- The pool, 113 commitments of 20 bytes, the one on top of the stack first. -/
  commitments : Array ByteArray
  /-- The ordinary key the last check is made under, 33 bytes. -/
  key : ByteArray
  deriving Inhabited

instance : BEq Lock := ⟨fun a b => a.level == b.level && a.commitments == b.commitments && a.key == b.key⟩

def Lock.wellFormed (lock : Lock) : Bool :=
  lock.commitments.size == poolSize && lock.commitments.all (·.size == 20) && lock.key.size == 33

/-- A step of the selection: a number pushed, or an operation. -/
private inductive Step where
  | n (value : Nat)
  | op (code : UInt8)

/-- The tag checks and the lookups, as the paper's appendix writes them. Each fixed depth is the pool as it
then is, the numbers above it, and the place of the item below. -/
private def selection : List Step :=
  let lookup (depth : Nat) : List Step := [.op Op.roll, .n depth, .op Op.pick, .op Op.hash160, .op Op.equalVerify]
  let opened (depth : Nat) : List Step := [.op Op.roll, .n depth, .op Op.roll, .op Op.ripemd160, .op Op.equalVerify]
  [.n 143, .op Op.roll, .n 119, .op Op.roll, .n 115, .op Op.roll, .op Op.threeDup, .op Op.sub, .op Op.sub] ++ opened 155 ++
  lookup 115 ++ lookup 117 ++
  [.n 134, .op Op.roll, .n 120, .op Op.roll, .op Op.twoDup, .op Op.sub, .op Op.abs] ++ opened 149 ++
  lookup 120 ++
  [.n 127, .op Op.roll, .n 123, .op Op.roll, .op Op.twoDup, .op Op.sub, .op Op.abs] ++ opened 145 ++
  lookup 123 ++ lookup 125 ++ lookup 127 ++ lookup 129 ++
  [.n 131, .op Op.roll] ++ lookup 132

/-- The script. -/
def Lock.script (lock : Lock) : ByteArray := Id.run do
  let mut s := Script.empty
  for c in lock.commitments.reverse do s := s.appendPush c
  for step in selection do
    s := match step with
      | .n value => s.appendScriptNumber value
      | .op code => s.appendOpcode code
  for _ in [0:(poolSize - positions - groups) / 2] do s := s.appendOpcode Op.twoDrop
  for length in lengths lock.level do
    s := ((s.appendOpcode Op.over).appendScriptNumber 3).appendOpcode Op.pick |>.appendOpcode Op.checkSigVerify
    s := (s.appendScriptNumber 3).appendOpcode Op.pick |>.appendOpcode Op.size
    s := (s.appendScriptNumber length).appendOpcode Op.equalVerify |>.appendOpcode Op.over |>.appendOpcode Op.checkSigVerify
    s := s.appendOpcode Op.codeSeparator |>.appendOpcode Op.checkSigVerify |>.appendOpcode Op.checkSigVerify
  return ((s.appendPush lock.key).appendOpcode Op.checkSig).bytes

/-- The 32 bytes a lock's output pays: the SHA-256 of its script. -/
def Lock.program (lock : Lock) : ByteArray := sha256 lock.script

/-- The output script of a lock: version 0 and the program. -/
def Lock.scriptPubKey (lock : Lock) : ByteArray := ⟨#[0x00, 0x20]⟩ ++ lock.program

/-- The lock with tags a script is the script of, if it is one: read where a lock's script has its parts,
built again at each level, and the same bytes. A script of the lock with pins is never one (it is 1,985
bytes), nor the other way round. -/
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

/-- Where in the script each digest's script code begins: the whole script, and just after each of the eight
OP_CODESEPARATORs. -/
def Lock.codeStarts (lock : Lock) : Array Nat := Id.run do
  let first := lock.script.size - 35 - 15 * positions
  let mut starts := #[0]
  for i in [0:positions] do starts := starts.push (first + 15 * i + 13)
  return starts

/-! ## The witness -/

/-- What a spend shows at one position. -/
structure Opened where
  /-- The position's number: how deep its commitment lies on the stack when it is taken. -/
  number : Nat
  /-- The opening: a signature of 60 bytes with the lock's first number and a secret second one. -/
  opening : ByteArray
  a : ByteArray
  b : ByteArray
  /-- The signature whose length is the test. -/
  t : ByteArray
  deriving Inhabited

instance : BEq Opened := ⟨fun x y => x.number == y.number && x.opening == y.opening && x.a == y.a && x.b == y.b &&
  x.t == y.t⟩

/-- The witness of a spend: the ordinary signature at the bottom, the tags of groups 1, 2 and 3, the
positions from the last to the first, and the script. -/
def witness (ordinary : ByteArray) (tags : Array ByteArray) (opened : Array Opened) (script : ByteArray) :
    Array ByteArray :=
  #[ordinary] ++ tags ++ (opened.reverse.flatMap fun o => #[o.t, o.a, o.opening, o.b, numberBytes o.number]) ++ #[script]

/-- How many items a spend's witness has, the script among them. -/
def witnessItems : Nat := 1 + groups + 5 * positions + 1

/-- A witness of this layout, taken apart: the ordinary signature, the tags, the positions from the first, the
script. Only the shape is read. -/
def readWitness (items : Array ByteArray) : Option (ByteArray × Array ByteArray × Array Opened × ByteArray) := do
  guard (items.size == witnessItems)
  let ordinary ← items[0]?
  let script ← items.back?
  let mut opened : Array Opened := #[]
  for step in [0:positions] do
    let at_ := 1 + groups + 5 * step
    opened := opened.push
      { number := ← indexOf? (← items[at_ + 4]?), opening := ← items[at_ + 2]?, a := ← items[at_ + 1]?,
        b := ← items[at_ + 3]?, t := ← items[at_]? }
  return (ordinary, items.extract 1 (1 + groups), opened.reverse, script)

/-! ## The pool rule

A pool place is a commitment's rank in the pool as the script pushes it: place 0 is on top. Positions and
groups are counted from 0 here: the paper's position 1 is position 0. -/

/-- What the selection does, in the script's order. -/
inductive Event where
  /-- A group's tag is checked: its joined number, less the `above` numbers that lie over the pool, is the
  depth of the commitment the tag opens. -/
  | tag (group above : Nat)
  /-- A position takes its commitment, `above` numbers lying over the pool; `closes` names the group whose
  last number this is, from where the group's joined number is known. -/
  | look (position above : Nat) (closes : Option Nat)
  deriving BEq, Repr, Inhabited

def schedule : List Event :=
  [.tag 0 3, .look 0 2 none, .look 1 1 none, .tag 1 3, .look 2 2 none, .tag 2 4, .look 3 3 none,
   .look 4 2 (some 2), .look 5 1 (some 1), .look 6 0 (some 0), .look 7 0 none]

/-- A group's joined number for the positions' numbers `w`: `w7 − w2 + w1`, `|w6 − w3|` and `|w5 − w4|` in the
paper's counting. -/
def joined (group : Nat) (w : Array Nat) : Int :=
  let at_ (i : Nat) : Int := Int.ofNat (w[i]?.getD 0)
  match group with
  | 0 => at_ 6 - at_ 1 + at_ 0
  | 1 => Int.ofNat (at_ 5 - at_ 2).natAbs
  | _ => Int.ofNat (at_ 4 - at_ 3).natAbs

/-- The pool rule as a check: the positions' numbers when position `i` opens the commitment at place
`entries[i]` and group `g`'s tag is that of place `tags[g]`, out of a pool of `pool`; `none` when a place is
not in the pool when it is wanted, or a group's joined number does not point at its tag. -/
def run (pool : Nat) (entries tags : Array Nat) : Option (Array Nat) := do
  let mut left := List.range pool
  let mut aims : Array Int := Array.replicate groups 0
  let mut w := Array.replicate positions 0
  for event in schedule do
    match event with
    | .tag g above =>
      let wanted ← tags[g]?
      let depth ← left.findIdx? (· == wanted)
      aims := aims.setIfInBounds g (Int.ofNat (depth + above))
      left := left.eraseIdx depth
    | .look p above closes =>
      let wanted ← entries[p]?
      let depth ← left.findIdx? (· == wanted)
      w := w.setIfInBounds p (depth + above)
      left := left.eraseIdx depth
      if let some g := closes then guard (some (joined g w) == aims[g]?)
  return w

/-- The places a spend's numbers take from a pool of `pool`, read as the script reads them: what each position
opens, and what each group's tag opens. `none` for a number that points above or below the pool. -/
def placesOf (pool : Nat) (w : Array Nat) : Option (Array Nat × Array Nat) := do
  guard (w.size == positions)
  let mut left := List.range pool
  let mut entries := Array.replicate positions 0
  let mut tags := Array.replicate groups 0
  for event in schedule do
    match event with
    | .tag g above =>
      let aim := joined g w
      guard (aim ≥ Int.ofNat above)
      let depth := aim.toNat - above
      tags := tags.setIfInBounds g (← left[depth]?)
      left := left.eraseIdx depth
    | .look p above _ =>
      let number ← w[p]?
      guard (number ≥ above)
      entries := entries.setIfInBounds p (← left[number - above]?)
      left := left.eraseIdx (number - above)
  return (entries, tags)

/-- The candidates for the last group's tag, whose two lookups follow it with no other tag between: taking
the tag out of the pool moves a lookup's number by one exactly when the tag lies above the lookup's entry, so
each of the four cases of which numbers move names one place, and it is a candidate if it lies as the case
says. -/
private def lastCandidates (entries : Array Nat) (left : List Nat) (above : Nat) : List Nat :=
  match entries[3]?, entries[4]? with
  | some e3, some e4 =>
    match left.findIdx? (· == e3) with
    | none => []
    | some r3 =>
      match (left.eraseIdx r3).findIdx? (· == e4) with
      | none => []
      | some r4 =>
        [0, 1, 2, 3].filterMap fun mask =>
          let w4 : Int := Int.ofNat r4 - Int.ofNat (mask % 2) + 2
          let w3 : Int := Int.ofNat r3 - Int.ofNat (mask / 2) + 3
          let aim : Int := Int.ofNat (w4 - w3).natAbs - Int.ofNat above
          if aim < 0 then none
          else match left[aim.toNat]? with
            | some t =>
              if !entries.contains t && decide (t < e4) == (mask % 2 == 1) && decide (t < e3) == (mask / 2 == 1) then some t
              else none
            | none => none
  | _, _ => []

private def solveFrom (entries : Array Nat) :
    List Event → List Nat → Array Int → Array Nat → Array Nat → Option (Array Nat × Array Nat)
  | [], _, _, w, tags => some (tags, w)
  | .tag g above :: rest, left, aims, w, tags =>
    let candidates := if g == 2 then lastCandidates entries left above else left.filter (!entries.contains ·)
    candidates.findSome? fun t =>
      match left.findIdx? (· == t) with
      | some depth =>
        solveFrom entries rest (left.eraseIdx depth) (aims.setIfInBounds g (Int.ofNat (depth + above))) w
          (tags.setIfInBounds g t)
      | none => none
  | .look p above closes :: rest, left, aims, w, tags =>
    match entries[p]? with
    | none => none
    | some wanted =>
      match left.findIdx? (· == wanted) with
      | none => none
      | some depth =>
        let w := w.setIfInBounds p (depth + above)
        let fits := match closes with
          | some g => some (joined g w) == aims[g]?
          | none => true
        if fits then solveFrom entries rest (left.eraseIdx depth) aims w tags else none

/-- The signer's tags for openings by position: the place of each group's tag and the positions' numbers, the
first found in a fixed order, or `none` when no three places outside the openings fit. For the first two
groups every place left in the pool is tried, the highest in the pool first; for the last, the four cases of
`lastCandidates`. -/
def solveTags (pool : Nat) (entries : Array Nat) : Option (Array Nat × Array Nat) :=
  if entries.size != positions then none
  else solveFrom entries schedule (List.range pool) (Array.replicate groups 0) (Array.replicate positions 0)
    (Array.replicate groups 0)

private def countFrom (opens tags : List Nat) (most : Nat) :
    List Event → List Nat → List Nat → List Nat → Array Int → Array Nat → Nat → Nat
  | [], _, _, _, _, _, found => found + 1
  | .tag g above :: rest, left, usedOpens, usedTags, aims, w, found =>
    tags.foldl (init := found) fun found t =>
      if found > most || usedTags.contains t then found
      else match left.findIdx? (· == t) with
        | some depth =>
          countFrom opens tags most rest (left.eraseIdx depth) usedOpens (t :: usedTags)
            (aims.setIfInBounds g (Int.ofNat (depth + above))) w found
        | none => found
  | .look p above closes :: rest, left, usedOpens, usedTags, aims, w, found =>
    opens.foldl (init := found) fun found o =>
      if found > most || usedOpens.contains o then found
      else match left.findIdx? (· == o) with
        | some depth =>
          let w := w.setIfInBounds p (depth + above)
          let fits := match closes with
            | some g => some (joined g w) == aims[g]?
            | none => true
          if fits then countFrom opens tags most rest (left.eraseIdx depth) (o :: usedOpens) usedTags aims w found
          else found
        | none => found

/-- In how many ways the script would take a spend's openings and tags from someone who holds only what the
spend shows: the pairs of an order of the openings of the places in `opens` over the positions and an aim of
the tags of the places in `tags` at the groups that the pool rule accepts, counted up to `most + 1`. Every
opening is needed at a position, so no opening's own tag is to spare for a group. The spend itself is one of
them: never 0 for a spend the script took. -/
def arrangements (pool : Nat) (opens tags : Array Nat) (most : Nat := 1000000) : Nat :=
  countFrom opens.toList tags.toList most schedule (List.range pool) [] [] (Array.replicate groups 0)
    (Array.replicate positions 0) 0

end Tags
end Pqsb
end Winnow
