import Winnow.Pqsb.Spend
import Winnow.Pqsb.TagScript

/-! # A lock with tags: its secrets, its spend, and the spend checked from what the chain shows

What `KeyGen.lean`, `Verify.lean` and `Spend.lean` are to the lock with pins, for the lock with tags over
groups (`TagScript.lean`). The distance test, the items that show it passed, the transaction of a try and the
order of the tries are the same and are used from there; what differs is the pool (113 numbers), what a
solution must have beyond an opening at every position (three tags that fit, and one arrangement), and the
witness.

**Secrets.** 113 numbers and an ordinary key from a seed, as `KeyGen.lean` makes 79, under names of their own:

    lock    = hash_Winnow/Pqsb/Tags/Lock(seed ‖ level)
    order   = a shuffle of the 113 cells, each step drawn from hash_Winnow/Pqsb/Tags/Order(lock ‖ ser32(step))
    s_j     = the cell's lowest number + 2·reach + 1 + (hash_Winnow/Pqsb/Tags/Scalar(lock ‖ ser32(j) ‖ 0) ‖ …(‖ 1)) mod room
    key     = hash_Winnow/Pqsb/Tags/Key(lock ‖ ser32(n)) for the first n that gives a key

so the same seed gives a lock with pins and a lock with tags that share nothing.

**A solution.** A transaction is a solution when each position has its opening, no commitment is used twice,
three tags fit (`solveTags`) and the spend would leave a forger one arrangement (`arrangements`, `cap`). About
a third of the transactions that have their eight openings pass the last two, by the paper's count. The spend
is the first solution in the order of `Spend.lean`.

**Checked.** `sign` assembles the witness and then checks the whole transaction as a stranger would
(`verifySpend`, `checkSpend`): run by the interpreter, within the relay limits, recognised as this very lock,
`T` of exactly the level's lengths with the lock's first number, tags of 32 bytes, and one arrangement. -/

namespace Winnow
namespace Pqsb
namespace Tags

/-! ## Secrets -/

/-- What only the owner of a lock with tags knows. -/
structure Secrets where
  level : Level
  /-- The secret numbers, by pool place. -/
  scalars : Array Nat
  /-- The ordinary key, 32 bytes. -/
  key : ByteArray
  deriving Inhabited

/-- The lock these secrets open; `none` if the ordinary key is no key. -/
def Secrets.lock (secrets : Secrets) : Option Lock := do
  guard (secrets.key.size == 32 && SecpCt.Sc.isKey secrets.key == 1)
  let point ← SecpCt.publicPoint (SecpCt.Sc.ofBytes secrets.key)
  return { level := secrets.level, commitments := secrets.scalars.map fun s => hash160 (opening s), key := point.compressed }

/-- The lowest number a lock may use, the width of a cell, and how many numbers of a cell may be drawn. -/
def cells : Nat × Nat × Nat :=
  let lowest := reach + 1
  let width := (halfOrder - lowest + 1) / poolSize
  (lowest, width, width - (2 * reach + 1))

private def ser32 (n : Nat) : ByteArray := u32BE n.toUInt32

/-- The cells in the order the pool places get them. -/
def cellOrder (lock : ByteArray) : Array Nat := Id.run do
  let mut order := Array.range poolSize
  for step in [0:poolSize - 1] do
    let i := poolSize - 1 - step
    let drawn := Secp.fromBE ((taggedHash "Winnow/Pqsb/Tags/Order" (lock ++ ser32 step)).extract 0 16) % (i + 1)
    let (a, b) := (order[i]?.getD 0, order[drawn]?.getD 0)
    order := (order.setIfInBounds i b).setIfInBounds drawn a
  return order

/-- A lock's secrets from its 32-byte seed. -/
def generate (seed : ByteArray) (level : Level) : Option Secrets := do
  guard (seed.size == 32)
  let lock := taggedHash "Winnow/Pqsb/Tags/Lock" (seed ++ ⟨#[level.bits.toUInt8]⟩)
  let (lowest, width, room) := cells
  let scalars := (cellOrder lock).mapIdx fun place cell =>
    let wide := taggedHash "Winnow/Pqsb/Tags/Scalar" (lock ++ ser32 place ++ ⟨#[0]⟩) ++
      taggedHash "Winnow/Pqsb/Tags/Scalar" (lock ++ ser32 place ++ ⟨#[1]⟩)
    lowest + cell * width + (2 * reach + 1) + Secp.fromBE wide % room
  let key ← (List.range 4).findSome? fun n =>
    let candidate := taggedHash "Winnow/Pqsb/Tags/Key" (lock ++ ser32 n)
    if SecpCt.Sc.isKey candidate == 1 then some candidate else none
  return { level, scalars, key }

/-- What the ordinary signature's secret number is made with: a function of the key. -/
def Secrets.aux (secrets : Secrets) : ByteArray := taggedHash "Winnow/Pqsb/Tags/Aux" secrets.key

/-- Whether secrets are fit to lock a coin: 113 numbers above the reach and no higher than half the order, any
two more than twice the reach apart, each opening 60 bytes, no two commitments the same, and a script of this
wallet's own that reads back as this lock. -/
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

/-! ## A spend, checked from what the chain shows -/

/-- What a spend of a lock with tags shows. -/
structure SpendReport where
  lock : Lock
  /-- The pool places opened, by position. -/
  gates : Array Nat
  /-- The pool places the three tags opened, by group. -/
  tagged : Array Nat
  /-- The length of T at each position. -/
  lengths : Array Nat
  /-- The length of each tag. -/
  tagSizes : Array Nat
  /-- In how many ways a forger could place this spend's openings and tags, counted to seven. -/
  arrangements : Nat
  /-- Whether every opening and every T has the lock's first number. -/
  sameFirstNumber : Bool
  deriving Inhabited

inductive VerifyFailure where
  | script (failure : Interpreter.Failure)
  | notStandard
  | notALock
  | witnessShape
  | picks
  deriving BEq, Repr, Inhabited

def VerifyFailure.describe : VerifyFailure → String
  | .script failure => failure.describe
  | .notStandard => "the witness is over what nodes relay for a script hash"
  | .notALock => "the witness script is not a lock with tags"
  | .witnessShape => "the witness does not have a lock's items"
  | .picks => "the numbers do not take commitments of the pool"

/-- Input `index` of `tx`, which spends `coin`, as a spend of a lock with tags: run by the interpreter, within
the relay limits, its script recognised, and what its numbers took read back. -/
def verifySpend (tx : Transaction) (index : Nat) (coin : Transaction.Output) : Except VerifyFailure SpendReport := do
  match Interpreter.verifyInput tx index coin with
  | .error failure => throw (.script failure)
  | .ok () => pure ()
  let some input := tx.inputs[index]? | throw (.script .noInput)
  let some (_, tags, opened, script) := readWitness input.witness | throw .witnessShape
  unless Interpreter.standard script input.witness.pop do throw .notStandard
  let some lock := recognise script | throw .notALock
  let some (gates, tagged) := placesOf poolSize (opened.map (·.number)) | throw .picks
  return {
    lock, gates, tagged
    lengths := opened.map (·.t.size)
    tagSizes := tags.map (·.size)
    arrangements := arrangements poolSize gates tagged 6
    sameFirstNumber := opened.all fun o => hasFirstNumber o.opening && hasFirstNumber o.t }

/-! ## The spend -/

/-- What a solution is: the opening of each position, the place of each group's tag, and the positions'
numbers. -/
structure Solution where
  opens : Array Match
  tags : Array Nat
  numbers : Array Nat
  deriving BEq, Repr, Inhabited

/-- The solution a transaction's nine digests give, if they give one. -/
def solve (secrets : Secrets) (digests : Array ByteArray) : Option Solution := do
  let asked := lengths secrets.level
  let mut found : Array Match := #[]
  for i in [0:positions] do
    found := found.push
      (← matchAt secrets.scalars (← asked[i]?) (Secp.fromBE (← digests[i]?)) (Secp.fromBE (← digests[i + 1]?)))
  let places := found.map (·.place)
  let (tags, numbers) ← solveTags poolSize places
  guard (arrangements poolSize places tags cap ≤ cap)
  return { opens := found, tags, numbers }

/-- Whether a transaction is a solution, looking at its first position before hashing for the other seven. -/
def solveTx (secrets : Secrets) (script : ByteArray) (starts : Array Nat) (tx : Transaction) (amount : Int64) :
    Option (Array ByteArray × Solution) := do
  let first ← SighashBIP143.sighashAll tx 0 (script.extract (← starts[0]?) script.size) amount
  let second ← SighashBIP143.sighashAll tx 0 (script.extract (← starts[1]?) script.size) amount
  let _ ← matchAt secrets.scalars secrets.level.firstLength (Secp.fromBE first) (Secp.fromBE second)
  let all ← digests script starts tx amount
  return (all, ← solve secrets all)

/-- The transaction with its witness, for a transaction that is a solution; `none` if it is not one. -/
def assemble (secrets : Secrets) (lock : Lock) (tx : Transaction) (amount : Int64) : Option Transaction := do
  let script := lock.script
  let (all, solution) ← solveTx secrets script lock.codeStarts tx amount
  let mut opened : Array Opened := #[]
  for i in [0:positions] do
    let found ← solution.opens[i]?
    let s ← secrets.scalars[found.place]?
    let (t, a, b) ← items (← all[i]?) (← all[i + 1]?) s found.plus
    opened := opened.push { number := ← solution.numbers[i]?, opening := opening s, a, b, t }
  let tags ← solution.tags.mapM fun place => (secrets.scalars[place]?).map tagOf
  let signature ← SecpCt.Ecdsa.signVerified secrets.key (← all.back?) secrets.aux
  let ordinary := Secp.Ecdsa.der signature ++ ⟨#[SighashBIP143.hashTypeAll]⟩
  let input ← tx.inputs[0]?
  return { tx with inputs := #[{ input with witness := witness ordinary tags opened script }] }

inductive SpendFailure where
  | noKey
  | notASolution
  | refused (failure : VerifyFailure)
  | anotherLock
  | lengths
  | firstNumber
  | tags
  | arrangements (left : Nat)
  deriving BEq, Repr, Inhabited

def SpendFailure.describe : SpendFailure → String
  | .noKey => "the lock's ordinary key is no key"
  | .notASolution => "the transaction is not a solution of the lock"
  | .refused failure => s!"the spend does not verify: {failure.describe}"
  | .anotherLock => "the spend's script is not this lock's"
  | .lengths => "a signature of the spend has another length than its position asks"
  | .firstNumber => "a signature of the spend has another first number than the lock's"
  | .tags => "a tag of the spend is not 32 bytes"
  | .arrangements left => s!"the spend would leave a forger {left} arrangements"

/-- What a spend must show before it is kept: verified from the transaction and the coin alone, as this lock,
with the level's lengths, the lock's first number, tags of 32 bytes and no more arrangements than the cap. -/
def checkSpend (lock : Lock) (signed : Transaction) (amount : Int64) : Except SpendFailure SpendReport := do
  let report ← match verifySpend signed 0 { value := amount, scriptPubKey := lock.scriptPubKey } with
    | .ok report => pure report
    | .error failure => throw (.refused failure)
  unless report.lock == lock do throw .anotherLock
  unless report.lengths == lengths lock.level do throw .lengths
  unless report.sameFirstNumber do throw .firstNumber
  unless report.tagSizes.all (· == 32) do throw .tags
  unless report.arrangements ≤ cap do throw (.arrangements report.arrangements)
  return report

/-- The spend of a lock for one job and locktime that the search found: assembled, then checked as a stranger
would check it. -/
def sign (secrets : Secrets) (template : Template) (job locktime : UInt32) : Except SpendFailure Transaction := do
  let some lock := secrets.lock | throw .noKey
  let some signed := assemble secrets lock (template.tx job locktime) template.amount | throw .notASolution
  let _ ← checkSpend lock signed template.amount
  return signed

/-- The most virtual bytes a spend can take when its one output's script is `outputScript` bytes: every
witness item at its longest. Only the ordinary signature (71 to 73 bytes) and a number (none or one byte) can
come out shorter. -/
def maxVsize (level : Level) (outputScript : Nat) : Nat :=
  let item (n : Nat) : Nat := (if n < 253 then 1 else 3) + n
  let groupsOf := (lengths level).foldl (init := 0) fun sum length =>
    sum + item length + item 33 + item openingSize + item 33 + item 1
  let witness := 2 + 1 + item 73 + groups * item 32 + groupsOf + item scriptSize
  let base := 4 + 1 + 41 + 1 + 8 + item outputScript + 4
  (4 * base + witness + 3) / 4

/-- The search written plainly: the first of `count` locktimes from `start` of `job` whose transaction is a
solution. -/
def searchReference (secrets : Secrets) (lock : Lock) (template : Template) (job start : UInt32) (count : Nat) :
    Option UInt32 := Id.run do
  let script := lock.script
  let starts := lock.codeStarts
  let mut locktime := start
  for _ in [0:count] do
    if (solveTx secrets script starts (template.tx job locktime) template.amount).isSome then return some locktime
    locktime := locktime + 1
  return none

end Tags
end Pqsb
end Winnow
