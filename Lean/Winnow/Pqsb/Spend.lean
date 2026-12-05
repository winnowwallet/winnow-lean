import SecpCt.Ecdsa
import Winnow.Pqsb.KeyGen
import Winnow.Pqsb.Predicate
import Winnow.Pqsb.Verify
import Winnow.Tx.TransactionBuilder

/-! # The spend of a lock: which transaction, which openings, and the witness

A lock is spent by one transaction with one input, the lock's coin, and one output. Nothing of it is free
but two numbers: the locktime and the input's sequence number. Each choice of the two gives ten other
digests, and the signer goes through the choices in one fixed order until every position has an opening
that passes:

    sequence = 0x80000000 + job      job 0, 1, 2, …; bit 31 says the number sets no relative time lock
    locktime = 500,000,000 + n       n from 0 to 2^29 − 1: times in 1985 to 2002, long past, so the
                                     transaction is final as soon as it exists

A transaction is a solution when each position has its opening (`Predicate.matchAt`), no commitment is used
twice, the pins can be met, and the spend would leave a forger no more than 120 arrangements (`picks`,
`arrangements`); about one solution in twenty fails the last and is passed over. The spend is the first
solution in that order, so the same lock, coin and output always give the same transaction, on any device
and however the search was split up.

`sign` is the one way a spend is made: it assembles the witness and then checks the whole transaction as a
stranger would, with `verifySpend`, from nothing but the transaction and the coin. What it returns has run
through the interpreter, is within the relay limits for a script hash, is recognised as this very lock,
shows `T` of exactly the level's lengths with the lock's first number, and leaves 120 arrangements.

The ordinary signature's secret number is a function of the key and the digest (`Secrets.aux`): signing the
same transaction again gives the same bytes.

`searchReference` is the search written the plain way, one whole transaction hashed for each try, for tests
and as what the fast search (`Search.lean`) is held to. -/

namespace Winnow
namespace Pqsb

/-- A spend of a lock but for its locktime and sequence number. -/
structure Template where
  /-- The lock's coin. -/
  outpoint : Transaction.Outpoint
  /-- The coin's amount. -/
  amount : Int64
  /-- What the spend pays; the rest of the coin is the fee. -/
  output : Transaction.Output
  deriving Inhabited

/-- The first locktime tried, and how many a job has. -/
def firstLocktime : UInt32 := 500000000
def locktimesPerJob : Nat := 1 <<< 29

/-- The sequence number of a job: bit 31, which turns relative time locks off, and the job. -/
def sequenceOf (job : UInt32) : UInt32 := 0x80000000 ||| job

/-- The most jobs there are: the sequence numbers with bit 31 set, but for the last, which would make the
input final and the locktime mean nothing. -/
def jobs : Nat := 0x7fffffff

/-- The transaction of one try, without its witness. -/
def Template.tx (t : Template) (job locktime : UInt32) : Transaction :=
  { version := 2
    inputs := #[{ previousOutput := t.outpoint, scriptSig := .empty, sequence := sequenceOf job }]
    outputs := #[t.output]
    locktime }

/-- The ten digests of a transaction that spends a coin of `amount` locked to `script`: one for the script
code that begins at each of `starts` (`Lock.codeStarts`). -/
def digests (script : ByteArray) (starts : Array Nat) (tx : Transaction) (amount : Int64) : Option (Array ByteArray) :=
  starts.mapM fun start => SighashBIP143.sighashAll tx 0 (script.extract start script.size) amount

/-- The opening of each position. -/
abbrev Solution := Array Match

/-- The solution a transaction's digests give, if they give one: an opening at every position, the strictest
first, then the picks and the count of arrangements. -/
def solve (secrets : Secrets) (digests : Array ByteArray) : Option Solution := do
  let asked := lengths secrets.level
  let mut solution : Solution := #[]
  for i in [0:positions] do
    let found ← matchAt secrets.scalars (← asked[i]?) (Secp.fromBE (← digests[i]?)) (Secp.fromBE (← digests[i + 1]?))
    solution := solution.push found
  let places := solution.map (·.place)
  let taken ← picks poolSize places
  guard (arrangements poolSize places taken.pinned ≤ cutoff)
  return solution

/-- Whether a transaction is a solution, looking at its first position before hashing for the other eight. -/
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
  let taken ← picks poolSize (solution.map (·.place))
  let mut opened : Array Opened := #[]
  for i in [0:positions] do
    let found ← solution[i]?
    let s ← secrets.scalars[found.place]?
    let (t, a, b) ← items (← all[i]?) (← all[i + 1]?) s found.plus
    let mut tag := none
    if i < pins then tag := some (tagOf (← secrets.scalars[← taken.pinned[i]?]?))
    opened := opened.push { index := ← taken.indexes[i]?, opening := opening s, a, b, t, tag }
  let signature ← SecpCt.Ecdsa.signVerified secrets.key (← all.back?) secrets.aux
  let ordinary := Secp.Ecdsa.der signature ++ ⟨#[SighashBIP143.hashTypeAll]⟩
  let input ← tx.inputs[0]?
  return { tx with inputs := #[{ input with witness := witness ordinary opened script }] }

inductive SpendFailure where
  | noKey
  | notASolution
  | refused (failure : VerifyFailure)
  | anotherLock
  | lengths
  | firstNumber
  | arrangements (left : Nat)
  deriving BEq, Repr, Inhabited

def SpendFailure.describe : SpendFailure → String
  | .noKey => "the lock's ordinary key is no key"
  | .notASolution => "the transaction is not a solution of the lock"
  | .refused failure => s!"the spend does not verify: {failure.describe}"
  | .anotherLock => "the spend's script is not this lock's"
  | .lengths => "a signature of the spend has another length than its position asks"
  | .firstNumber => "a signature of the spend has another first number than the lock's"
  | .arrangements left => s!"the spend would leave a forger {left} arrangements"

/-- What a spend must show before it is kept: verified from the transaction and the coin alone, as this
lock, with the level's lengths, the lock's first number and no more arrangements than the cutoff. -/
def checkSpend (lock : Lock) (signed : Transaction) (amount : Int64) : Except SpendFailure SpendReport := do
  let report ← match verifySpend signed 0 { value := amount, scriptPubKey := lock.scriptPubKey } with
    | .ok report => pure report
    | .error failure => throw (.refused failure)
  unless report.lock == lock do throw .anotherLock
  unless report.lengths == lengths lock.level do throw .lengths
  unless report.sameFirstNumber do throw .firstNumber
  unless report.arrangements ≤ cutoff do throw (.arrangements report.arrangements)
  return report

/-- The spend of a lock for one job and locktime that the search found: assembled, then checked as a stranger
would check it. -/
def sign (secrets : Secrets) (template : Template) (job locktime : UInt32) : Except SpendFailure Transaction := do
  let some lock := secrets.lock | throw .noKey
  let some signed := assemble secrets lock (template.tx job locktime) template.amount | throw .notASolution
  let _ ← checkSpend lock signed template.amount
  return signed

/-- The most virtual bytes a spend can take when its one output's script is `outputScript` bytes: every
witness item at its longest. Only the ordinary signature (71 to 73 bytes) and an index (none or one byte) can
come out shorter, so a spend is at most a byte under this. What a fee is worked out from before the search,
the output's amount being part of what is searched over. -/
def maxVsize (level : Level) (outputScript : Nat) : Nat :=
  let item (n : Nat) : Nat := (if n < 253 then 1 else 3) + n
  let groups := (lengths level).toList.zipIdx.foldl (init := 0) fun sum (length, i) =>
    sum + (if i < pins then item 32 else 0) + item length + item 33 + item openingSize + item 33 + item 1
  let witness := 2 + 1 + item 73 + groups + item scriptSize
  let base := 4 + 1 + 41 + 1 + 8 + item outputScript + 4
  (4 * base + witness + 3) / 4

/-- The search written plainly: the first of `count` locktimes from `start` of `job` whose transaction is a
solution. Every try builds and hashes the whole transaction twice. -/
def searchReference (secrets : Secrets) (lock : Lock) (template : Template) (job start : UInt32) (count : Nat) :
    Option UInt32 := Id.run do
  let script := lock.script
  let starts := lock.codeStarts
  let mut locktime := start
  for _ in [0:count] do
    if (solveTx secrets script starts (template.tx job locktime) template.amount).isSome then return some locktime
    locktime := locktime + 1
  return none

end Pqsb
end Winnow
