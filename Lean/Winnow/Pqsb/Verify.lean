import Winnow.Pqsb.Interpreter
import Winnow.Pqsb.LockScript

/-! # A spend of a PQSB lock, checked from what the chain shows

Given a transaction and the coin its input spends, with no secret of anyone's: whether the input is a spend
of a lock with pins as this wallet builds them, that Bitcoin Core accepts and relays, and what the spend left
behind for a forger. This is the last thing a spend of this wallet's own passes before it is kept, and it is
what pqsb-test holds the two mainnet spends to.

`arrangements` is the figure the level's bound is stated for: a spend that leaves more than `cutoff` is
valid on the chain and weaker than its level says, which is why the signer never publishes one. -/

namespace Winnow
namespace Pqsb

/-- What a spend of a lock shows. -/
structure SpendReport where
  lock : Lock
  /-- The pool places opened, by position. -/
  gates : Array Nat
  /-- The pool places the four pins took. -/
  pinned : Array Nat
  /-- The length of T at each position. -/
  lengths : Array Nat
  /-- In how many orders a forger could place this spend's openings. -/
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
  | .notALock => "the witness script is not a lock with pins"
  | .witnessShape => "the witness does not have a lock's items"
  | .picks => "the indexes do not take commitments of the pool"

/-- Whether a signature of the script's kind carries the lock's first number: `30 len 02 15 r …`. -/
def hasFirstNumber (signature : ByteArray) : Bool :=
  signature.extract 2 4 == ⟨#[0x02, 0x15]⟩ && signature.extract 4 25 == r

/-- Input `index` of `tx`, which spends `coin`, as a spend of a lock: run by the interpreter, within the
relay limits, its script recognised, and its picks read back. -/
def verifySpend (tx : Transaction) (index : Nat) (coin : Transaction.Output) : Except VerifyFailure SpendReport := do
  match Interpreter.verifyInput tx index coin with
  | .error failure => throw (.script failure)
  | .ok () => pure ()
  let some input := tx.inputs[index]? | throw (.script .noInput)
  let some (_, opened, script) := readWitness input.witness | throw .witnessShape
  unless Interpreter.standard script input.witness.pop do throw .notStandard
  let some lock := recognise script | throw .notALock
  let some (gates, pinned) := placesOf poolSize (opened.map (·.index)) | throw .picks
  return {
    lock, gates, pinned
    lengths := opened.map (·.t.size)
    arrangements := arrangements poolSize gates pinned
    sameFirstNumber := opened.all fun o => hasFirstNumber o.opening && hasFirstNumber o.t }

end Pqsb
end Winnow
