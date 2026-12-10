import Winnow.Pqsb.Search
import Winnow.Pqsb.TagSpend

/-! # The signer's search for a lock with tags

The search of `Search.lean`, given a lock with tags: the same chunks, threads and order, the same table and
lookup at the first position, and `Tags.solveTx` for the whole transaction. So the spend it finds is the first
solution in the order, whatever the number of threads and wherever the search was taken up again.

A try is cheaper than the lock with pins': both of the first position's preimages end in one block, so a try
is four SHA-256 compressions where that lock's is five. A table of 113 numbers lets through about half as many
tries again as one of 79, which costs little: the tries let through are about one in seven hundred. -/

namespace Winnow
namespace Pqsb
namespace Tags
namespace Search
open Pqsb.Search

/-- The task of a lock with tags. -/
def task (secrets : Secrets) (lock : Lock) (template : Template) : Task :=
  let script := lock.script
  let starts := lock.codeStarts
  { scalars := secrets.scalars, firstLength := secrets.level.firstLength, template, script, starts
    lookup := Lookup.ofScalars secrets.scalars
    whole := fun tx => (solveTx secrets script starts tx template.amount).isSome }

/-- The spend of a lock with tags, searched for from chunk `cursor`. -/
def search (secrets : Secrets) (lock : Lock) (template : Template) (threads : Nat) (stop : IO.CancelToken)
    (cursor : Nat := 0) (limit : Nat := allChunks) : IO Outcome := do
  searchWith (task secrets lock template) (← IO.mkRef { next := cursor }) threads stop limit

/-- A job to measure with: the first job of a lock with tags of level 80 made from a fixed seed, spending a
made-up coin. -/
def sampleJob : Job :=
  (do
    let secrets ← generate (Secp.Sha256.hash "winnow pqsb tags sample".toUTF8) .l80
    let lock ← secrets.lock
    let template : Template := {
      outpoint := { txid := filler "winnow pqsb sample coin" 32, vout := 0 }
      amount := 100000
      output := { value := 98000, scriptPubKey := ByteArray.mk #[0x51, 0x20] ++ filler "winnow pqsb sample output" 32 } }
    Job.make lock.script lock.codeStarts template (nearTable secrets.scalars secrets.level.firstLength) 0).getD Job.sample

/-- Tries a second on `threads` threads over about `milliseconds`, for a lock with tags. -/
def calibrate (threads : Nat) (milliseconds : Nat) : IO Float := calibrateOn (fun _ => sampleJob) threads milliseconds

end Search
end Tags
end Pqsb
end Winnow
