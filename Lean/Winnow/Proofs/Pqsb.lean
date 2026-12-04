import Winnow.Wallet.PqsbLock

/-! # A quantum-safe lock's record: what no change of it undoes (`Winnow.PqsbLockRecord`)

A PQSB lock's secrets are good for one spend: a second, different spend of the same lock would show other
openings, and the lock's level is stated for a forger who has seen one. The app keeps that by writing the
signed spend into the lock's record before it is announced, and by never doing anything with a lock that has
one but announce it again. That rests on two facts about the record, proved here of the functions themselves:

- **A signed spend's bytes are never changed.** `signedWith` is the one function that sets them. On a record
  that has none it sets them (`signedWith_sets`); on a record that has them it changes nothing, and answers at
  all only for the same bytes (`signedWith_keeps`). Every other change of a record leaves them as they are:
  what the chain shows (`scanned`, `paid`, `spentBy`), what a reorganisation takes back (`rolledBack`), what
  the person does (`expecting`, `replaced`, `takenOver`), and a search (`searching`, `progressed`, `searchDropped`).
- **A backup never takes a record back.** `merge` is how a backup's record of a lock meets the phone's own.
  The phone's signed spend stays the phone's (`merge_keeps_signed`), and the phase after the merge is never
  behind the phone's (`merge_rank`): a backup made while a lock was only paid cannot turn a signed lock into
  one that can be signed again.

Not proved: anything about the script, the search or the interpreter (`Winnow/Pqsb`), which `pqsb-test` holds
to two mainnet spends, to an implementation of their own and to Bitcoin Core; that the app calls these
functions and no others on the lock file, which is `LeanApp/WinnowApp/Real/Pqsb.lean`'s to do and
backend-test's `pqsbFlow` to check; and that the record on the phone is the only record there is: a second
device with the same wallet has its own (`docs/quantum-safe-locks.md`, "Open"). -/

namespace Winnow.Proofs.Pqsb
open Winnow Winnow.PqsbLock

/-! ## Every change but signing leaves a signed spend alone -/

theorem scanned_signedTx (r : PqsbLockRecord) (through : UInt32) (complete : Bool) :
    (r.scanned through complete).signedTx = r.signedTx := by
  unfold PqsbLockRecord.scanned
  dsimp only
  split <;> rfl

theorem expecting_signedTx (r : PqsbLockRecord) (txid : ByteArray) : (r.expecting txid).signedTx = r.signedTx := by
  unfold PqsbLockRecord.expecting
  split <;> rfl

theorem replaced_signedTx (r : PqsbLockRecord) (old replacement : ByteArray) :
    (r.replaced old replacement).signedTx = r.signedTx := by
  unfold PqsbLockRecord.replaced
  split <;> rfl

theorem paid_signedTx (r : PqsbLockRecord) (d : Deposit) : (r.paid d).signedTx = r.signedTx := by
  unfold PqsbLockRecord.paid
  dsimp only
  split <;> rfl

theorem takenOver_signedTx (r : PqsbLockRecord) : r.takenOver.signedTx = r.signedTx := by
  unfold PqsbLockRecord.takenOver
  split <;> rfl

theorem progressed_signedTx (r : PqsbLockRecord) (cursor tried : Nat) :
    (r.progressed cursor tried).signedTx = r.signedTx := rfl

theorem searchDropped_signedTx (r : PqsbLockRecord) : r.searchDropped.signedTx = r.signedTx := by
  unfold PqsbLockRecord.searchDropped
  split <;> rfl

theorem spentBy_signedTx (r : PqsbLockRecord) (txid : ByteArray) (height : UInt32) :
    (r.spentBy txid height).signedTx = r.signedTx := rfl

theorem rolledBack_signedTx (r : PqsbLockRecord) (fork : UInt32) : (r.rolledBack fork).signedTx = r.signedTx := by
  unfold PqsbLockRecord.rolledBack
  dsimp only
  repeat' split
  all_goals rfl

theorem searching_signedTx {r r' : PqsbLockRecord} {s : Search} (h : r.searching s = some r') :
    r'.signedTx = r.signedTx := by
  unfold PqsbLockRecord.searching at h
  split at h
  · cases h
  · split at h
    · cases h; rfl
    · split at h
      · cases h; rfl
      · cases h

/-! ## Signing sets the spend once -/

/-- On a record with no signed spend, signing sets it, and the record is then signed. -/
theorem signedWith_sets {r r' : PqsbLockRecord} {raw : ByteArray} (none' : r.signedTx = none)
    (h : r.signedWith raw = some r') : r'.signedTx = some raw ∧ r'.phase = .signed := by
  unfold PqsbLockRecord.signedWith at h
  rw [none'] at h
  dsimp only at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · cases h

/-- On a record that has a signed spend, signing answers with that very record or not at all: the spend it
has is the spend it keeps. -/
theorem signedWith_keeps {r r' : PqsbLockRecord} {known raw : ByteArray} (has : r.signedTx = some known)
    (h : r.signedWith raw = some r') : r' = r := by
  unfold PqsbLockRecord.signedWith at h
  rw [has] at h
  dsimp only at h
  split at h
  · cases h; rfl
  · cases h

/-- So whatever is signed, a spend already there is still there afterwards. -/
theorem signedWith_signedTx {r r' : PqsbLockRecord} {known raw : ByteArray} (has : r.signedTx = some known)
    (h : r.signedWith raw = some r') : r'.signedTx = some known := by
  rw [signedWith_keeps has h]; exact has

/-! ## A backup's record never takes the phone's back -/

theorem paidPhase_rank (r : PqsbLockRecord) : r.paidPhase.rank = 2 := by
  unfold PqsbLockRecord.paidPhase
  split <;> rfl

theorem spentPhase_rank (c : Bool) : (if c = true then Phase.spent else Phase.spentElsewhere).rank = 4 := by
  cases c <;> rfl

/-- The phone's signed spend is the merged record's. -/
theorem merge_keeps_signed {ours : PqsbLockRecord} {raw : ByteArray} (theirs : PqsbLockRecord)
    (has : ours.signedTx = some raw) : (ours.merge theirs).signedTx = some raw := by
  unfold PqsbLockRecord.merge
  dsimp only
  rw [has]
  split
  · rfl
  · split <;> rfl

/-- The merged record's phase is never behind the phone's. -/
theorem merge_rank (ours theirs : PqsbLockRecord) : ours.phase.rank ≤ (ours.merge theirs).phase.rank := by
  unfold PqsbLockRecord.merge
  dsimp only
  split
  · exact Nat.le_refl _
  · rename_i behind
    generalize ours.phase.rank = n at behind ⊢
    have behind : n < theirs.phase.rank := Nat.lt_of_not_le behind
    split
    · -- theirs is funded: the merged record is paid, and the phone's was behind that
      rename_i funded
      rw [funded] at behind
      dsimp only
      rw [paidPhase_rank]
      exact Nat.le_of_lt behind
    · rename_i inherited
      rw [inherited] at behind
      dsimp only
      rw [paidPhase_rank]
      exact Nat.le_of_lt behind
    · -- theirs is spent: the merged record is spent, by this spend or another, the last rank either way
      rename_i spent
      rw [spent] at behind
      dsimp only
      rw [spentPhase_rank]
      exact Nat.le_of_lt behind
    · rename_i elsewhere
      rw [elsewhere] at behind
      dsimp only
      rw [spentPhase_rank]
      exact Nat.le_of_lt behind
    · -- any other phase of theirs is taken as it is
      dsimp only
      exact Nat.le_of_lt behind

end Winnow.Proofs.Pqsb
