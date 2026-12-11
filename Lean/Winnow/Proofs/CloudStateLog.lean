import Winnow.Wallet.CloudStateLog

/-! # Formal proofs for Winnow's iCloud stateful log (`Winnow.Wallet.CloudStateLog`)

Machine-checked proofs of the append-only hash chain, rollback/equivocation detection, SHRINCS counter
monotonicity, exhaustion/compromise dominance, replay determinism, and checkpoint preservation:

1. **Hash-chain & prefix preservation** (`mkGenesisEntry_spec`, `mkNextEntry_spec`,
   `mkNextFromHead_spec`, `checkHeadAgainstObserved_rollback`,
   `checkHeadAgainstObserved_equivocation`, `checkHeadAgainstObserved_none_iff`,
   `verifyChain_empty_observed`, `verifyChain_prefix_and_head_preserved`):
   Appending a valid entry strictly increments `seq` and links `prevHash := prev.entryHash`
   (satisfying `verifyLink`); any observed high-water mark `(seq, entryHash)` detects rollback
   (`seq' < seq`) and fork/equivocation (`seq' = seq ∧ entryHash' ≠ entryHash`), and `verifyChain`
   never accepts a chain that regresses behind or equivocates at the observed head (including
   checkpoint-hidden equivocation at `obs.seq + 1`).
2. **SHRINCS per-key & map join-semilattice** (`ShrincsKeyState.merge_comm`, `merge_assoc`,
   `merge_idem`, `merge_ge_left`, `merge_ge_right`, `applyReserve_monotone`,
   `applyReserve_reuse_compromises`, `planReserve_advances`, `mergeShrincsList_comm`,
   `mergeShrincsList_assoc`, `mergeShrincsList_idem`, `mergeShrincsList_ge_left`,
   `mergeShrincsList_ge_right`):
   Merging SHRINCS counter states is commutative, associative, and idempotent, never lowers any
   counter, and lets exhaustion and compromise dominate every counter.
3. **Projection merge, integrity-alert dominance, replay & checkpoint preservation**
   (`StateLogProjection.merge_shrincs_ge_left`, `merge_shrincs_ge_right`,
   `applyIntegrityAlert_compromises_all`, `merge_alert_compromises_all_left`,
   `merge_alert_compromises_all_right`, `applyEvent_shrincs_monotone`,
   `replayEntries_shrincs_monotone`, `replayEntries_append`,
   `makeCheckpoint_preserves_shrincs`, `makeCheckpoint_replay_preserves_floors`,
   `merge_shrincs_comm`, `merge_shrincs_idem`):
   Merging two projections never lowers any SHRINCS counter; authenticated exhaustion or a
   rollback/equivocation alert dominates all counters even when merged with stale state; replaying
   events is deterministic and monotone; and checkpoint compaction preserves all SHRINCS counter
   floors, exhaustion flags, compromise flags, and wallet address index floors. -/

namespace Winnow.Proofs.CloudStateLog

open Winnow.CloudStateLog

attribute [local irreducible] Secp.Sha256.compress Secp.Sha256.hash Winnow.sha256

private theorem throw_eq {ε α : Type} (e : ε) : (throw e : Except ε α) = .error e := rfl

/-! ## 1. ByteArray equality and strict total order (`bytesLt`, `byteArrayLt`, `byteArrayMin`) -/

private theorem ba_ext {a b : ByteArray} (h : a.data.toList = b.data.toList) : a = b := by
  cases a; cases b; simp_all

theorem ba_beq_iff (a b : ByteArray) : (a == b) = true ↔ a = b := by
  show (a.data == b.data) = true ↔ a = b
  rw [beq_iff_eq]
  constructor
  · intro h; cases a; cases b; simp_all
  · intro h; rw [h]

theorem ba_beq_false {a b : ByteArray} (h : a ≠ b) : (a == b) = false := by
  cases hb : (a == b)
  · rfl
  · exact absurd ((ba_beq_iff a b).mp hb) h

theorem ba_bne_iff (a b : ByteArray) : (a != b) = true ↔ a ≠ b := by
  show (!(a == b)) = true ↔ a ≠ b
  rw [Bool.not_eq_true']
  constructor
  · intro h heq; rw [(ba_beq_iff a b).mpr heq] at h; cases h
  · intro hne; exact ba_beq_false hne

theorem bytesLt_irrefl : ∀ (xs : List UInt8), Winnow.CloudStateLog.bytesLt xs xs = false
  | [] => rfl
  | x :: xs => by simp [Winnow.CloudStateLog.bytesLt, bytesLt_irrefl xs]

theorem bytesLt_asymm : ∀ {xs ys : List UInt8},
    Winnow.CloudStateLog.bytesLt xs ys = true → Winnow.CloudStateLog.bytesLt ys xs = false
  | [], [], h => by cases h
  | [], _ :: _, _ => rfl
  | _ :: _, [], h => by cases h
  | x :: xs, y :: ys, h => by
    unfold Winnow.CloudStateLog.bytesLt at h ⊢
    by_cases hlt : x < y
    · have hgt : ¬ (y < x) := by simp [UInt8.lt_iff_toNat_lt] at hlt ⊢; omega
      simp [hlt, hgt]
    · by_cases hgt : y < x
      · simp [hlt, hgt] at h
      · simp only [hlt, hgt, ↓reduceIte] at h ⊢
        exact bytesLt_asymm h

theorem bytesLt_trans : ∀ {xs ys zs : List UInt8},
    Winnow.CloudStateLog.bytesLt xs ys = true →
    Winnow.CloudStateLog.bytesLt ys zs = true →
    Winnow.CloudStateLog.bytesLt xs zs = true
  | [], [], _, h1, _ => by cases h1
  | [], _ :: _, [], _, h2 => by cases h2
  | [], _ :: _, _ :: _, _, _ => rfl
  | _ :: _, [], _, h1, _ => by cases h1
  | _ :: _, _ :: _, [], _, h2 => by cases h2
  | x :: xs, y :: ys, z :: zs, h1, h2 => by
    unfold Winnow.CloudStateLog.bytesLt at h1 h2 ⊢
    by_cases hxy : x < y
    · by_cases hyz : y < z
      · have hxz : x < z := UInt8.lt_trans hxy hyz
        simp [hxz]
      · by_cases hzy : z < y
        · simp [hyz, hzy] at h2
        · have hyzeq : y = z := by
            apply UInt8.toNat_inj.mp; simp [UInt8.lt_iff_toNat_lt] at hyz hzy; omega
          subst hyzeq; simp [hxy]
    · by_cases hyx : y < x
      · simp [hxy, hyx] at h1
      · have hxyeq : x = y := by
          apply UInt8.toNat_inj.mp; simp [UInt8.lt_iff_toNat_lt] at hxy hyx; omega
        subst hxyeq
        simp only [UInt8.lt_irrefl, ↓reduceIte] at h1
        by_cases hyz : x < z
        · simp [hyz]
        · by_cases hzy : z < x
          · simp [hyz, hzy] at h2
          · simp only [hyz, hzy, ↓reduceIte] at h2 ⊢
            exact bytesLt_trans h1 h2

theorem eq_of_not_bytesLt : ∀ {xs ys : List UInt8},
    Winnow.CloudStateLog.bytesLt xs ys = false →
    Winnow.CloudStateLog.bytesLt ys xs = false → xs = ys
  | [], [], _, _ => rfl
  | [], _ :: _, h1, _ => by cases h1
  | _ :: _, [], _, h2 => by cases h2
  | x :: xs, y :: ys, h1, h2 => by
    unfold Winnow.CloudStateLog.bytesLt at h1 h2
    by_cases hxy : x < y
    · simp [hxy] at h1
    · by_cases hyx : y < x
      · simp [hyx] at h2
      · simp only [hxy, hyx, ↓reduceIte] at h1 h2
        have hxyeq : x = y := by
          apply UInt8.toNat_inj.mp; simp [UInt8.lt_iff_toNat_lt] at hxy hyx; omega
        rw [hxyeq, eq_of_not_bytesLt h1 h2]

theorem byteArrayLt_irrefl (a : ByteArray) : byteArrayLt a a = false :=
  bytesLt_irrefl a.data.toList

theorem byteArrayLt_asymm {a b : ByteArray} (h : byteArrayLt a b = true) : byteArrayLt b a = false :=
  bytesLt_asymm h

theorem byteArrayLt_trans {a b c : ByteArray}
    (h1 : byteArrayLt a b = true) (h2 : byteArrayLt b c = true) : byteArrayLt a c = true :=
  bytesLt_trans h1 h2

theorem eq_of_not_byteArrayLt {a b : ByteArray}
    (h1 : byteArrayLt a b = false) (h2 : byteArrayLt b a = false) : a = b :=
  ba_ext (eq_of_not_bytesLt h1 h2)

theorem byteArrayLt_ne {a b : ByteArray} (h : byteArrayLt a b = true) : a ≠ b := by
  intro heq; subst heq; rw [byteArrayLt_irrefl] at h; cases h

theorem byteArrayMin_idem (a : ByteArray) : byteArrayMin a a = a := by
  unfold byteArrayMin; simp [byteArrayLt_irrefl]

theorem byteArrayMin_comm (a b : ByteArray) : byteArrayMin a b = byteArrayMin b a := by
  unfold byteArrayMin
  cases h1 : byteArrayLt a b
  · cases h2 : byteArrayLt b a
    · simp [eq_of_not_byteArrayLt h1 h2]
    · simp
  · simp [byteArrayLt_asymm h1]

theorem byteArrayMin_assoc (a b c : ByteArray) :
    byteArrayMin (byteArrayMin a b) c = byteArrayMin a (byteArrayMin b c) := by
  unfold byteArrayMin
  cases hab : byteArrayLt a b <;> cases hbc : byteArrayLt b c
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hba : byteArrayLt b a
    · have h := eq_of_not_byteArrayLt hab hba; subst h; simp [hbc]
    · cases hcb : byteArrayLt c b
      · have h := eq_of_not_byteArrayLt hbc hcb; subst h; simp [hab]
      · have hac : byteArrayLt a c = false := byteArrayLt_asymm (byteArrayLt_trans hcb hba)
        simp [hac, hbc]
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hac : byteArrayLt a c <;> simp [hab, hbc]
  · simp only [↓reduceIte]
    cases hcb : byteArrayLt c b
    · have h := eq_of_not_byteArrayLt hbc hcb; subst h; simp [hab]
    · cases hac : byteArrayLt a c <;> simp [hac]
  · simp only [↓reduceIte]
    have hac : byteArrayLt a c := byteArrayLt_trans hab hbc
    simp [hab, hac]

/-! ## 2. Hash-chain construction, rollback & equivocation detection, and `verifyChain` -/

/-- Genesis entries start at `seq = 0`, link from `zeroHash`, and match `recomputeEntryHash`. -/
theorem mkGenesisEntry_spec (network walletID deviceID : String) (timestampMs : UInt64)
    (event : StateLogEvent) :
    let e := mkGenesisEntry network walletID deviceID timestampMs event
    e.seq = 0 ∧ e.prevHash = zeroHash ∧ recomputeEntryHash e = e.entryHash :=
  ⟨rfl, rfl, rfl⟩

/-- **Append links strictly forward (`mkNextEntry_spec`).**
Whenever `mkNextEntry prev timestampMs event = some next`, `next.seq` strictly increments
`prev.seq` (`prev.seq < next.seq ∧ next.seq = prev.seq + 1`), `next.prevHash = prev.entryHash`,
the canonical hash matches, and `verifyLink prev next = true`. -/
theorem mkNextEntry_spec {prev next : StateLogEntry} {timestampMs : UInt64} {event : StateLogEvent}
    (h : mkNextEntry prev timestampMs event = some next) :
    prev.seq < next.seq ∧
    next.seq = prev.seq + 1 ∧
    prev.seq.toNat + 1 < UInt64.size ∧
    next.prevHash = prev.entryHash ∧
    next.network = prev.network ∧
    next.walletID = prev.walletID ∧
    next.deviceID = prev.deviceID ∧
    recomputeEntryHash next = next.entryHash ∧
    verifyLink prev next = true := by
  unfold mkNextEntry at h
  split at h
  · rename_i hno_ovf
    injection h with hnext
    rw [← hnext]
    have hlt : prev.seq < prev.seq + 1 := by
      rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt hno_ovf]
      omega
    have hrec : recomputeEntryHash
        (mkEntry prev.network prev.walletID prev.deviceID (prev.seq + 1) prev.entryHash timestampMs event) =
        (mkEntry prev.network prev.walletID prev.deviceID (prev.seq + 1) prev.entryHash timestampMs event).entryHash := rfl
    have hlink : verifyLink prev
        (mkEntry prev.network prev.walletID prev.deviceID (prev.seq + 1) prev.entryHash timestampMs event) = true := by
      unfold verifyLink mkEntry recomputeEntryHash
      simp [hno_ovf, ba_beq_iff]
    exact ⟨hlt, rfl, hno_ovf, rfl, rfl, rfl, rfl, hrec, hlink⟩
  · cases h

/-- Appending from a `LogHead` strictly increments `seq` and links `prevHash := head.entryHash`. -/
theorem mkNextFromHead_spec {network walletID : String} {head : LogHead} {timestampMs : UInt64}
    {event : StateLogEvent} {next : StateLogEntry}
    (h : mkNextFromHead network walletID head timestampMs event = some next) :
    head.seq < next.seq ∧
    next.seq = head.seq + 1 ∧
    next.prevHash = head.entryHash ∧
    recomputeEntryHash next = next.entryHash := by
  unfold mkNextFromHead at h
  split at h
  · rename_i hno_ovf
    injection h with hnext
    rw [← hnext]
    have hlt : head.seq < head.seq + 1 := by
      rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt hno_ovf]
      omega
    exact ⟨hlt, rfl, rfl, rfl⟩
  · cases h

/-- **Observed high-water mark detects rollback (`remoteSeq < obs.seq`).** -/
theorem checkHeadAgainstObserved_rollback (obs : LogHead) (remoteSeq : UInt64) (remoteHash : ByteArray)
    (h : remoteSeq < obs.seq) :
    checkHeadAgainstObserved obs remoteSeq remoteHash =
      some (.rollback obs.deviceID obs.seq remoteSeq) := by
  unfold checkHeadAgainstObserved
  simp [h]

/-- **Observed high-water mark detects fork/equivocation (`remoteSeq = obs.seq ∧ remoteHash ≠ obs.entryHash`).** -/
theorem checkHeadAgainstObserved_equivocation (obs : LogHead) (remoteSeq : UInt64) (remoteHash : ByteArray)
    (hseq : remoteSeq = obs.seq) (hne : remoteHash ≠ obs.entryHash) :
    checkHeadAgainstObserved obs remoteSeq remoteHash =
      some (.equivocation obs.deviceID obs.seq obs.entryHash remoteHash) := by
  unfold checkHeadAgainstObserved
  subst hseq
  have hbn : (remoteHash != obs.entryHash) = true := (ba_bne_iff _ _).mpr hne
  simp [hbn]

/-- Exact characterization of passing `checkHeadAgainstObserved`: strictly newer or exact hash match. -/
theorem checkHeadAgainstObserved_none_iff (obs : LogHead) (remoteSeq : UInt64) (remoteHash : ByteArray) :
    checkHeadAgainstObserved obs remoteSeq remoteHash = none ↔
      obs.seq < remoteSeq ∨ (remoteSeq = obs.seq ∧ remoteHash = obs.entryHash) := by
  unfold checkHeadAgainstObserved
  by_cases hlt : remoteSeq < obs.seq
  · simp only [hlt, ↓reduceIte, reduceCtorEq, false_iff]
    intro h
    rw [UInt64.lt_iff_toNat_lt] at hlt
    rcases h with hgt | ⟨heq, _⟩
    · rw [UInt64.lt_iff_toNat_lt] at hgt; omega
    · subst heq; omega
  · simp only [hlt, ↓reduceIte]
    by_cases heq : remoteSeq = obs.seq
    · subst heq
      by_cases hhash : remoteHash = obs.entryHash
      · have hbn : (remoteHash != obs.entryHash) = false := by
          cases h : (remoteHash != obs.entryHash)
          · rfl
          · exact absurd hhash ((ba_bne_iff _ _).mp h)
        rw [hbn]
        simp [hhash]
      · have hbn : (remoteHash != obs.entryHash) = true := (ba_bne_iff _ _).mpr hhash
        simp only [beq_self_eq_true, hbn, Bool.and_self, ↓reduceIte, reduceCtorEq, false_iff]
        rintro (hgt | ⟨_, hEq⟩)
        · exact UInt64.lt_irrefl _ hgt
        · exact hhash hEq
    · have hbeq : (remoteSeq == obs.seq) = false := beq_false_of_ne heq
      have hgt : obs.seq < remoteSeq := by
        rw [UInt64.lt_iff_toNat_lt] at hlt ⊢
        have hne_n : remoteSeq.toNat ≠ obs.seq.toNat := fun hn => heq (UInt64.toNat_inj.mp hn)
        omega
      simp [hbeq, hgt]

/-- `verifyChain` rejects an empty stream whenever a head was previously observed (`truncated`). -/
theorem verifyChain_empty_observed (network walletID deviceID : String) (obs : LogHead) :
    verifyChain network walletID deviceID [] (some obs) = .error (.truncated obs.deviceID obs.seq) :=
  rfl

/-- Walking verified links monotonically increases `seq`. -/
theorem walkLinks_mono : ∀ {first last : StateLogEntry} {rest : List StateLogEntry},
    walkLinks first rest = .ok last → first.seq ≤ last.seq
  | first, last, [], h => by
    unfold walkLinks at h
    injection h with hEq
    rw [← hEq]
    exact UInt64.le_refl _
  | first, last, curr :: rest, h => by
    unfold walkLinks at h
    split at h
    · rename_i hlink
      have hrec := walkLinks_mono h
      unfold verifyLink at hlink
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, ba_beq_iff] at hlink
      have hno_ovf : first.seq.toNat + 1 < UInt64.size := hlink.1.1.1.2
      have hseq_eq : curr.seq = first.seq + 1 := hlink.1.1.2
      have hstep : first.seq ≤ curr.seq := by
        rw [hseq_eq, UInt64.le_iff_toNat_le, UInt64.toNat_add,
            show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt hno_ovf]
        omega
      exact UInt64.le_trans hstep hrec
    · cases h

/-- `checkPrefixAgainstObserved` returns `none` iff no entry in the list equivocates at `obs.seq`. -/
theorem checkPrefixAgainstObserved_none_iff (obs : LogHead) :
    ∀ (es : List StateLogEntry),
      checkPrefixAgainstObserved obs es = none ↔
        ∀ e ∈ es, e.seq = obs.seq → e.entryHash = obs.entryHash
  | [] => by simp [checkPrefixAgainstObserved]
  | e :: rest => by
    unfold checkPrefixAgainstObserved
    cases hcond : (e.seq == obs.seq && e.entryHash != obs.entryHash)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [checkPrefixAgainstObserved_none_iff obs rest]
      constructor
      · intro hrest x hx hseq
        rw [List.mem_cons] at hx
        rcases hx with rfl | hx
        · by_cases heq : x.entryHash = obs.entryHash
          · exact heq
          · have ht : (x.seq == obs.seq && x.entryHash != obs.entryHash) = true := by
              simp only [Bool.and_eq_true, beq_iff_eq, ba_bne_iff]
              exact ⟨hseq, heq⟩
            rw [ht] at hcond; cases hcond
        · exact hrest x hx hseq
      · intro hall x hx hseq
        exact hall x (List.mem_cons_of_mem _ hx) hseq
    · simp only [↓reduceIte, reduceCtorEq, false_iff]
      simp only [Bool.and_eq_true, beq_iff_eq, ba_bne_iff] at hcond
      intro hall
      exact hcond.2 (hall e List.mem_cons_self hcond.1)

/-- **Prefix & high-water mark preservation (`verifyChain_prefix_and_head_preserved`).**
If `verifyChain` accepts a chain against an observed high-water mark `obs` with resulting head `head`,
then `head` cannot roll back behind `obs.seq`, matches `obs.entryHash` if at `obs.seq`, no entry in
the chain equivocates at `obs.seq`, and any entry immediately following `obs.seq` (`first.seq = obs.seq + 1`)
must link `first.prevHash = obs.entryHash` (preventing checkpoint-hidden forks). -/
theorem verifyChain_prefix_and_head_preserved {network walletID deviceID : String}
    {entries : List StateLogEntry} {obs head : LogHead}
    (h : verifyChain network walletID deviceID entries (some obs) = .ok (some head)) :
    obs.seq ≤ head.seq ∧
    (head.seq = obs.seq → head.entryHash = obs.entryHash) ∧
    (∀ e ∈ entries, e.seq = obs.seq → e.entryHash = obs.entryHash) ∧
    (∀ first rest, entries = first :: rest →
      obs.seq.toNat + 1 < UInt64.size → first.seq = obs.seq + 1 → first.prevHash = obs.entryHash) := by
  cases entries with
  | nil => simp [verifyChain, throw_eq] at h
  | cons first rest =>
    unfold verifyChain at h
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
    cases hv1 : verifySingleEntry network walletID deviceID first
    · simp [hv1] at h
    · simp only [hv1, ↓reduceIte] at h
      cases hv2 : validChainStart first (some obs)
      · simp [hv2] at h
      · simp only [hv2, ↓reduceIte] at h
        cases hw : walkLinks first rest with
        | error e => rw [hw] at h; cases h
        | ok last =>
          rw [hw] at h
          dsimp only at h
          cases hp : checkPrefixAgainstObserved obs (first :: rest) with
          | some al => rw [hp] at h; cases h
          | none =>
            rw [hp] at h
            dsimp only at h
            cases hh : checkHeadAgainstObserved obs last.seq last.entryHash with
            | some al => rw [hh] at h; cases h
            | none =>
              rw [hh] at h
              dsimp only at h
              cases hnext_eqv : (decide (obs.seq.toNat + 1 < UInt64.size) &&
                  first.seq == obs.seq + 1 && first.prevHash != obs.entryHash)
              · simp only [hnext_eqv, Bool.false_eq_true, ↓reduceIte] at h
                have hhead_eq : head = last.head := by
                  cases hf : first.event with
                  | checkpoint cp =>
                    rw [hf] at h
                    dsimp only at h
                    cases hc1 : checkHeadAgainstObserved obs cp.compactedThroughSeq cp.compactedThroughHash with
                    | some al => rw [hc1] at h; cases h
                    | none =>
                      rw [hc1] at h
                      dsimp only at h
                      cases hfind : cp.knownHeads.find? (·.deviceID == obs.deviceID) with
                      | none => rw [hfind] at h; injection h with h1; injection h1 with h2; exact h2.symm
                      | some cpHead =>
                        rw [hfind] at h
                        dsimp only at h
                        cases hcph : checkHeadAgainstObserved obs cpHead.seq cpHead.entryHash with
                        | some al => rw [hcph] at h; cases h
                        | none => rw [hcph] at h; injection h with h1; injection h1 with h2; exact h2.symm
                  | _ => rw [hf] at h; injection h with h1; injection h1 with h2; exact h2.symm
                rw [hhead_eq]
                have hchk := (checkHeadAgainstObserved_none_iff obs last.seq last.entryHash).mp hh
                have hpre := (checkPrefixAgainstObserved_none_iff obs (first :: rest)).mp hp
                refine ⟨?_, ?_, hpre, ?_⟩
                · rcases hchk with hgt | ⟨heq, _⟩
                  · exact UInt64.le_of_lt hgt
                  · rw [StateLogEntry.head, heq]; exact UInt64.le_refl _
                · intro hseq
                  rcases hchk with hgt | ⟨_, hheq⟩
                  · exact absurd (hseq ▸ hgt) (UInt64.lt_irrefl _)
                  · exact hheq
                · intro f' r' hcons hno_ovf hfseq
                  injection hcons with hf' _
                  subst hf'
                  by_cases heq : first.prevHash = obs.entryHash
                  · exact heq
                  · have ht : (decide (obs.seq.toNat + 1 < UInt64.size) &&
                        first.seq == obs.seq + 1 && first.prevHash != obs.entryHash) = true := by
                      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, ba_bne_iff]
                      exact ⟨⟨hno_ovf, hfseq⟩, heq⟩
                    rw [ht] at hnext_eqv; cases hnext_eqv
              · simp [hnext_eqv] at h

/-! ## 3. `ShrincsKeyState` semilattice, monotonicity, and reserve safety -/

private theorem u64_max_comm (a b : UInt64) : max a b = max b a := by
  show (if a ≤ b then b else a) = (if b ≤ a then a else b)
  split <;> split
  · exact UInt64.le_antisymm ‹_› ‹_›
  · rfl
  · rfl
  · rename_i h1 h2; rw [UInt64.le_iff_toNat_le] at h1 h2; omega

private theorem u64_max_idem (a : UInt64) : max a a = a := by
  show (if a ≤ a then a else a) = a; simp

private theorem u64_max_assoc (a b c : UInt64) : max (max a b) c = max a (max b c) := by
  show (if (if a ≤ b then b else a) ≤ c then c else (if a ≤ b then b else a)) =
       (if a ≤ (if b ≤ c then c else b) then (if b ≤ c then c else b) else a)
  by_cases h1 : a ≤ b <;> by_cases h2 : b ≤ c <;> by_cases h3 : a ≤ c <;>
    simp only [h1, h2, h3, ↓reduceIte]
  all_goals
    rw [UInt64.le_iff_toNat_le] at *
    first | rfl | (apply UInt64.toNat_inj.mp; omega) | omega

private theorem u64_le_max_left (a b : UInt64) : a ≤ max a b := by
  show a ≤ if a ≤ b then b else a
  split
  · assumption
  · exact UInt64.le_refl a

private theorem u64_le_max_right (a b : UInt64) : b ≤ max a b := by
  rw [u64_max_comm]
  exact u64_le_max_left b a

private theorem isEmpty_iff_eq_empty (a : ByteArray) : a.isEmpty = true ↔ a = ByteArray.empty := by
  unfold ByteArray.isEmpty
  constructor
  · intro h
    have hsz : a.size = 0 := beq_iff_eq.mp h
    apply ba_ext
    have hl : a.data.toList.length = 0 := by rw [Array.length_toList]; exact hsz
    exact List.length_eq_zero_iff.mp hl
  · intro h; rw [h]; rfl

theorem mergeSfStructure_idem (a : ByteArray) : mergeSfStructure a a = (a, false) := by
  unfold mergeSfStructure
  by_cases he : a.isEmpty = true
  · simp [he]
  · simp [he, (ba_beq_iff a a).mpr rfl]

theorem mergeSfStructure_comm (a b : ByteArray) : mergeSfStructure a b = mergeSfStructure b a := by
  unfold mergeSfStructure
  by_cases ha : a.isEmpty = true <;> by_cases hb : b.isEmpty = true
  · have ha' := (isEmpty_iff_eq_empty a).mp ha
    have hb' := (isEmpty_iff_eq_empty b).mp hb
    simp [ha', hb']
  · simp [ha, hb]
  · simp [ha, hb]
  · by_cases hab : a = b
    · subst hab; simp [ha, (ba_beq_iff a a).mpr rfl]
    · have h1 : (a == b) = false := ba_beq_false hab
      have h2 : (b == a) = false := ba_beq_false (Ne.symm hab)
      simp [ha, hb, h1, h2, byteArrayMin_comm]

private theorem byteArrayMin_isEmpty_false {a b : ByteArray}
    (ha : a.isEmpty = false) (hb : b.isEmpty = false) : (byteArrayMin a b).isEmpty = false := by
  unfold byteArrayMin
  split <;> assumption

private theorem mergeSfStructure_assoc_fst (a b c : ByteArray) :
    (mergeSfStructure (mergeSfStructure a b).1 c).1 =
    (mergeSfStructure a (mergeSfStructure b c).1).1 := by
  unfold mergeSfStructure
  cases ha : a.isEmpty <;> cases hb : b.isEmpty <;> cases hc : c.isEmpty
  · by_cases hab : a = b <;> by_cases hbc : b = c
    · subst hab; subst hbc; simp [ha, (ba_beq_iff _ _).mpr rfl]
    · subst hab
      have hne : (a == c) = false := ba_beq_false hbc
      simp only [ha, (ba_beq_iff a a).mpr rfl, hne, Bool.false_eq_true, ↓reduceIte,
        byteArrayMin_isEmpty_false ha hc]
      by_cases hmin : a = byteArrayMin a c
      · rw [← hmin, (ba_beq_iff a a).mpr rfl]; simp
      · rw [ba_beq_false hmin]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [← byteArrayMin_assoc, byteArrayMin_idem]
    · subst hbc
      have hne : (a == b) = false := ba_beq_false hab
      simp only [hb, (ba_beq_iff b b).mpr rfl, hne, Bool.false_eq_true, ↓reduceIte,
        byteArrayMin_isEmpty_false ha hb]
      by_cases hmin : byteArrayMin a b = b
      · rw [hmin, (ba_beq_iff b b).mpr rfl]; simp
      · rw [ba_beq_false hmin]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [byteArrayMin_assoc, byteArrayMin_idem]
    · have hne1 : (a == b) = false := ba_beq_false hab
      have hne2 : (b == c) = false := ba_beq_false hbc
      simp only [hne1, hne2, Bool.false_eq_true, ↓reduceIte,
        byteArrayMin_isEmpty_false ha hb, byteArrayMin_isEmpty_false hb hc]
      have hif : ∀ x y : ByteArray,
          (if (x == y) = true then (x, false) else (byteArrayMin x y, true)).1 = byteArrayMin x y := by
        intro x y
        split
        · rename_i heq; rw [(ba_beq_iff x y).mp heq, byteArrayMin_idem]
        · rfl
      rw [hif, hif, byteArrayMin_assoc]
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hab : a = b
    · subst hab; simp [ha, (ba_beq_iff _ _).mpr rfl]
    · simp [hb, ba_beq_false hab, byteArrayMin_isEmpty_false ha hb]
  · simp [ha, hc]
  · simp [ha, hc]
  · simp [hb]
  · simp [hb]
  · simp [hb]
  · simp [hb]

private theorem mergeSfStructure_assoc_conflict (a b c : ByteArray) :
    ((mergeSfStructure a b).2 || (mergeSfStructure (mergeSfStructure a b).1 c).2) =
    ((mergeSfStructure b c).2 || (mergeSfStructure a (mergeSfStructure b c).1).2) := by
  unfold mergeSfStructure
  cases ha : a.isEmpty <;> cases hb : b.isEmpty <;> cases hc : c.isEmpty
  · by_cases hab : a = b <;> by_cases hbc : b = c
    · subst hab; subst hbc; simp [ha, (ba_beq_iff _ _).mpr rfl]
    · subst hab
      have hne : (a == c) = false := ba_beq_false hbc
      simp [ha, (ba_beq_iff a a).mpr rfl, hne]
    · subst hbc
      have hne : (a == b) = false := ba_beq_false hab
      simp [hb, (ba_beq_iff b b).mpr rfl, hne]
    · have hne1 : (a == b) = false := ba_beq_false hab
      have hne2 : (b == c) = false := ba_beq_false hbc
      simp [hne1, hne2]
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hab : a = b
    · subst hab; simp [ha, (ba_beq_iff _ _).mpr rfl]
    · simp [hb, ba_beq_false hab]
  · simp [ha, hc]
  · simp [ha, hc]
  · simp [hb]
  · simp [hb]
  · simp [hb]
  · simp [hb]

theorem ShrincsKeyState.merge_idem (a : ShrincsKeyState) :
    ShrincsKeyState.merge a a = a := by
  unfold ShrincsKeyState.merge
  simp [mergeSfStructure_idem, byteArrayMin_idem]

theorem ShrincsKeyState.merge_comm (a b : ShrincsKeyState) :
    ShrincsKeyState.merge a b = ShrincsKeyState.merge b a := by
  unfold ShrincsKeyState.merge
  rw [mergeSfStructure_comm a.sfStructure b.sfStructure, byteArrayMin_comm a.pubkey b.pubkey]
  simp only [ShrincsKeyState.mk.injEq, true_and]
  refine ⟨?_, Bool.or_comm _ _, ?_⟩
  · exact u64_max_comm a.nextCounter b.nextCounter
  · rw [Bool.or_comm a.compromised b.compromised]

theorem ShrincsKeyState.merge_assoc (a b c : ShrincsKeyState) :
    ShrincsKeyState.merge (ShrincsKeyState.merge a b) c =
      ShrincsKeyState.merge a (ShrincsKeyState.merge b c) := by
  unfold ShrincsKeyState.merge
  simp only [ShrincsKeyState.mk.injEq]
  refine ⟨byteArrayMin_assoc a.pubkey b.pubkey c.pubkey,
    mergeSfStructure_assoc_fst a.sfStructure b.sfStructure c.sfStructure,
    u64_max_assoc a.nextCounter b.nextCounter c.nextCounter,
    Bool.or_assoc _ _ _, ?_⟩
  have hcf := mergeSfStructure_assoc_conflict a.sfStructure b.sfStructure c.sfStructure
  cases ca : a.compromised <;> cases cb : b.compromised <;> cases cc : c.compromised <;>
    simp [hcf]

/-- Floor ordering on per-key SHRINCS states: same key, counter never decreases, exhaustion and
compromise flags are never cleared. -/
def FloorLe (a b : ShrincsKeyState) : Prop :=
  a.pubkey = b.pubkey ∧
  a.nextCounter ≤ b.nextCounter ∧
  (a.exhausted = true → b.exhausted = true) ∧
  (a.compromised = true → b.compromised = true)

theorem FloorLe.refl (a : ShrincsKeyState) : FloorLe a a :=
  ⟨rfl, UInt64.le_refl _, id, id⟩

theorem FloorLe.trans {a b c : ShrincsKeyState}
    (h1 : FloorLe a b) (h2 : FloorLe b c) : FloorLe a c :=
  ⟨h1.1.trans h2.1, UInt64.le_trans h1.2.1 h2.2.1,
   fun hx => h2.2.2.1 (h1.2.2.1 hx), fun hx => h2.2.2.2 (h1.2.2.2 hx)⟩

theorem FloorLe.forcedStateless {a b : ShrincsKeyState}
    (h : FloorLe a b) (hf : a.isForcedStateless = true) : b.isForcedStateless = true := by
  unfold ShrincsKeyState.isForcedStateless at hf ⊢
  rw [Bool.or_eq_true] at hf ⊢
  rcases hf with he | hc
  · exact Or.inl (h.2.2.1 he)
  · exact Or.inr (h.2.2.2 hc)

theorem FloorLe.toCounterState {a b : ShrincsKeyState}
    (h : FloorLe a b) : a.toCounterState ≤ b.toCounterState := by
  unfold ShrincsKeyState.toCounterState Winnow.Shrincs.State.CounterState.ofCounterFlags
  cases ha : a.isForcedStateless
  · cases hb : b.isForcedStateless
    · exact h.2.1
    · trivial
  · have hb := h.forcedStateless ha
    rw [hb]; trivial

theorem ShrincsKeyState.merge_ge_left (a b : ShrincsKeyState) :
    a.nextCounter ≤ (ShrincsKeyState.merge a b).nextCounter ∧
    (a.exhausted = true → (ShrincsKeyState.merge a b).exhausted = true) ∧
    (a.compromised = true → (ShrincsKeyState.merge a b).compromised = true) ∧
    (a.isForcedStateless = true → (ShrincsKeyState.merge a b).isForcedStateless = true) := by
  unfold ShrincsKeyState.merge ShrincsKeyState.isForcedStateless
  refine ⟨u64_le_max_left a.nextCounter b.nextCounter, fun h => by simp [h], fun h => by simp [h], fun h => ?_⟩
  rw [Bool.or_eq_true] at h ⊢
  rcases h with he | hc
  · exact Or.inl (by simp [he])
  · exact Or.inr (by simp [hc])

theorem ShrincsKeyState.merge_ge_right (a b : ShrincsKeyState) :
    b.nextCounter ≤ (ShrincsKeyState.merge a b).nextCounter ∧
    (b.exhausted = true → (ShrincsKeyState.merge a b).exhausted = true) ∧
    (b.compromised = true → (ShrincsKeyState.merge a b).compromised = true) ∧
    (b.isForcedStateless = true → (ShrincsKeyState.merge a b).isForcedStateless = true) := by
  rw [ShrincsKeyState.merge_comm]
  exact ShrincsKeyState.merge_ge_left b a

theorem ShrincsKeyState.merge_floorLe_left {a b : ShrincsKeyState} (hpk : a.pubkey = b.pubkey) :
    FloorLe a (ShrincsKeyState.merge a b) := by
  have hm := ShrincsKeyState.merge_ge_left a b
  refine ⟨?_, hm.1, hm.2.1, hm.2.2.1⟩
  unfold ShrincsKeyState.merge
  rw [hpk, byteArrayMin_idem]

theorem ShrincsKeyState.merge_floorLe_right {a b : ShrincsKeyState} (hpk : a.pubkey = b.pubkey) :
    FloorLe b (ShrincsKeyState.merge a b) := by
  rw [ShrincsKeyState.merge_comm]
  exact ShrincsKeyState.merge_floorLe_left hpk.symm

theorem ShrincsKeyState.applyReserve_monotone (s : ShrincsKeyState)
    (reservedCounter nextCounter : UInt64) (exhaustedAfter : Bool) :
    FloorLe s (s.applyReserve reservedCounter nextCounter exhaustedAfter) := by
  unfold ShrincsKeyState.applyReserve FloorLe
  refine ⟨rfl, u64_le_max_left _ _, fun h => by simp [h], fun h => by simp [h]⟩

theorem ShrincsKeyState.applyReserve_reuse_compromises (s : ShrincsKeyState)
    (reservedCounter nextCounter : UInt64) (exhaustedAfter : Bool)
    (h : reservedCounter < s.nextCounter ∨ s.exhausted = true ∨ s.compromised = true) :
    (s.applyReserve reservedCounter nextCounter exhaustedAfter).compromised = true := by
  unfold ShrincsKeyState.applyReserve
  rcases h with hlt | he | hc
  · simp [hlt]
  · simp [he]
  · simp [hc]

theorem ShrincsKeyState.planReserve_advances {s s' : ShrincsKeyState} {c : UInt64} {exh : Bool}
    (h : s.planReserve = some (c, s', exh)) :
    s.isForcedStateless = false ∧
    c = s.nextCounter ∧
    s.toCounterState < s'.toCounterState ∧
    FloorLe s s' := by
  unfold ShrincsKeyState.planReserve at h
  cases hf : s.isForcedStateless
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
    cases hl : Winnow.Shrincs.sfLeafSelect s.sfStructure (some s.nextCounter) with
    | none => rw [hl] at h; cases h
    | some pos =>
      rw [hl] at h
      dsimp only at h
      split at h
      · rename_i hno_ovf
        injection h with ht
        injection ht with hc1 ht2
        injection ht2 with hs' _
        rw [← hc1, ← hs']
        have hlt : s.nextCounter < s.nextCounter + 1 := by
          rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt hno_ovf]
          omega
        refine ⟨rfl, rfl, ?_, ⟨rfl, UInt64.le_of_lt hlt, fun h => by simp [h], fun h => h⟩⟩
        unfold ShrincsKeyState.toCounterState Winnow.Shrincs.State.CounterState.ofCounterFlags
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        split
        · trivial
        · exact hlt
      · injection h with ht
        injection ht with hc1 ht2
        injection ht2 with hs' _
        rw [← hc1, ← hs']
        refine ⟨rfl, rfl, ?_, ⟨rfl, UInt64.le_refl _, fun _ => rfl, fun h => h⟩⟩
        unfold ShrincsKeyState.toCounterState Winnow.Shrincs.State.CounterState.ofCounterFlags
        rw [hf]
        simp only [Bool.false_eq_true, ↓reduceIte, ShrincsKeyState.isForcedStateless, Bool.true_or]
        trivial
  · simp [hf] at h

/-! ## 4. Sorted `ShrincsKeyState` maps (`normalizeShrincs`, `mergeSortedShrincs`, `mergeShrincsList`) -/

/-- Strictly sorted by `byteArrayLt` on `pubkey` (implying unique public keys). -/
def SortedShrincs (xs : List ShrincsKeyState) : Prop :=
  xs.Pairwise (fun a b => byteArrayLt a.pubkey b.pubkey = true)

private theorem lookupShrincs_nil (pk : ByteArray) : lookupShrincs [] pk = none := rfl

private theorem lookupShrincs_cons (x : ShrincsKeyState) (xs : List ShrincsKeyState) (pk : ByteArray) :
    lookupShrincs (x :: xs) pk = if x.pubkey == pk then some x else lookupShrincs xs pk := rfl

private theorem mergeSortedShrincs_nil_left (ys : List ShrincsKeyState) :
    mergeSortedShrincs [] ys = ys := by
  simp [mergeSortedShrincs]

private theorem mergeSortedShrincs_nil_right (xs : List ShrincsKeyState) :
    mergeSortedShrincs xs [] = xs := by
  cases xs <;> simp [mergeSortedShrincs]

private theorem lookupShrincs_mem {xs : List ShrincsKeyState} {pk : ByteArray} {k : ShrincsKeyState}
    (h : lookupShrincs xs pk = some k) : k ∈ xs ∧ k.pubkey = pk := by
  induction xs with
  | nil => cases h
  | cons x rest ih =>
    unfold lookupShrincs at h
    by_cases heq : x.pubkey = pk
    · simp only [(ba_beq_iff _ _).mpr heq, ↓reduceIte] at h
      injection h with hx
      rw [← hx]
      exact ⟨List.mem_cons_self, heq⟩
    · simp only [ba_beq_false heq, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨hm, hp⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ hm, hp⟩

private theorem lookupShrincs_none_of_lt {xs : List ShrincsKeyState} {pk : ByteArray}
    (h : ∀ x ∈ xs, byteArrayLt pk x.pubkey = true) : lookupShrincs xs pk = none := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    unfold lookupShrincs
    have hlt := h x List.mem_cons_self
    have hne : x.pubkey ≠ pk := (byteArrayLt_ne hlt).symm
    simp only [ba_beq_false hne, Bool.false_eq_true, ↓reduceIte]
    exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem lookupShrincs_sorted_head_none {x : ShrincsKeyState} {xs : List ShrincsKeyState}
    (hs : SortedShrincs (x :: xs)) : lookupShrincs xs x.pubkey = none :=
  lookupShrincs_none_of_lt (List.pairwise_cons.mp hs).1

private theorem lookupShrincs_sorted_lt_none {x : ShrincsKeyState} {xs : List ShrincsKeyState}
    {pk : ByteArray} (hs : SortedShrincs (x :: xs)) (hlt : byteArrayLt pk x.pubkey = true) :
    lookupShrincs (x :: xs) pk = none := by
  apply lookupShrincs_none_of_lt
  intro y hy
  rw [List.mem_cons] at hy
  rcases hy with rfl | hy
  · exact hlt
  · exact byteArrayLt_trans hlt ((List.pairwise_cons.mp hs).1 y hy)

private theorem upsertSortedShrincs_mem {xs : List ShrincsKeyState} {k y : ShrincsKeyState}
    (hy : y ∈ upsertSortedShrincs xs k) :
    y.pubkey = k.pubkey ∨ ∃ x ∈ xs, y.pubkey = x.pubkey := by
  induction xs with
  | nil =>
    simp only [upsertSortedShrincs, List.mem_singleton] at hy
    left; rw [hy]
  | cons x rest ih =>
    unfold upsertSortedShrincs at hy
    by_cases heq : x.pubkey = k.pubkey
    · simp only [(ba_beq_iff _ _).mpr heq, ↓reduceIte, List.mem_cons] at hy
      rcases hy with rfl | hy
      · left; unfold ShrincsKeyState.merge; rw [heq, byteArrayMin_idem]
      · right; exact ⟨y, List.mem_cons_of_mem _ hy, rfl⟩
    · simp only [ba_beq_false heq, Bool.false_eq_true, ↓reduceIte] at hy
      split at hy
      · rw [List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact Or.inl rfl
        · exact Or.inr ⟨y, hy, rfl⟩
      · rw [List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact Or.inr ⟨y, List.mem_cons_self, rfl⟩
        · rcases ih hy with hk | ⟨z, hz, hp⟩
          · exact Or.inl hk
          · exact Or.inr ⟨z, List.mem_cons_of_mem _ hz, hp⟩

theorem upsertSortedShrincs_sorted {xs : List ShrincsKeyState} (hs : SortedShrincs xs)
    (k : ShrincsKeyState) : SortedShrincs (upsertSortedShrincs xs k) := by
  induction xs with
  | nil => simp [SortedShrincs, upsertSortedShrincs]
  | cons x rest ih =>
    obtain ⟨hall, hrest⟩ := List.pairwise_cons.mp hs
    unfold upsertSortedShrincs
    by_cases heq : x.pubkey = k.pubkey
    · simp only [(ba_beq_iff _ _).mpr heq, ↓reduceIte]
      apply List.pairwise_cons.mpr
      refine ⟨fun y hy => ?_, hrest⟩
      have hp : (ShrincsKeyState.merge x k).pubkey = x.pubkey := by
        unfold ShrincsKeyState.merge; rw [heq, byteArrayMin_idem]
      rw [hp]
      exact hall y hy
    · simp only [ba_beq_false heq, Bool.false_eq_true, ↓reduceIte]
      cases hlt : byteArrayLt k.pubkey x.pubkey
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hxlt : byteArrayLt x.pubkey k.pubkey = true := by
          cases hxk : byteArrayLt x.pubkey k.pubkey
          · exact absurd (eq_of_not_byteArrayLt hxk hlt) heq
          · rfl
        apply List.pairwise_cons.mpr
        refine ⟨fun y hy => ?_, ih hrest⟩
        rcases upsertSortedShrincs_mem hy with hpk | ⟨z, hz, hpk⟩
        · rw [hpk]; exact hxlt
        · rw [hpk]; exact hall z hz
      · simp only [↓reduceIte]
        apply List.pairwise_cons.mpr
        refine ⟨fun y hy => ?_, List.pairwise_cons.mpr ⟨hall, hrest⟩⟩
        rw [List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact hlt
        · exact byteArrayLt_trans hlt (hall y hy)

theorem upsertSortedShrincs_lookup {xs : List ShrincsKeyState} (hs : SortedShrincs xs)
    (k : ShrincsKeyState) (pk : ByteArray) :
    lookupShrincs (upsertSortedShrincs xs k) pk =
      if pk = k.pubkey then
        match lookupShrincs xs pk with
        | none => some k
        | some old => some (ShrincsKeyState.merge old k)
      else
        lookupShrincs xs pk := by
  induction xs with
  | nil =>
    unfold upsertSortedShrincs
    rw [lookupShrincs_cons, lookupShrincs_nil]
    by_cases hpk : pk = k.pubkey
    · subst hpk; simp [(ba_beq_iff _ _).mpr rfl]
    · simp [hpk, ba_beq_false (Ne.symm hpk)]
  | cons x rest ih =>
    obtain ⟨_, hrest⟩ := List.pairwise_cons.mp hs
    unfold upsertSortedShrincs
    by_cases hxk : x.pubkey = k.pubkey
    · simp only [(ba_beq_iff _ _).mpr hxk, ↓reduceIte]
      have hmp : (ShrincsKeyState.merge x k).pubkey = x.pubkey := by
        unfold ShrincsKeyState.merge; rw [hxk, byteArrayMin_idem]
      rw [lookupShrincs_cons, lookupShrincs_cons, hmp]
      by_cases hpk : pk = k.pubkey
      · have hxp : x.pubkey = pk := hxk.trans hpk.symm
        rw [ite_eq_left hpk, (ba_beq_iff _ _).mpr hxp]
        simp
      · have hxp : x.pubkey ≠ pk := fun h => hpk (h.symm.trans hxk)
        rw [ite_eq_right hpk, ba_beq_false hxp]
        simp
    · simp only [ba_beq_false hxk, Bool.false_eq_true, ↓reduceIte]
      cases hlt : byteArrayLt k.pubkey x.pubkey
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [lookupShrincs_cons, lookupShrincs_cons]
        by_cases hxp : x.pubkey = pk
        · have hne_pk : pk ≠ k.pubkey := fun h => hxk (hxp.trans h)
          rw [ite_eq_right hne_pk, (ba_beq_iff _ _).mpr hxp]
          simp
        · simp only [ba_beq_false hxp, Bool.false_eq_true, ↓reduceIte]
          exact ih hrest
      · simp only [↓reduceIte]
        by_cases hpk : pk = k.pubkey
        · subst hpk
          have hnone : lookupShrincs (x :: rest) k.pubkey = none :=
            lookupShrincs_sorted_lt_none hs hlt
          rw [ite_eq_left rfl, hnone, lookupShrincs_cons, (ba_beq_iff _ _).mpr rfl]
          simp
        · rw [ite_eq_right hpk, lookupShrincs_cons, ba_beq_false (Ne.symm hpk)]
          simp

theorem updateSortedShrincs_lookup {xs : List ShrincsKeyState} (hs : SortedShrincs xs)
    (pk : ByteArray) (onMissing : ShrincsKeyState) (onFound : ShrincsKeyState → ShrincsKeyState)
    (hmiss : onMissing.pubkey = pk) (hfound : ∀ x, (onFound x).pubkey = x.pubkey) (q : ByteArray) :
    lookupShrincs (updateSortedShrincs xs pk onMissing onFound) q =
      if q = pk then
        match lookupShrincs xs pk with
        | none => some onMissing
        | some old => some (onFound old)
      else
        lookupShrincs xs q := by
  induction xs with
  | nil =>
    unfold updateSortedShrincs
    rw [lookupShrincs_cons, lookupShrincs_nil, lookupShrincs_nil]
    by_cases hqp : q = pk
    · subst hqp; simp [hmiss, (ba_beq_iff _ _).mpr rfl]
    · simp [hqp, hmiss, ba_beq_false (Ne.symm hqp)]
  | cons x rest ih =>
    obtain ⟨_, hrest⟩ := List.pairwise_cons.mp hs
    unfold updateSortedShrincs
    by_cases hxp : x.pubkey = pk
    · simp only [(ba_beq_iff _ _).mpr hxp, ↓reduceIte]
      rw [lookupShrincs_cons, hfound x]
      by_cases hqp : q = pk
      · rw [ite_eq_left hqp, hqp, lookupShrincs_cons, (ba_beq_iff _ _).mpr hxp]
        simp
      · have hxq : x.pubkey ≠ q := fun h => hqp (h.symm.trans hxp)
        rw [ite_eq_right hqp, lookupShrincs_cons, ba_beq_false hxq]
        simp
    · simp only [ba_beq_false hxp, Bool.false_eq_true, ↓reduceIte]
      cases hlt : byteArrayLt pk x.pubkey
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [lookupShrincs_cons]
        by_cases hxq : x.pubkey = q
        · have hne : q ≠ pk := fun h => hxp (hxq.trans h)
          rw [ite_eq_right hne, lookupShrincs_cons, (ba_beq_iff _ _).mpr hxq]
          simp
        · rw [ba_beq_false hxq]
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hlk_pk : lookupShrincs (x :: rest) pk = lookupShrincs rest pk := by
            rw [lookupShrincs_cons, ba_beq_false hxp]; simp
          have hlk_q : lookupShrincs (x :: rest) q = lookupShrincs rest q := by
            rw [lookupShrincs_cons, ba_beq_false hxq]; simp
          rw [hlk_pk, hlk_q]
          exact ih hrest
      · simp only [↓reduceIte]
        by_cases hqp : q = pk
        · subst hqp
          have hnone : lookupShrincs (x :: rest) q = none := lookupShrincs_sorted_lt_none hs hlt
          rw [ite_eq_left rfl, hnone, lookupShrincs_cons, hmiss, (ba_beq_iff _ _).mpr rfl]
          simp
        · rw [ite_eq_right hqp, lookupShrincs_cons, hmiss, ba_beq_false (Ne.symm hqp)]
          simp

private theorem foldl_upsert_sorted (xs : List ShrincsKeyState) :
    ∀ (acc : List ShrincsKeyState), SortedShrincs acc →
      SortedShrincs (xs.foldl upsertSortedShrincs acc) := by
  induction xs with
  | nil => intro acc h; exact h
  | cons x rest ih =>
    intro acc h
    exact ih _ (upsertSortedShrincs_sorted h x)

theorem normalizeShrincs_sorted (xs : List ShrincsKeyState) :
    SortedShrincs (normalizeShrincs xs) :=
  foldl_upsert_sorted xs [] (by simp [SortedShrincs])

private theorem foldl_upsert_preserves_acc (xs : List ShrincsKeyState) :
    ∀ (acc : List ShrincsKeyState) (pk : ByteArray) (k : ShrincsKeyState),
      SortedShrincs acc → lookupShrincs acc pk = some k →
      ∃ k', lookupShrincs (xs.foldl upsertSortedShrincs acc) pk = some k' ∧ FloorLe k k' := by
  induction xs with
  | nil => intro acc pk k _ h; exact ⟨k, h, FloorLe.refl k⟩
  | cons x rest ih =>
    intro acc pk k hacc hlk
    have hstep := upsertSortedShrincs_lookup hacc x pk
    by_cases hpk : pk = x.pubkey
    · rw [ite_eq_left hpk, hlk] at hstep
      have hfl : FloorLe k (ShrincsKeyState.merge k x) :=
        ShrincsKeyState.merge_floorLe_left ((lookupShrincs_mem hlk).2.trans hpk)
      obtain ⟨k', hlk', hfl'⟩ := ih (upsertSortedShrincs acc x) pk (ShrincsKeyState.merge k x)
        (upsertSortedShrincs_sorted hacc x) hstep
      exact ⟨k', hlk', hfl.trans hfl'⟩
    · rw [ite_eq_right hpk, hlk] at hstep
      exact ih (upsertSortedShrincs acc x) pk k (upsertSortedShrincs_sorted hacc x) hstep

private theorem foldl_upsert_floor_of_mem (xs : List ShrincsKeyState) :
    ∀ (acc : List ShrincsKeyState) (k : ShrincsKeyState),
      SortedShrincs acc → k ∈ xs →
      ∃ k', lookupShrincs (xs.foldl upsertSortedShrincs acc) k.pubkey = some k' ∧ FloorLe k k' := by
  induction xs with
  | nil => intro _ _ _ h; cases h
  | cons x rest ih =>
    intro acc k hacc hmem
    rw [List.mem_cons] at hmem
    rcases hmem with rfl | hmem
    · have hstep := upsertSortedShrincs_lookup hacc k k.pubkey
      rw [ite_eq_left rfl] at hstep
      cases hlk : lookupShrincs acc k.pubkey with
      | none =>
        rw [hlk] at hstep
        exact foldl_upsert_preserves_acc rest (upsertSortedShrincs acc k) k.pubkey k
          (upsertSortedShrincs_sorted hacc k) hstep
      | some old =>
        rw [hlk] at hstep
        have hfl : FloorLe k (ShrincsKeyState.merge old k) :=
          ShrincsKeyState.merge_floorLe_right (lookupShrincs_mem hlk).2
        obtain ⟨k', hlk', hfl'⟩ := foldl_upsert_preserves_acc rest (upsertSortedShrincs acc k)
          k.pubkey (ShrincsKeyState.merge old k) (upsertSortedShrincs_sorted hacc k) hstep
        exact ⟨k', hlk', hfl.trans hfl'⟩
    · exact ih (upsertSortedShrincs acc x) k (upsertSortedShrincs_sorted hacc x) hmem

theorem normalizeShrincs_floor_of_lookup {xs : List ShrincsKeyState} {pk : ByteArray} {k : ShrincsKeyState}
    (h : lookupShrincs xs pk = some k) :
    ∃ k', lookupShrincs (normalizeShrincs xs) pk = some k' ∧ FloorLe k k' := by
  obtain ⟨hmem, hpk⟩ := lookupShrincs_mem h
  rw [← hpk]
  exact foldl_upsert_floor_of_mem xs [] k (by simp [SortedShrincs]) hmem

private theorem upsertSortedShrincs_append_of_gt : ∀ (xs : List ShrincsKeyState) (k : ShrincsKeyState),
    (∀ x ∈ xs, byteArrayLt x.pubkey k.pubkey = true) →
    upsertSortedShrincs xs k = xs ++ [k]
  | [], _, _ => rfl
  | x :: rest, k, hgt => by
    have hxk := hgt x List.mem_cons_self
    have hne : x.pubkey ≠ k.pubkey := byteArrayLt_ne hxk
    have hnotlt : byteArrayLt k.pubkey x.pubkey = false := byteArrayLt_asymm hxk
    unfold upsertSortedShrincs
    simp only [ba_beq_false hne, hnotlt, Bool.false_eq_true, ↓reduceIte, List.cons_append]
    congr 1
    exact upsertSortedShrincs_append_of_gt rest k (fun y hy => hgt y (List.mem_cons_of_mem _ hy))

private theorem foldl_upsert_of_sorted : ∀ (xs acc : List ShrincsKeyState),
    SortedShrincs xs →
    (∀ a ∈ acc, ∀ x ∈ xs, byteArrayLt a.pubkey x.pubkey = true) →
    xs.foldl upsertSortedShrincs acc = acc ++ xs
  | [], acc, _, _ => by simp
  | x :: rest, acc, hs, hlt => by
    obtain ⟨hall, hrest⟩ := List.pairwise_cons.mp hs
    simp only [List.foldl_cons]
    rw [upsertSortedShrincs_append_of_gt acc x (fun a ha => hlt a ha x List.mem_cons_self)]
    rw [foldl_upsert_of_sorted rest (acc ++ [x]) hrest]
    · simp [List.append_assoc]
    · intro a ha y hy
      rw [List.mem_append, List.mem_singleton] at ha
      rcases ha with ha | rfl
      · exact hlt a ha y (List.mem_cons_of_mem _ hy)
      · exact hall y hy

theorem normalizeShrincs_eq_of_sorted {xs : List ShrincsKeyState} (hs : SortedShrincs xs) :
    normalizeShrincs xs = xs := by
  unfold normalizeShrincs
  rw [foldl_upsert_of_sorted xs [] hs (fun _ h => by cases h), List.nil_append]

theorem normalizeShrincs_idem (xs : List ShrincsKeyState) :
    normalizeShrincs (normalizeShrincs xs) = normalizeShrincs xs :=
  normalizeShrincs_eq_of_sorted (normalizeShrincs_sorted xs)

theorem mergeSortedShrincs_lookup : ∀ {xs ys : List ShrincsKeyState},
    SortedShrincs xs → SortedShrincs ys → ∀ (pk : ByteArray),
    lookupShrincs (mergeSortedShrincs xs ys) pk =
      match lookupShrincs xs pk, lookupShrincs ys pk with
      | none, none => none
      | some a, none => some a
      | none, some b => some b
      | some a, some b => some (ShrincsKeyState.merge a b)
  | [], ys, _, _, pk => by
    unfold mergeSortedShrincs
    change lookupShrincs ys pk =
      match none, lookupShrincs ys pk with
      | none, none => none
      | some a, none => some a
      | none, some b => some b
      | some a, some b => some (ShrincsKeyState.merge a b)
    cases lookupShrincs ys pk <;> rfl
  | x :: xs, [], _, _, pk => by
    unfold mergeSortedShrincs
    change lookupShrincs (x :: xs) pk =
      match lookupShrincs (x :: xs) pk, none with
      | none, none => none
      | some a, none => some a
      | none, some b => some b
      | some a, some b => some (ShrincsKeyState.merge a b)
    cases lookupShrincs (x :: xs) pk <;> rfl
  | x :: xs, y :: ys, hxs, hys, pk => by
    obtain ⟨_, hxs'⟩ := List.pairwise_cons.mp hxs
    obtain ⟨_, hys'⟩ := List.pairwise_cons.mp hys
    unfold mergeSortedShrincs
    by_cases hxy : x.pubkey = y.pubkey
    · simp only [(ba_beq_iff _ _).mpr hxy, ↓reduceIte]
      have hmp : (ShrincsKeyState.merge x y).pubkey = x.pubkey := by
        unfold ShrincsKeyState.merge; rw [hxy, byteArrayMin_idem]
      by_cases hxp : x.pubkey = pk
      · have hyp : y.pubkey = pk := hxy.symm.trans hxp
        have h1 : lookupShrincs (ShrincsKeyState.merge x y :: mergeSortedShrincs xs ys) pk =
            some (ShrincsKeyState.merge x y) := by
          unfold lookupShrincs; rw [hmp]; simp [(ba_beq_iff _ _).mpr hxp]
        have h2 : lookupShrincs (x :: xs) pk = some x := by
          unfold lookupShrincs; simp [(ba_beq_iff _ _).mpr hxp]
        have h3 : lookupShrincs (y :: ys) pk = some y := by
          unfold lookupShrincs; simp [(ba_beq_iff _ _).mpr hyp]
        rw [h1, h2, h3]
      · have hyp : y.pubkey ≠ pk := fun h => hxp (hxy.trans h)
        have h1 : lookupShrincs (ShrincsKeyState.merge x y :: mergeSortedShrincs xs ys) pk =
            lookupShrincs (mergeSortedShrincs xs ys) pk := by
          rw [lookupShrincs_cons, hmp, ba_beq_false hxp]; simp
        have h2 : lookupShrincs (x :: xs) pk = lookupShrincs xs pk := by
          rw [lookupShrincs_cons, ba_beq_false hxp]; simp
        have h3 : lookupShrincs (y :: ys) pk = lookupShrincs ys pk := by
          rw [lookupShrincs_cons, ba_beq_false hyp]; simp
        rw [h1, h2, h3]
        exact mergeSortedShrincs_lookup hxs' hys' pk
    · simp only [ba_beq_false hxy, Bool.false_eq_true, ↓reduceIte]
      cases hlt : byteArrayLt x.pubkey y.pubkey
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hylt : byteArrayLt y.pubkey x.pubkey = true := by
          cases hyx : byteArrayLt y.pubkey x.pubkey
          · exact absurd (eq_of_not_byteArrayLt hlt hyx) hxy
          · rfl
        by_cases hyp : y.pubkey = pk
        · subst hyp
          have h1 : lookupShrincs (y :: mergeSortedShrincs (x :: xs) ys) y.pubkey = some y := by
            rw [lookupShrincs_cons, (ba_beq_iff _ _).mpr rfl]; simp
          have h2 : lookupShrincs (x :: xs) y.pubkey = none := lookupShrincs_sorted_lt_none hxs hylt
          have h3 : lookupShrincs (y :: ys) y.pubkey = some y := by
            rw [lookupShrincs_cons, (ba_beq_iff _ _).mpr rfl]; simp
          rw [h1, h2, h3]
        · have hstep_l : lookupShrincs (y :: mergeSortedShrincs (x :: xs) ys) pk =
              lookupShrincs (mergeSortedShrincs (x :: xs) ys) pk := by
            rw [lookupShrincs_cons, ba_beq_false hyp]; simp
          have hstep_r : lookupShrincs (y :: ys) pk = lookupShrincs ys pk := by
            rw [lookupShrincs_cons, ba_beq_false hyp]; simp
          rw [hstep_l, hstep_r]
          exact mergeSortedShrincs_lookup hxs hys' pk
      · simp only [↓reduceIte]
        by_cases hxp : x.pubkey = pk
        · subst hxp
          have h1 : lookupShrincs (x :: mergeSortedShrincs xs (y :: ys)) x.pubkey = some x := by
            rw [lookupShrincs_cons, (ba_beq_iff _ _).mpr rfl]; simp
          have h2 : lookupShrincs (x :: xs) x.pubkey = some x := by
            rw [lookupShrincs_cons, (ba_beq_iff _ _).mpr rfl]; simp
          have h3 : lookupShrincs (y :: ys) x.pubkey = none := lookupShrincs_sorted_lt_none hys hlt
          rw [h1, h2, h3]
        · have hstep_l : lookupShrincs (x :: mergeSortedShrincs xs (y :: ys)) pk =
              lookupShrincs (mergeSortedShrincs xs (y :: ys)) pk := by
            rw [lookupShrincs_cons, ba_beq_false hxp]; simp
          have hstep_r : lookupShrincs (x :: xs) pk = lookupShrincs xs pk := by
            rw [lookupShrincs_cons, ba_beq_false hxp]; simp
          rw [hstep_l, hstep_r]
          exact mergeSortedShrincs_lookup hxs' hys pk

private theorem mergeSortedShrincs_mem : ∀ {xs ys : List ShrincsKeyState} {z : ShrincsKeyState},
    z ∈ mergeSortedShrincs xs ys →
    (∃ x ∈ xs, z.pubkey = x.pubkey) ∨ (∃ y ∈ ys, z.pubkey = y.pubkey)
  | [], ys, z, hz => by rw [mergeSortedShrincs_nil_left] at hz; exact Or.inr ⟨z, hz, rfl⟩
  | x :: xs, [], z, hz => by rw [mergeSortedShrincs_nil_right] at hz; exact Or.inl ⟨z, hz, rfl⟩
  | x :: xs, y :: ys, z, hz => by
    unfold mergeSortedShrincs at hz
    by_cases hxy : x.pubkey = y.pubkey
    · simp only [(ba_beq_iff _ _).mpr hxy, ↓reduceIte, List.mem_cons] at hz
      rcases hz with rfl | hz
      · left; refine ⟨x, List.mem_cons_self, ?_⟩
        unfold ShrincsKeyState.merge; rw [hxy, byteArrayMin_idem]
      · rcases mergeSortedShrincs_mem hz with ⟨a, ha, hp⟩ | ⟨b, hb, hp⟩
        · exact Or.inl ⟨a, List.mem_cons_of_mem _ ha, hp⟩
        · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, hp⟩
    · simp only [ba_beq_false hxy, Bool.false_eq_true, ↓reduceIte] at hz
      split at hz
      · rw [List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact Or.inl ⟨z, List.mem_cons_self, rfl⟩
        · rcases mergeSortedShrincs_mem hz with ⟨a, ha, hp⟩ | ⟨b, hb, hp⟩
          · exact Or.inl ⟨a, List.mem_cons_of_mem _ ha, hp⟩
          · exact Or.inr ⟨b, hb, hp⟩
      · rw [List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact Or.inr ⟨z, List.mem_cons_self, rfl⟩
        · rcases mergeSortedShrincs_mem hz with ⟨a, ha, hp⟩ | ⟨b, hb, hp⟩
          · exact Or.inl ⟨a, ha, hp⟩
          · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, hp⟩

theorem mergeSortedShrincs_sorted : ∀ {xs ys : List ShrincsKeyState},
    SortedShrincs xs → SortedShrincs ys → SortedShrincs (mergeSortedShrincs xs ys)
  | [], ys, _, hys => by rw [mergeSortedShrincs_nil_left]; exact hys
  | x :: xs, [], hxs, _ => by rw [mergeSortedShrincs_nil_right]; exact hxs
  | x :: xs, y :: ys, hxs, hys => by
    obtain ⟨hx_all, hxs'⟩ := List.pairwise_cons.mp hxs
    obtain ⟨hy_all, hys'⟩ := List.pairwise_cons.mp hys
    unfold mergeSortedShrincs
    by_cases hxy : x.pubkey = y.pubkey
    · simp only [(ba_beq_iff _ _).mpr hxy, ↓reduceIte]
      apply List.pairwise_cons.mpr
      refine ⟨fun z hz => ?_, mergeSortedShrincs_sorted hxs' hys'⟩
      have hmp : (ShrincsKeyState.merge x y).pubkey = x.pubkey := by
        unfold ShrincsKeyState.merge; rw [hxy, byteArrayMin_idem]
      rw [hmp]
      rcases mergeSortedShrincs_mem hz with ⟨a, ha, hp⟩ | ⟨b, hb, hp⟩
      · rw [hp]; exact hx_all a ha
      · rw [hp, hxy]; exact hy_all b hb
    · simp only [ba_beq_false hxy, Bool.false_eq_true, ↓reduceIte]
      cases hlt : byteArrayLt x.pubkey y.pubkey
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hylt : byteArrayLt y.pubkey x.pubkey = true := by
          cases hyx : byteArrayLt y.pubkey x.pubkey
          · exact absurd (eq_of_not_byteArrayLt hlt hyx) hxy
          · rfl
        apply List.pairwise_cons.mpr
        refine ⟨fun z hz => ?_, mergeSortedShrincs_sorted hxs hys'⟩
        rcases mergeSortedShrincs_mem hz with ⟨a, ha, hp⟩ | ⟨b, hb, hp⟩
        · rw [hp]
          rw [List.mem_cons] at ha
          rcases ha with rfl | ha
          · exact hylt
          · exact byteArrayLt_trans hylt (hx_all a ha)
        · rw [hp]; exact hy_all b hb
      · simp only [↓reduceIte]
        apply List.pairwise_cons.mpr
        refine ⟨fun z hz => ?_, mergeSortedShrincs_sorted hxs' hys⟩
        rcases mergeSortedShrincs_mem hz with ⟨a, ha, hp⟩ | ⟨b, hb, hp⟩
        · rw [hp]; exact hx_all a ha
        · rw [hp]
          rw [List.mem_cons] at hb
          rcases hb with rfl | hb
          · exact hlt
          · exact byteArrayLt_trans hlt (hy_all b hb)

/-- Two strictly sorted `ShrincsKeyState` lists with identical lookups are identical. -/
private theorem sortedShrincs_ext : ∀ {xs ys : List ShrincsKeyState},
    SortedShrincs xs → SortedShrincs ys →
    (∀ pk, lookupShrincs xs pk = lookupShrincs ys pk) → xs = ys
  | [], [], _, _, _ => rfl
  | [], y :: ys, _, _, h => by
    have hy := h y.pubkey
    simp [lookupShrincs, (ba_beq_iff _ _).mpr rfl] at hy
  | x :: xs, [], _, _, h => by
    have hx := h x.pubkey
    simp [lookupShrincs, (ba_beq_iff _ _).mpr rfl] at hx
  | x :: xs, y :: ys, hxs, hys, h => by
    obtain ⟨_, hxs'⟩ := List.pairwise_cons.mp hxs
    obtain ⟨_, hys'⟩ := List.pairwise_cons.mp hys
    have hxy : x.pubkey = y.pubkey := by
      cases hlt : byteArrayLt x.pubkey y.pubkey
      · cases hgt : byteArrayLt y.pubkey x.pubkey
        · exact eq_of_not_byteArrayLt hlt hgt
        · have hy := h y.pubkey
          rw [lookupShrincs_sorted_lt_none hxs hgt] at hy
          simp [lookupShrincs, (ba_beq_iff _ _).mpr rfl] at hy
      · have hx := h x.pubkey
        rw [lookupShrincs_sorted_lt_none hys hlt] at hx
        simp [lookupShrincs, (ba_beq_iff _ _).mpr rfl] at hx
    have hxeq : x = y := by
      have hx := h x.pubkey
      simp [lookupShrincs, hxy, (ba_beq_iff _ _).mpr rfl] at hx
      exact hx
    subst hxeq
    congr 1
    apply sortedShrincs_ext hxs' hys'
    intro pk
    by_cases hxp : x.pubkey = pk
    · subst hxp
      rw [lookupShrincs_sorted_head_none hxs, lookupShrincs_sorted_head_none hys]
    · have hpk := h pk
      simp only [lookupShrincs, ba_beq_false hxp, Bool.false_eq_true, ↓reduceIte] at hpk
      exact hpk

/-- **`mergeShrincsList` is unconditionally commutative.** -/
theorem mergeShrincsList_comm (a b : List ShrincsKeyState) :
    mergeShrincsList a b = mergeShrincsList b a := by
  unfold mergeShrincsList
  have ha := normalizeShrincs_sorted a
  have hb := normalizeShrincs_sorted b
  apply sortedShrincs_ext (mergeSortedShrincs_sorted ha hb) (mergeSortedShrincs_sorted hb ha)
  intro pk
  rw [mergeSortedShrincs_lookup ha hb pk, mergeSortedShrincs_lookup hb ha pk]
  cases lookupShrincs (normalizeShrincs a) pk <;> cases lookupShrincs (normalizeShrincs b) pk <;>
    simp [ShrincsKeyState.merge_comm]

/-- **`mergeShrincsList` is unconditionally associative.** -/
theorem mergeShrincsList_assoc (a b c : List ShrincsKeyState) :
    mergeShrincsList (mergeShrincsList a b) c = mergeShrincsList a (mergeShrincsList b c) := by
  unfold mergeShrincsList
  have ha := normalizeShrincs_sorted a
  have hb := normalizeShrincs_sorted b
  have hc := normalizeShrincs_sorted c
  have hab := mergeSortedShrincs_sorted ha hb
  have hbc := mergeSortedShrincs_sorted hb hc
  rw [normalizeShrincs_eq_of_sorted hab, normalizeShrincs_eq_of_sorted hbc]
  apply sortedShrincs_ext (mergeSortedShrincs_sorted hab hc) (mergeSortedShrincs_sorted ha hbc)
  intro pk
  rw [mergeSortedShrincs_lookup hab hc pk, mergeSortedShrincs_lookup ha hb pk,
      mergeSortedShrincs_lookup ha hbc pk, mergeSortedShrincs_lookup hb hc pk]
  cases lookupShrincs (normalizeShrincs a) pk <;>
    cases lookupShrincs (normalizeShrincs b) pk <;>
    cases lookupShrincs (normalizeShrincs c) pk <;>
    simp [ShrincsKeyState.merge_assoc]

/-- **`mergeShrincsList` is idempotent (yielding `normalizeShrincs a`, and `a` itself when sorted).** -/
theorem mergeShrincsList_idem (a : List ShrincsKeyState) :
    mergeShrincsList a a = normalizeShrincs a := by
  unfold mergeShrincsList
  have ha := normalizeShrincs_sorted a
  apply sortedShrincs_ext (mergeSortedShrincs_sorted ha ha) ha
  intro pk
  rw [mergeSortedShrincs_lookup ha ha pk]
  cases lookupShrincs (normalizeShrincs a) pk <;> simp [ShrincsKeyState.merge_idem]

theorem mergeShrincsList_ge_left {a b : List ShrincsKeyState} {pk : ByteArray} {k : ShrincsKeyState}
    (h : lookupShrincs a pk = some k) :
    ∃ m, lookupShrincs (mergeShrincsList a b) pk = some m ∧ FloorLe k m := by
  obtain ⟨k', hlk', hfl1⟩ := normalizeShrincs_floor_of_lookup h
  unfold mergeShrincsList
  have ha := normalizeShrincs_sorted a
  have hb := normalizeShrincs_sorted b
  have hlook := mergeSortedShrincs_lookup ha hb pk
  rw [hlk'] at hlook
  cases hlb : lookupShrincs (normalizeShrincs b) pk with
  | none =>
    rw [hlb] at hlook
    exact ⟨k', hlook, hfl1⟩
  | some kb =>
    rw [hlb] at hlook
    have hpk1 : k'.pubkey = pk := (lookupShrincs_mem hlk').2
    have hpk2 : kb.pubkey = pk := (lookupShrincs_mem hlb).2
    have hfl2 : FloorLe k' (ShrincsKeyState.merge k' kb) :=
      ShrincsKeyState.merge_floorLe_left (hpk1.trans hpk2.symm)
    exact ⟨ShrincsKeyState.merge k' kb, hlook, hfl1.trans hfl2⟩

theorem mergeShrincsList_ge_right {a b : List ShrincsKeyState} {pk : ByteArray} {k : ShrincsKeyState}
    (h : lookupShrincs b pk = some k) :
    ∃ m, lookupShrincs (mergeShrincsList a b) pk = some m ∧ FloorLe k m := by
  rw [mergeShrincsList_comm]
  exact mergeShrincsList_ge_left h

theorem markAllShrincsCompromised_lookup (xs : List ShrincsKeyState) (pk : ByteArray) :
    lookupShrincs (markAllShrincsCompromised xs) pk =
      (lookupShrincs xs pk).map ShrincsKeyState.markCompromised := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [markAllShrincsCompromised, List.map_cons]
    unfold lookupShrincs
    have hmkp : x.markCompromised.pubkey = x.pubkey := rfl
    rw [hmkp]
    by_cases hxp : x.pubkey = pk
    · simp [(ba_beq_iff _ _).mpr hxp]
    · simp only [ba_beq_false hxp, Bool.false_eq_true, ↓reduceIte]
      exact ih

theorem markAllShrincsCompromised_all_compromised {xs : List ShrincsKeyState} {pk : ByteArray}
    {m : ShrincsKeyState} (h : lookupShrincs (markAllShrincsCompromised xs) pk = some m) :
    m.compromised = true ∧ m.isForcedStateless = true := by
  rw [markAllShrincsCompromised_lookup] at h
  cases hlk : lookupShrincs xs pk with
  | none => rw [hlk] at h; cases h
  | some k =>
    rw [hlk] at h
    injection h with hm
    rw [← hm]
    exact ⟨rfl, by simp [ShrincsKeyState.markCompromised, ShrincsKeyState.isForcedStateless]⟩

/-! ## 5. `StateLogProjection`: merge safety, alert dominance, replay, and checkpoints -/

private theorem mergeAlerts_nonempty_left {a b : List IntegrityAlert} (h : a ≠ []) :
    StateLogProjection.mergeAlerts a b ≠ [] := by
  unfold StateLogProjection.mergeAlerts
  induction b generalizing a with
  | nil => exact h
  | cons x rest ih =>
    simp only [List.foldl_cons]
    apply ih
    split
    · exact h
    · intro hempty
      have hlen := congrArg List.length hempty
      simp at hlen

private theorem mergeAlerts_nonempty_right {a b : List IntegrityAlert} (h : b ≠ []) :
    StateLogProjection.mergeAlerts a b ≠ [] := by
  cases b with
  | nil => exact absurd rfl h
  | cons x rest =>
    unfold StateLogProjection.mergeAlerts
    simp only [List.foldl_cons]
    apply mergeAlerts_nonempty_left
    split
    · intro hempty; subst hempty; simp at ‹_›
    · intro hempty
      have hlen := congrArg List.length hempty
      simp at hlen

private theorem mergeAlerts_isEmpty_iff (a b : List IntegrityAlert) :
    (StateLogProjection.mergeAlerts a b).isEmpty = true ↔ a.isEmpty = true ∧ b.isEmpty = true := by
  constructor
  · intro h
    have heq : StateLogProjection.mergeAlerts a b = [] := List.isEmpty_iff.mp h
    cases a with
    | nil =>
      cases b with
      | nil => exact ⟨rfl, rfl⟩
      | cons x rest => exact absurd heq (mergeAlerts_nonempty_right (by simp))
    | cons x rest => exact absurd heq (mergeAlerts_nonempty_left (by simp))
  · rintro ⟨ha, hb⟩
    rw [List.isEmpty_iff.mp ha, List.isEmpty_iff.mp hb]
    rfl

/-- **Projection merge never lowers any SHRINCS counter from the left replica, and preserves
exhaustion and compromise flags.** -/
theorem StateLogProjection.merge_shrincs_ge_left (a b : StateLogProjection)
    {pk : ByteArray} {k : ShrincsKeyState} (h : a.shrincsKey? pk = some k) :
    ∃ m, (a.merge b).shrincsKey? pk = some m ∧
      k.nextCounter ≤ m.nextCounter ∧
      (k.exhausted = true → m.exhausted = true) ∧
      (k.compromised = true → m.compromised = true) ∧
      (k.isForcedStateless = true → m.isForcedStateless = true) := by
  obtain ⟨m0, hlk0, hfl0⟩ := mergeShrincsList_ge_left (b := b.shrincsKeys) h
  unfold StateLogProjection.merge StateLogProjection.shrincsKey?
  dsimp only
  split
  · exact ⟨m0, hlk0, hfl0.2.1, hfl0.2.2.1, hfl0.2.2.2, hfl0.forcedStateless⟩
  · rw [markAllShrincsCompromised_lookup, hlk0]
    refine ⟨m0.markCompromised, rfl, hfl0.2.1, hfl0.2.2.1, fun _ => rfl,
      fun _ => by simp [ShrincsKeyState.markCompromised, ShrincsKeyState.isForcedStateless]⟩

/-- **Projection merge never lowers any SHRINCS counter from the right replica, and preserves
exhaustion and compromise flags.** -/
theorem StateLogProjection.merge_shrincs_ge_right (a b : StateLogProjection)
    {pk : ByteArray} {k : ShrincsKeyState} (h : b.shrincsKey? pk = some k) :
    ∃ m, (a.merge b).shrincsKey? pk = some m ∧
      k.nextCounter ≤ m.nextCounter ∧
      (k.exhausted = true → m.exhausted = true) ∧
      (k.compromised = true → m.compromised = true) ∧
      (k.isForcedStateless = true → m.isForcedStateless = true) := by
  obtain ⟨m0, hlk0, hfl0⟩ := mergeShrincsList_ge_right (a := a.shrincsKeys) h
  unfold StateLogProjection.merge StateLogProjection.shrincsKey?
  dsimp only
  split
  · exact ⟨m0, hlk0, hfl0.2.1, hfl0.2.2.1, hfl0.2.2.2, hfl0.forcedStateless⟩
  · rw [markAllShrincsCompromised_lookup, hlk0]
    refine ⟨m0.markCompromised, rfl, hfl0.2.1, hfl0.2.2.1, fun _ => rfl,
      fun _ => by simp [ShrincsKeyState.markCompromised, ShrincsKeyState.isForcedStateless]⟩

/-- Recording any integrity alert marks every tracked SHRINCS key compromised and leaves `alerts` non-empty. -/
theorem StateLogProjection.applyIntegrityAlert_compromises_all (p : StateLogProjection)
    (alert : IntegrityAlert) :
    (p.applyIntegrityAlert alert).alerts ≠ [] ∧
    ∀ pk m, (p.applyIntegrityAlert alert).shrincsKey? pk = some m →
      m.compromised = true ∧ m.isForcedStateless = true := by
  unfold StateLogProjection.applyIntegrityAlert StateLogProjection.shrincsKey?
  refine ⟨?_, fun pk m h => markAllShrincsCompromised_all_compromised h⟩
  dsimp only
  split
  · rename_i hmem
    intro hempty
    rw [hempty] at hmem
    simp at hmem
  · intro hempty
    have hlen := congrArg List.length hempty
    simp at hlen

/-- **Integrity-alert dominance (`merge_alert_compromises_all_left` & `_right`).**
Once a projection carries an integrity alert (rollback, equivocation, truncation, or broken chain),
merging it with ANY stale projection `q` — in either order — keeps EVERY SHRINCS key permanently
compromised and forced to stateless signing. -/
theorem StateLogProjection.merge_alert_compromises_all_left {p : StateLogProjection}
    (halert : p.alerts ≠ []) (q : StateLogProjection) (pk : ByteArray) (m : ShrincsKeyState)
    (h : (p.merge q).shrincsKey? pk = some m) :
    m.compromised = true ∧ m.isForcedStateless = true := by
  unfold StateLogProjection.merge StateLogProjection.shrincsKey? at h
  dsimp only at h
  have hne : StateLogProjection.mergeAlerts (StateLogProjection.mergeAlerts p.alerts q.alerts)
      (StateLogProjection.mergeHeads p.knownHeads q.knownHeads).2 ≠ [] :=
    mergeAlerts_nonempty_left (mergeAlerts_nonempty_left halert)
  have hne_b : (StateLogProjection.mergeAlerts (StateLogProjection.mergeAlerts p.alerts q.alerts)
      (StateLogProjection.mergeHeads p.knownHeads q.knownHeads).2).isEmpty = false := by
    cases hb : (StateLogProjection.mergeAlerts (StateLogProjection.mergeAlerts p.alerts q.alerts)
        (StateLogProjection.mergeHeads p.knownHeads q.knownHeads).2).isEmpty
    · rfl
    · exact absurd (List.isEmpty_iff.mp hb) hne
  simp only [hne_b, Bool.false_eq_true, ↓reduceIte] at h
  exact markAllShrincsCompromised_all_compromised h

theorem StateLogProjection.merge_alert_compromises_all_right {p : StateLogProjection}
    (halert : p.alerts ≠ []) (q : StateLogProjection) (pk : ByteArray) (m : ShrincsKeyState)
    (h : (q.merge p).shrincsKey? pk = some m) :
    m.compromised = true ∧ m.isForcedStateless = true := by
  unfold StateLogProjection.merge StateLogProjection.shrincsKey? at h
  dsimp only at h
  have hne : StateLogProjection.mergeAlerts (StateLogProjection.mergeAlerts q.alerts p.alerts)
      (StateLogProjection.mergeHeads q.knownHeads p.knownHeads).2 ≠ [] :=
    mergeAlerts_nonempty_left (mergeAlerts_nonempty_right halert)
  have hne_b : (StateLogProjection.mergeAlerts (StateLogProjection.mergeAlerts q.alerts p.alerts)
      (StateLogProjection.mergeHeads q.knownHeads p.knownHeads).2).isEmpty = false := by
    cases hb : (StateLogProjection.mergeAlerts (StateLogProjection.mergeAlerts q.alerts p.alerts)
        (StateLogProjection.mergeHeads q.knownHeads p.knownHeads).2).isEmpty
    · rfl
    · exact absurd (List.isEmpty_iff.mp hb) hne
  simp only [hne_b, Bool.false_eq_true, ↓reduceIte] at h
  exact markAllShrincsCompromised_all_compromised h

/-- **Every `StateLogEvent` is monotone on all SHRINCS counters, exhaustion, and compromise flags.** -/
theorem StateLogProjection.applyEvent_shrincs_monotone (p : StateLogProjection) (ev : StateLogEvent)
    {pk : ByteArray} {k : ShrincsKeyState} (h : p.shrincsKey? pk = some k) :
    ∃ k', (p.applyEvent ev).shrincsKey? pk = some k' ∧ FloorLe k k' := by
  cases ev with
  | walletAddressAdvance _ _ | accountAdd _ _ _ _ | accountRemove _ _
  | accountRename _ _ _ | accountRegisterLedger _ _ _ | accountAdvanceIndex _ _ _
  | accountSetDraft _ _ _ | signerAdd _ _ _ | signerRemove _ _ | signerRename _ _ _ =>
    exact ⟨k, h, FloorLe.refl k⟩
  | profileRename _ _ =>
    unfold StateLogProjection.applyEvent StateLogProjection.shrincsKey?
    dsimp only
    split
    · exact ⟨k, h, FloorLe.refl k⟩
    · exact ⟨k, h, FloorLe.refl k⟩
  | shrincsKeyRegister regPk sf _ =>
    obtain ⟨k1, hlk1, hfl1⟩ := normalizeShrincs_floor_of_lookup h
    have hs := normalizeShrincs_sorted p.shrincsKeys
    unfold StateLogProjection.applyEvent StateLogProjection.shrincsKey?
    dsimp only
    rw [upsertSortedShrincs_lookup hs _ pk]
    by_cases hpk : pk = regPk
    · rw [ite_eq_left hpk, hlk1]
      have hfl2 : FloorLe k1 (ShrincsKeyState.merge k1
          { pubkey := regPk, sfStructure := sf, nextCounter := 0, exhausted := false, compromised := p.hasAlerts }) :=
        ShrincsKeyState.merge_floorLe_left ((lookupShrincs_mem hlk1).2.trans hpk)
      exact ⟨_, rfl, hfl1.trans hfl2⟩
    · rw [ite_eq_right hpk, hlk1]
      exact ⟨k1, rfl, hfl1⟩
  | shrincsReserveCounter rPk rCtr nextCtr exhAfter =>
    obtain ⟨k1, hlk1, hfl1⟩ := normalizeShrincs_floor_of_lookup h
    have hs := normalizeShrincs_sorted p.shrincsKeys
    unfold StateLogProjection.applyEvent StateLogProjection.shrincsKey?
    dsimp only
    rw [updateSortedShrincs_lookup hs rPk
        (ShrincsKeyState.applyReserve
          { pubkey := rPk, sfStructure := .empty, nextCounter := 0, exhausted := false, compromised := p.hasAlerts }
          rCtr nextCtr exhAfter)
        (fun cur => ShrincsKeyState.applyReserve cur rCtr nextCtr exhAfter)
        rfl (fun _ => rfl) pk]
    by_cases hpk : pk = rPk
    · rw [ite_eq_left hpk, ← hpk, hlk1]
      exact ⟨_, rfl, hfl1.trans (ShrincsKeyState.applyReserve_monotone k1 rCtr nextCtr exhAfter)⟩
    · rw [ite_eq_right hpk, hlk1]
      exact ⟨k1, rfl, hfl1⟩
  | shrincsMarkExhausted ePk _ =>
    obtain ⟨k1, hlk1, hfl1⟩ := normalizeShrincs_floor_of_lookup h
    have hs := normalizeShrincs_sorted p.shrincsKeys
    unfold StateLogProjection.applyEvent StateLogProjection.shrincsKey?
    dsimp only
    rw [updateSortedShrincs_lookup hs ePk
        { pubkey := ePk, sfStructure := .empty, nextCounter := 0, exhausted := true, compromised := p.hasAlerts }
        ShrincsKeyState.markExhausted rfl (fun _ => rfl) pk]
    by_cases hpk : pk = ePk
    · rw [ite_eq_left hpk, ← hpk, hlk1]
      have hfl2 : FloorLe k1 k1.markExhausted := ⟨rfl, UInt64.le_refl _, fun _ => rfl, id⟩
      exact ⟨_, rfl, hfl1.trans hfl2⟩
    · rw [ite_eq_right hpk, hlk1]
      exact ⟨k1, rfl, hfl1⟩
  | checkpoint cp =>
    obtain ⟨m0, hlk0, hfl0⟩ := mergeShrincsList_ge_left (b := cp.shrincsKeys) h
    unfold StateLogProjection.applyEvent StateLogProjection.shrincsKey?
    dsimp only
    split
    · exact ⟨m0, hlk0, hfl0⟩
    · rw [markAllShrincsCompromised_lookup, hlk0]
      exact ⟨m0.markCompromised, rfl, hfl0.trans ⟨rfl, UInt64.le_refl _, id, fun _ => rfl⟩⟩

/-- **Replaying any sequence of entries never lowers any SHRINCS counter or clears exhaustion/compromise.** -/
theorem StateLogProjection.replayEntries_shrincs_monotone (p : StateLogProjection)
    (entries : List StateLogEntry) {pk : ByteArray} {k : ShrincsKeyState}
    (h : p.shrincsKey? pk = some k) :
    ∃ k', (p.replayEntries entries).shrincsKey? pk = some k' ∧ FloorLe k k' := by
  unfold StateLogProjection.replayEntries
  induction entries generalizing p k with
  | nil => exact ⟨k, h, FloorLe.refl k⟩
  | cons e rest ih =>
    simp only [List.foldl_cons]
    obtain ⟨k1, h1, hfl1⟩ := StateLogProjection.applyEvent_shrincs_monotone p e.event h
    obtain ⟨k2, h2, hfl2⟩ := ih (p.applyEvent e.event) h1
    exact ⟨k2, h2, hfl1.trans hfl2⟩

/-- **Replay determinism & chunked replay composition (`replayEntries_append`).** -/
theorem StateLogProjection.replayEntries_append (p : StateLogProjection)
    (xs ys : List StateLogEntry) :
    p.replayEntries (xs ++ ys) = (p.replayEntries xs).replayEntries ys := by
  unfold StateLogProjection.replayEntries
  exact List.foldl_append

/-- **Checkpoint compaction preserves all SHRINCS counter floors, exhaustion/compromise flags,
and high-water mark `(seq, hash)`.** -/
theorem StateLogProjection.makeCheckpoint_preserves_shrincs (p : StateLogProjection)
    (seq : UInt64) (hash : ByteArray) :
    let cp := p.makeCheckpoint seq hash
    cp.compactedThroughSeq = seq ∧
    cp.compactedThroughHash = hash ∧
    cp.walletReceiveIndex = p.walletReceiveIndex ∧
    cp.walletChangeIndex = p.walletChangeIndex ∧
    ∀ pk k, p.shrincsKey? pk = some k →
      ∃ ck, lookupShrincs cp.shrincsKeys pk = some ck ∧
        k.nextCounter ≤ ck.nextCounter ∧
        (k.exhausted = true → ck.exhausted = true) ∧
        (k.compromised = true → ck.compromised = true) := by
  refine ⟨rfl, rfl, rfl, rfl, fun pk k h => ?_⟩
  obtain ⟨ck, hlk, hfl⟩ := normalizeShrincs_floor_of_lookup h
  exact ⟨ck, hlk, hfl.2.1, hfl.2.2.1, hfl.2.2.2⟩

/-- **Cold-start replay from a checkpoint preserves every SHRINCS counter floor, exhaustion/compromise
flag, and wallet address index floor.** -/
theorem StateLogProjection.makeCheckpoint_replay_preserves_floors (p : StateLogProjection)
    (seq : UInt64) (hash : ByteArray) :
    let p' := StateLogProjection.empty.applyEvent (.checkpoint (p.makeCheckpoint seq hash))
    p.walletReceiveIndex ≤ p'.walletReceiveIndex ∧
    p.walletChangeIndex ≤ p'.walletChangeIndex ∧
    ∀ pk k, p.shrincsKey? pk = some k →
      ∃ k', p'.shrincsKey? pk = some k' ∧
        k.nextCounter ≤ k'.nextCounter ∧
        (k.exhausted = true → k'.exhausted = true) ∧
        (k.compromised = true → k'.compromised = true) ∧
        (k.isForcedStateless = true → k'.isForcedStateless = true) := by
  have hmax0 : ∀ x : UInt32, x ≤ Max.max (0 : UInt32) x := fun x => by
    show x ≤ if (0 : UInt32) ≤ x then x else 0
    have h0 : (0 : UInt32) ≤ x := by rw [UInt32.le_iff_toNat_le]; exact Nat.zero_le _
    simp [h0]
  refine ⟨hmax0 p.walletReceiveIndex, hmax0 p.walletChangeIndex, fun pk k h => ?_⟩
  obtain ⟨ck, hlk, hfl⟩ := normalizeShrincs_floor_of_lookup h
  have hmerge : lookupShrincs (mergeShrincsList [] (normalizeShrincs p.shrincsKeys)) pk = some ck := by
    unfold mergeShrincsList
    have hnil : normalizeShrincs [] = [] := rfl
    rw [hnil, mergeSortedShrincs_nil_left, normalizeShrincs_idem]
    exact hlk
  unfold StateLogProjection.applyEvent StateLogProjection.shrincsKey? StateLogProjection.empty
    StateLogProjection.makeCheckpoint
  dsimp only
  split
  · exact ⟨ck, hmerge, hfl.2.1, hfl.2.2.1, hfl.2.2.2, hfl.forcedStateless⟩
  · rw [markAllShrincsCompromised_lookup, hmerge]
    refine ⟨ck.markCompromised, rfl, hfl.2.1, hfl.2.2.1, fun _ => rfl,
      fun _ => by simp [ShrincsKeyState.markCompromised, ShrincsKeyState.isForcedStateless]⟩

/-! ## 6. Commutativity & idempotence of `StateLogProjection.merge` on SHRINCS counter states -/

/-- Each device appears at most once in a `knownHeads` list. -/
def UniqueDeviceHeads (hs : List LogHead) : Prop :=
  hs.Pairwise (fun a b => a.deviceID ≠ b.deviceID)

/-- Two head lists equivocate iff they record different hashes for the same `(deviceID, seq)`. -/
def HeadsEquivocate (a b : List LogHead) : Prop :=
  ∃ x ∈ a, ∃ y ∈ b, x.deviceID = y.deviceID ∧ x.seq = y.seq ∧ x.entryHash ≠ y.entryHash

private theorem mergeOneHead_props : ∀ {acc : List LogHead} (h : LogHead),
    UniqueDeviceHeads acc →
    UniqueDeviceHeads (StateLogProjection.mergeOneHead acc h).1 ∧
    (∀ z, z.deviceID ≠ h.deviceID →
      (z ∈ (StateLogProjection.mergeOneHead acc h).1 ↔ z ∈ acc)) ∧
    ((StateLogProjection.mergeOneHead acc h).2.isSome = true ↔
      ∃ x ∈ acc, x.deviceID = h.deviceID ∧ x.seq = h.seq ∧ x.entryHash ≠ h.entryHash)
  | [], h, _ => by
    unfold StateLogProjection.mergeOneHead
    refine ⟨by simp [UniqueDeviceHeads], fun z hne => ?_, by simp⟩
    simp only [List.mem_singleton, List.not_mem_nil, iff_false]
    intro hz; subst hz; exact hne rfl
  | x :: rest, h, hu => by
    obtain ⟨hall, hrest⟩ := List.pairwise_cons.mp hu
    unfold StateLogProjection.mergeOneHead
    by_cases hdev : x.deviceID = h.deviceID
    · simp only [beq_iff_eq.mpr hdev, ↓reduceIte]
      have hno_rest : ∀ y ∈ rest, y.deviceID ≠ h.deviceID := fun y hy heq =>
        hall y hy (hdev.trans heq.symm)
      have huniq_replace : ∀ w : LogHead, w.deviceID = x.deviceID → UniqueDeviceHeads (w :: rest) :=
        fun w hw => List.pairwise_cons.mpr ⟨fun y hy => hw ▸ hall y hy, hrest⟩
      have hmem_replace : ∀ w : LogHead, w.deviceID = h.deviceID →
          ∀ z, z.deviceID ≠ h.deviceID → (z ∈ w :: rest ↔ z ∈ x :: rest) := by
        intro w hw z hz
        simp only [List.mem_cons]
        constructor
        · rintro (rfl | hzr)
          · exact absurd hw hz
          · exact Or.inr hzr
        · rintro (rfl | hzr)
          · exact absurd hdev hz
          · exact Or.inr hzr
      have hrhs : (∃ y ∈ x :: rest, y.deviceID = h.deviceID ∧ y.seq = h.seq ∧ y.entryHash ≠ h.entryHash) ↔
          (x.seq = h.seq ∧ x.entryHash ≠ h.entryHash) := by
        constructor
        · rintro ⟨y, hy, hd, hs, hh⟩
          rw [List.mem_cons] at hy
          rcases hy with rfl | hy
          · exact ⟨hs, hh⟩
          · exact absurd hd (hno_rest y hy)
        · rintro ⟨hs, hh⟩
          exact ⟨x, List.mem_cons_self, hdev, hs, hh⟩
      rw [hrhs]
      by_cases h1 : x.seq < h.seq
      · simp only [h1, ↓reduceIte]
        refine ⟨huniq_replace h hdev.symm, hmem_replace h rfl, ?_⟩
        simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
        rintro ⟨heq, _⟩; rw [heq] at h1; exact UInt64.lt_irrefl _ h1
      · by_cases h2 : h.seq < x.seq
        · simp only [h1, h2, ↓reduceIte]
          refine ⟨hu, fun _ _ => trivial, ?_⟩
          simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
          rintro ⟨heq, _⟩; rw [heq] at h2; exact UInt64.lt_irrefl _ h2
        · have hseq : x.seq = h.seq := by
            rw [UInt64.lt_iff_toNat_lt] at h1 h2
            exact UInt64.toNat_inj.mp (by omega)
          by_cases h3 : x.entryHash = h.entryHash
          · simp only [h1, h2, (ba_beq_iff _ _).mpr h3, ↓reduceIte]
            exact ⟨hu, fun _ _ => trivial, by simp [h3]⟩
          · simp only [h1, h2, ba_beq_false h3, Bool.false_eq_true, ↓reduceIte]
            exact ⟨huniq_replace _ rfl, hmem_replace _ hdev, by simp [hseq, h3]⟩
    · have hbf : (x.deviceID == h.deviceID) = false := beq_false_of_ne hdev
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hu', hmem', hal'⟩ := mergeOneHead_props h hrest
      refine ⟨?_, ?_, ?_⟩
      · apply List.pairwise_cons.mpr
        refine ⟨fun z hz => ?_, hu'⟩
        by_cases hzd : z.deviceID = h.deviceID
        · exact fun heq => hdev (heq.trans hzd)
        · exact hall z ((hmem' z hzd).mp hz)
      · intro z hzd
        simp only [List.mem_cons]
        rw [hmem' z hzd]
      · rw [hal']
        constructor
        · rintro ⟨y, hy, h1, h2, h3⟩
          exact ⟨y, List.mem_cons_of_mem _ hy, h1, h2, h3⟩
        · rintro ⟨y, hy, h1, h2, h3⟩
          rw [List.mem_cons] at hy
          rcases hy with rfl | hy
          · exact absurd h1 hdev
          · exact ⟨y, hy, h1, h2, h3⟩

private theorem mergeHeads_fold_isEmpty_iff (bs acc : List LogHead) (alerts : List IntegrityAlert)
    (hacc : UniqueDeviceHeads acc) (hbs : UniqueDeviceHeads bs) :
    (bs.foldl (fun (acc, alerts) h =>
      let (acc', alert?) := StateLogProjection.mergeOneHead acc h
      match alert? with
      | some al => (acc', if alerts.contains al then alerts else alerts ++ [al])
      | none => (acc', alerts)) (acc, alerts)).2.isEmpty = true ↔
    alerts.isEmpty = true ∧ ¬ HeadsEquivocate acc bs := by
  induction bs generalizing acc alerts with
  | nil => simp [HeadsEquivocate]
  | cons h rest ih =>
    obtain ⟨h_ne_rest, hrest⟩ := List.pairwise_cons.mp hbs
    obtain ⟨hacc', hmem', hal'⟩ := mergeOneHead_props h hacc
    simp only [List.foldl_cons]
    have heq_rest : HeadsEquivocate (StateLogProjection.mergeOneHead acc h).1 rest ↔
        HeadsEquivocate acc rest := by
      unfold HeadsEquivocate
      constructor
      · rintro ⟨x, hx, y, hy, hdev, hseq, hhash⟩
        have hxd : x.deviceID ≠ h.deviceID := fun heq => h_ne_rest y hy (heq.symm.trans hdev)
        exact ⟨x, (hmem' x hxd).mp hx, y, hy, hdev, hseq, hhash⟩
      · rintro ⟨x, hx, y, hy, hdev, hseq, hhash⟩
        have hxd : x.deviceID ≠ h.deviceID := fun heq => h_ne_rest y hy (heq.symm.trans hdev)
        exact ⟨x, (hmem' x hxd).mpr hx, y, hy, hdev, hseq, hhash⟩
    cases hm : (StateLogProjection.mergeOneHead acc h).2 with
    | none =>
      rw [ih _ alerts hacc' hrest, heq_rest]
      have hno_h : ¬ ∃ x ∈ acc, x.deviceID = h.deviceID ∧ x.seq = h.seq ∧ x.entryHash ≠ h.entryHash := by
        intro hex; have hs := hal'.mpr hex; rw [hm] at hs; cases hs
      constructor
      · rintro ⟨ha, hr⟩
        refine ⟨ha, ?_⟩
        rintro ⟨x, hx, y, hy, hd, hs, hh⟩
        rw [List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact hno_h ⟨x, hx, hd, hs, hh⟩
        · exact hr ⟨x, hx, y, hy, hd, hs, hh⟩
      · rintro ⟨ha, hall⟩
        exact ⟨ha, fun ⟨x, hx, y, hy, hd, hs, hh⟩ => hall ⟨x, hx, y, List.mem_cons_of_mem _ hy, hd, hs, hh⟩⟩
    | some al =>
      rw [ih _ _ hacc' hrest]
      have hhas_h : HeadsEquivocate acc (h :: rest) := by
        obtain ⟨x, hx, hd, hs, hh⟩ := hal'.mp (by rw [hm]; rfl)
        exact ⟨x, hx, h, List.mem_cons_self, hd, hs, hh⟩
      have hnonempty : (if alerts.contains al then alerts else alerts ++ [al]).isEmpty = false := by
        split
        · rename_i hmem
          cases hal_e : alerts.isEmpty
          · rfl
          · have h0 : alerts = [] := List.isEmpty_iff.mp hal_e
            rw [h0] at hmem; simp at hmem
        · cases hlen : (alerts ++ [al]).isEmpty
          · rfl
          · have h0 := List.isEmpty_iff.mp hlen
            have hl := congrArg List.length h0
            simp at hl
      rw [hnonempty]
      simp [hhas_h]

private theorem mergeHeads_isEmpty_iff {a b : List LogHead}
    (ha : UniqueDeviceHeads a) (hb : UniqueDeviceHeads b) :
    (StateLogProjection.mergeHeads a b).2.isEmpty = true ↔ ¬ HeadsEquivocate a b := by
  unfold StateLogProjection.mergeHeads
  have h := mergeHeads_fold_isEmpty_iff b a [] ha hb
  rw [show ([].isEmpty = true) ↔ True from by simp, true_and] at h
  exact h

private theorem headsEquivocate_comm (a b : List LogHead) :
    HeadsEquivocate a b ↔ HeadsEquivocate b a := by
  unfold HeadsEquivocate
  constructor
  · rintro ⟨x, hx, y, hy, hd, hs, hh⟩
    exact ⟨y, hy, x, hx, hd.symm, hs.symm, hh.symm⟩
  · rintro ⟨y, hy, x, hx, hd, hs, hh⟩
    exact ⟨x, hx, y, hy, hd.symm, hs.symm, hh.symm⟩

private theorem uniqueDeviceHeads_not_equivocate_self : ∀ {a : List LogHead},
    UniqueDeviceHeads a → ¬ HeadsEquivocate a a
  | [], _ => by simp [HeadsEquivocate]
  | x :: rest, hu => by
    obtain ⟨hall, hrest⟩ := List.pairwise_cons.mp hu
    rintro ⟨y, hy, z, hz, hd, _, hh⟩
    rw [List.mem_cons] at hy hz
    rcases hy with rfl | hy <;> rcases hz with rfl | hz
    · exact hh rfl
    · exact hall z hz hd
    · exact hall y hy hd.symm
    · exact uniqueDeviceHeads_not_equivocate_self hrest ⟨y, hy, z, hz, hd, ‹_›, hh⟩

/-- **Projection merge is commutative on SHRINCS counter states** (whenever each replica tracks at most
one head per device). -/
theorem StateLogProjection.merge_shrincs_comm {a b : StateLogProjection}
    (ha : UniqueDeviceHeads a.knownHeads) (hb : UniqueDeviceHeads b.knownHeads) :
    (a.merge b).shrincsKeys = (b.merge a).shrincsKeys := by
  unfold StateLogProjection.merge
  dsimp only
  have hsh : mergeShrincsList a.shrincsKeys b.shrincsKeys = mergeShrincsList b.shrincsKeys a.shrincsKeys :=
    mergeShrincsList_comm a.shrincsKeys b.shrincsKeys
  have hal :
      (StateLogProjection.mergeAlerts (StateLogProjection.mergeAlerts a.alerts b.alerts)
        (StateLogProjection.mergeHeads a.knownHeads b.knownHeads).2).isEmpty =
      (StateLogProjection.mergeAlerts (StateLogProjection.mergeAlerts b.alerts a.alerts)
        (StateLogProjection.mergeHeads b.knownHeads a.knownHeads).2).isEmpty := by
    apply Bool.eq_iff_iff.mpr
    rw [mergeAlerts_isEmpty_iff, mergeAlerts_isEmpty_iff, mergeAlerts_isEmpty_iff, mergeAlerts_isEmpty_iff,
        mergeHeads_isEmpty_iff ha hb, mergeHeads_isEmpty_iff hb ha, headsEquivocate_comm]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h2, h1⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h2, h1⟩, h3⟩⟩
  rw [hsh, hal]

private theorem markAllShrincsCompromised_eq_of_all {xs : List ShrincsKeyState}
    (h : ∀ k ∈ xs, k.compromised = true) :
    markAllShrincsCompromised xs = xs := by
  unfold markAllShrincsCompromised
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons]
    have hx : x.compromised = true := h x List.mem_cons_self
    have hmk : x.markCompromised = x := by
      cases x; simp only [ShrincsKeyState.markCompromised] at hx ⊢; rw [hx]
    rw [hmk, ih (fun k hk => h k (List.mem_cons_of_mem _ hk))]

/-- **Projection merge is idempotent on SHRINCS counter states** (for well-formed projections whose
heads are per-device unique and whose SHRINCS keys reflect any active alerts). -/
theorem StateLogProjection.merge_shrincs_idem {a : StateLogProjection}
    (ha : UniqueDeviceHeads a.knownHeads)
    (hcomp : a.alerts ≠ [] → ∀ k ∈ normalizeShrincs a.shrincsKeys, k.compromised = true) :
    (a.merge a).shrincsKeys = normalizeShrincs a.shrincsKeys := by
  unfold StateLogProjection.merge
  dsimp only
  rw [mergeShrincsList_idem]
  have hhead : (StateLogProjection.mergeHeads a.knownHeads a.knownHeads).2.isEmpty = true :=
    (mergeHeads_isEmpty_iff ha ha).mpr (uniqueDeviceHeads_not_equivocate_self ha)
  cases hEmpty : a.alerts.isEmpty
  · have hne : a.alerts ≠ [] := fun h0 => by rw [h0] at hEmpty; cases hEmpty
    have hal : (StateLogProjection.mergeAlerts (StateLogProjection.mergeAlerts a.alerts a.alerts)
        (StateLogProjection.mergeHeads a.knownHeads a.knownHeads).2).isEmpty = false := by
      cases hb : (StateLogProjection.mergeAlerts (StateLogProjection.mergeAlerts a.alerts a.alerts)
          (StateLogProjection.mergeHeads a.knownHeads a.knownHeads).2).isEmpty
      · rfl
      · have hiff := (mergeAlerts_isEmpty_iff _ _).mp hb
        have hiff2 := (mergeAlerts_isEmpty_iff _ _).mp hiff.1
        rw [hEmpty] at hiff2; cases hiff2.1
    simp only [hal, Bool.false_eq_true, ↓reduceIte]
    exact markAllShrincsCompromised_eq_of_all (hcomp hne)
  · have hal : (StateLogProjection.mergeAlerts (StateLogProjection.mergeAlerts a.alerts a.alerts)
        (StateLogProjection.mergeHeads a.knownHeads a.knownHeads).2).isEmpty = true := by
      rw [mergeAlerts_isEmpty_iff, mergeAlerts_isEmpty_iff]
      exact ⟨⟨hEmpty, hEmpty⟩, hhead⟩
    simp [hal]

end Winnow.Proofs.CloudStateLog
