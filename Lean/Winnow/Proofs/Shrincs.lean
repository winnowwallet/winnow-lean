import Winnow.Shrincs.Shrincs

/-! # Formal proofs for BIP SHRINCS (`Winnow.Shrincs`)

Machine-checked proofs of the core structural, cryptographic-bridge, and stateful-counter invariants
of Winnow's pure Lean 4 BIP SHRINCS implementation:

1. **Key derivation consistency** (`pubkeyFromSeckey_keygen`, `keygen_succeeds`):
   `pubkeyFromSeckey` recovers the exact 48-byte public key produced by `keygen` (with `seckey.size = 82`
   and `pubkey.size = 48`).
2. **Stateful leaf-selection injectivity & validity** (`sfLeafSelect_injective`, `sfLeafSelect_valid`):
   Distinct state counters never select the same WOTS+C leaf in any UXMSS or BXMSS tree, and every
   selected `(idx, height)` satisfies all BIP SHRINCS FXMSS invariants.
3. **Winternitz chain compositionality** (`chainIterLoop_comp`, `wotsTwChainIter_comp`,
   `wotsCChainIter_comp`):
   Iterating a WOTS-TW or WOTS+C hash chain from `a` to `b` and then `b` to `c` equals iterating
   directly from `a` to `c` whenever `a ≤ b ≤ c` — the soundness bridge between signing and verification.
4. **Stateful signer counter machine** (`Winnow.Shrincs.State`):
   `reserveNext` strictly advances the counter or transitions to `.exhausted` (never reusing a reserved
   counter); `markExhausted` is permanent; `CounterState.merge` and `KeyState.merge` form a monotonic
   join-semilattice where exhaustion absorbs all counters.
5. **Verifier boundary rejections** (`verify_rejects_bad_pubkey_len`, `verify_rejects_oversized_ctx`,
   `verify_rejects_empty_sig`):
   `verify` unconditionally rejects invalid public-key lengths (`≠ 48`), oversized contexts (`> 255`),
   and empty signatures. -/

namespace Winnow.Proofs.Shrincs

open Winnow Winnow.Shrincs Winnow.Shrincs.State

attribute [local irreducible] Secp.Sha256.compress Secp.Sha256.hash

private theorem pure_eq {ε α : Type} (a : α) : (pure a : Except ε α) = .ok a := rfl
private theorem ok_bind {ε α β : Type} (a : α) (f : α → Except ε β) : (Except.ok a >>= f) = f a := rfl
private theorem error_bind {ε α β : Type} (e : ε) (f : α → Except ε β) :
    ((Except.error e : Except ε α) >>= f) = .error e := rfl

/-! ## 1. ByteArray helpers -/

private theorem ba_ext {a b : ByteArray} (h : a.data.toList = b.data.toList) : a = b := by
  cases a; cases b; simp_all

private theorem ba_beq_iff (a b : ByteArray) : (a == b) = true ↔ a = b := by
  show (a.data == b.data) = true ↔ a = b
  rw [beq_iff_eq]
  constructor
  · intro h; cases a; cases b; simp_all
  · intro h; rw [h]

private theorem ba_beq_false {a b : ByteArray} (h : a ≠ b) : (a == b) = false := by
  cases hb : (a == b)
  · rfl
  · exact absurd ((ba_beq_iff a b).mp hb) h

private theorem data_toList_length (b : ByteArray) : b.data.toList.length = b.size :=
  Array.length_toList

private theorem append_toList (a b : ByteArray) :
    (a ++ b).data.toList = a.data.toList ++ b.data.toList := by
  apply List.ext_getElem
  · rw [data_toList_length, ByteArray.size_append, List.length_append,
        data_toList_length, data_toList_length]
  · intro i h1 h2
    rw [data_toList_length, ByteArray.size_append] at h1
    have hal : a.data.toList.length = a.size := data_toList_length a
    rw [Array.getElem_toList, ← ByteArray.getElem_eq_getElem_data]
    by_cases hi : i < a.size
    · rw [ByteArray.getElem_append_left hi, List.getElem_append_left (by omega),
          Array.getElem_toList, ByteArray.getElem_eq_getElem_data]
    · rw [ByteArray.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      simp only [hal, Array.getElem_toList, ByteArray.getElem_eq_getElem_data]

private theorem extract_toList (b : ByteArray) (s e : Nat) :
    (b.extract s e).data.toList = (b.data.toList.drop s).take (e - s) := by
  apply List.ext_getElem
  · rw [data_toList_length, ByteArray.size_extract, List.length_take, List.length_drop,
        data_toList_length]
    omega
  · intro i h1 h2
    rw [data_toList_length, ByteArray.size_extract] at h1
    rw [Array.getElem_toList, ← ByteArray.getElem_eq_getElem_data, ByteArray.getElem_extract,
        List.getElem_take, List.getElem_drop, Array.getElem_toList, ByteArray.getElem_eq_getElem_data]

private theorem lexLt_go_asymm (a b : ByteArray) :
    ∀ (fuel i : Nat), ByteArray.lexLt.go a b i fuel = true → ByteArray.lexLt.go b a i fuel = false
  | 0, _ => by
    simp only [ByteArray.lexLt.go, decide_eq_true_eq, decide_eq_false_iff_not]
    omega
  | fuel + 1, i => by
    simp only [ByteArray.lexLt.go]
    by_cases hab : i < a.size ∧ i < b.size
    · have hba : i < b.size ∧ i < a.size := ⟨hab.2, hab.1⟩
      rw [dite_eq_left hab, dite_eq_left hba]
      by_cases hlt : a[i]'hab.1 < b[i]'hab.2
      · have hgt : ¬ (b[i]'hab.2 < a[i]'hab.1) := by
          simp [UInt8.lt_iff_toNat_lt] at hlt ⊢; omega
        simp [hlt, hgt]
      · by_cases hgt : b[i]'hab.2 < a[i]'hab.1
        · simp [hlt, hgt]
        · simp only [hlt, hgt, ↓reduceIte]
          exact lexLt_go_asymm a b fuel (i + 1)
    · have hba : ¬ (i < b.size ∧ i < a.size) := fun h => hab ⟨h.2, h.1⟩
      rw [dite_eq_right hab, dite_eq_right hba]
      simp only [decide_eq_true_eq, decide_eq_false_iff_not]
      omega

private theorem lexLt_asymm {a b : ByteArray} (h : ByteArray.lexLt a b = true) :
    ByteArray.lexLt b a = false := by
  unfold ByteArray.lexLt at h ⊢
  rw [Nat.min_comm b.size a.size]
  exact lexLt_go_asymm a b (min a.size b.size) 0 h

private theorem lexLt_go_irrefl (a : ByteArray) :
    ∀ (fuel i : Nat), ByteArray.lexLt.go a a i fuel = false
  | 0, _ => by simp [ByteArray.lexLt.go]
  | fuel + 1, i => by
    unfold ByteArray.lexLt.go
    by_cases ha : i < a.size ∧ i < a.size
    · rw [dite_eq_left ha]
      simp only [UInt8.lt_irrefl, ↓reduceIte]
      exact lexLt_go_irrefl a fuel (i + 1)
    · rw [dite_eq_right ha]
      simp

private theorem lexLt_irrefl (a : ByteArray) : ByteArray.lexLt a a = false :=
  lexLt_go_irrefl a (min a.size a.size) 0

private theorem eq_of_lexLt_go_false (a b : ByteArray) :
    ∀ (fuel i : Nat),
      i + fuel = min a.size b.size →
      ByteArray.lexLt.go a b i fuel = false →
      ByteArray.lexLt.go b a i fuel = false →
      (∀ j, j < i → (hj1 : j < a.size) → (hj2 : j < b.size) → a[j]'hj1 = b[j]'hj2) →
      a = b
  | 0, i, hfuel, h1, h2, hpre => by
    simp only [ByteArray.lexLt.go, decide_eq_false_iff_not] at h1 h2
    have hsz : a.size = b.size := by omega
    apply ba_ext
    apply List.ext_getElem
    · rw [data_toList_length, data_toList_length]; exact hsz
    · intro j hj1 hj2
      have hja : j < a.size := (data_toList_length a) ▸ hj1
      have hjb : j < b.size := (data_toList_length b) ▸ hj2
      rw [Array.getElem_toList, Array.getElem_toList,
          ← ByteArray.getElem_eq_getElem_data, ← ByteArray.getElem_eq_getElem_data]
      exact hpre j (by omega) hja hjb
  | fuel + 1, i, hfuel, h1, h2, hpre => by
    have hab : i < a.size ∧ i < b.size := ⟨by omega, by omega⟩
    have hba : i < b.size ∧ i < a.size := ⟨hab.2, hab.1⟩
    unfold ByteArray.lexLt.go at h1 h2
    rw [dite_eq_left hab] at h1
    rw [dite_eq_left hba] at h2
    by_cases hlt : a[i]'hab.1 < b[i]'hab.2
    · simp [hlt] at h1
    · by_cases hgt : b[i]'hab.2 < a[i]'hab.1
      · simp [hgt] at h2
      · simp only [hlt, hgt, ↓reduceIte] at h1 h2
        have heq_i : a[i]'hab.1 = b[i]'hab.2 := by
          apply UInt8.toNat_inj.mp
          simp [UInt8.lt_iff_toNat_lt] at hlt hgt
          omega
        apply eq_of_lexLt_go_false a b fuel (i + 1) (by omega) h1 h2
        intro j hj hj1 hj2
        by_cases hji : j = i
        · subst hji; exact heq_i
        · exact hpre j (by omega) hj1 hj2

private theorem eq_of_not_lexLt {a b : ByteArray}
    (h1 : ByteArray.lexLt a b = false) (h2 : ByteArray.lexLt b a = false) : a = b := by
  unfold ByteArray.lexLt at h1 h2
  rw [Nat.min_comm b.size a.size] at h2
  exact eq_of_lexLt_go_false a b (min a.size b.size) 0 (by omega) h1 h2 (fun _ h => by omega)

private theorem lexLt_go_iff_exists (a b : ByteArray) :
    ∀ (fuel i : Nat), i + fuel = min a.size b.size →
      (ByteArray.lexLt.go a b i fuel = true ↔
        (∃ k, i ≤ k ∧ k < min a.size b.size ∧
          (∀ j, i ≤ j → j < k → (hj1 : j < a.size) → (hj2 : j < b.size) → a[j]'hj1 = b[j]'hj2) ∧
          ∃ (hk1 : k < a.size) (hk2 : k < b.size), a[k]'hk1 < b[k]'hk2) ∨
        ((∀ j, i ≤ j → j < min a.size b.size → (hj1 : j < a.size) → (hj2 : j < b.size) →
          a[j]'hj1 = b[j]'hj2) ∧ a.size < b.size))
  | 0, i, hfuel => by
    simp only [ByteArray.lexLt.go, decide_eq_true_eq]
    constructor
    · intro hlt
      exact Or.inr ⟨fun j h1 h2 _ _ => by omega, hlt⟩
    · rintro (⟨k, hk1, hk2, _⟩ | ⟨_, hlt⟩)
      · omega
      · exact hlt
  | fuel + 1, i, hfuel => by
    have hab : i < a.size ∧ i < b.size := ⟨by omega, by omega⟩
    unfold ByteArray.lexLt.go
    rw [dite_eq_left hab]
    by_cases hlt : a[i]'hab.1 < b[i]'hab.2
    · rw [ite_eq_left hlt]
      simp only [true_iff]
      left
      exact ⟨i, Nat.le_refl _, by omega, fun j h1 h2 => by omega, hab.1, hab.2, hlt⟩
    · by_cases hgt : b[i]'hab.2 < a[i]'hab.1
      · rw [ite_eq_right hlt, ite_eq_left hgt]
        simp only [Bool.false_eq_true, false_iff]
        rintro (⟨k, hk1, _, hpre, hk1', hk2', hkl⟩ | ⟨hall, _⟩)
        · by_cases hki : k = i
          · subst hki
            simp [UInt8.lt_iff_toNat_lt] at hgt hkl; omega
          · have heq := hpre i (Nat.le_refl _) (by omega) hab.1 hab.2
            rw [heq] at hgt; exact UInt8.lt_irrefl _ hgt
        · have heq := hall i (Nat.le_refl _) (by omega) hab.1 hab.2
          rw [heq] at hgt; exact UInt8.lt_irrefl _ hgt
      · rw [ite_eq_right hlt, ite_eq_right hgt]
        have heq_i : a[i]'hab.1 = b[i]'hab.2 := by
          apply UInt8.toNat_inj.mp
          simp [UInt8.lt_iff_toNat_lt] at hlt hgt; omega
        rw [lexLt_go_iff_exists a b fuel (i + 1) (by omega)]
        constructor
        · rintro (⟨k, hk1, hk2, hpre, hk1', hk2', hkl⟩ | ⟨hall, hsz⟩)
          · left
            refine ⟨k, by omega, hk2, fun j hj1 hj2 hj1' hj2' => ?_, hk1', hk2', hkl⟩
            by_cases hji : j = i
            · subst hji; exact heq_i
            · exact hpre j (by omega) hj2 hj1' hj2'
          · right
            refine ⟨fun j hj1 hj2 hj1' hj2' => ?_, hsz⟩
            by_cases hji : j = i
            · subst hji; exact heq_i
            · exact hall j (by omega) hj2 hj1' hj2'
        · rintro (⟨k, hk1, hk2, hpre, hk1', hk2', hkl⟩ | ⟨hall, hsz⟩)
          · left
            have hki : k ≠ i := by
              intro h; subst h; rw [heq_i] at hkl; exact UInt8.lt_irrefl _ hkl
            exact ⟨k, by omega, hk2, fun j hj1 hj2 hj1' hj2' => hpre j (by omega) hj2 hj1' hj2',
              hk1', hk2', hkl⟩
          · right
            exact ⟨fun j hj1 hj2 hj1' hj2' => hall j (by omega) hj2 hj1' hj2', hsz⟩

private theorem lexLt_trans {a b c : ByteArray}
    (hab : ByteArray.lexLt a b = true) (hbc : ByteArray.lexLt b c = true) :
    ByteArray.lexLt a c = true := by
  unfold ByteArray.lexLt at hab hbc ⊢
  rw [lexLt_go_iff_exists a b (min a.size b.size) 0 (by omega)] at hab
  rw [lexLt_go_iff_exists b c (min b.size c.size) 0 (by omega)] at hbc
  rw [lexLt_go_iff_exists a c (min a.size c.size) 0 (by omega)]
  rcases hab with ⟨k1, _, hk1m, hpre1, hk1a, hk1b, hlt1⟩ | ⟨hall1, hsz1⟩
  · rcases hbc with ⟨k2, _, hk2m, hpre2, hk2b, hk2c, hlt2⟩ | ⟨hall2, hsz2⟩
    · left
      by_cases h12 : k1 < k2
      · refine ⟨k1, Nat.zero_le _, by omega, fun j _ hjk hja hjc => ?_, hk1a, by omega, ?_⟩
        · have hjb : j < b.size := by omega
          rw [hpre1 j (Nat.zero_le _) hjk hja hjb, hpre2 j (Nat.zero_le _) (by omega) hjb hjc]
        · have hkc : k1 < c.size := by omega
          have heq := hpre2 k1 (Nat.zero_le _) h12 hk1b hkc
          rw [← heq]; exact hlt1
      · by_cases h21 : k2 < k1
        · refine ⟨k2, Nat.zero_le _, by omega, fun j _ hjk hja hjc => ?_, by omega, hk2c, ?_⟩
          · have hjb : j < b.size := by omega
            rw [hpre1 j (Nat.zero_le _) (by omega) hja hjb, hpre2 j (Nat.zero_le _) hjk hjb hjc]
          · have hka : k2 < a.size := by omega
            have heq := hpre1 k2 (Nat.zero_le _) h21 hka hk2b
            rw [heq]; exact hlt2
        · have hkeq : k1 = k2 := by omega
          subst hkeq
          refine ⟨k1, Nat.zero_le _, by omega, fun j _ hjk hja hjc => ?_, hk1a, hk2c, ?_⟩
          · have hjb : j < b.size := by omega
            rw [hpre1 j (Nat.zero_le _) hjk hja hjb, hpre2 j (Nat.zero_le _) hjk hjb hjc]
          · exact UInt8.lt_trans hlt1 hlt2
    · left
      have hk1c : k1 < c.size := by omega
      refine ⟨k1, Nat.zero_le _, by omega, fun j _ hjk hja hjc => ?_, hk1a, hk1c, ?_⟩
      · have hjb : j < b.size := by omega
        rw [hpre1 j (Nat.zero_le _) hjk hja hjb, hall2 j (Nat.zero_le _) (by omega) hjb hjc]
      · rw [← hall2 k1 (Nat.zero_le _) (by omega) hk1b hk1c]; exact hlt1
  · rcases hbc with ⟨k2, _, hk2m, hpre2, hk2b, hk2c, hlt2⟩ | ⟨hall2, hsz2⟩
    · by_cases hka : k2 < a.size
      · left
        refine ⟨k2, Nat.zero_le _, by omega, fun j _ hjk hja hjc => ?_, hka, hk2c, ?_⟩
        · have hjb : j < b.size := by omega
          rw [hall1 j (Nat.zero_le _) (by omega) hja hjb, hpre2 j (Nat.zero_le _) hjk hjb hjc]
        · rw [hall1 k2 (Nat.zero_le _) (by omega) hka hk2b]; exact hlt2
      · right
        refine ⟨fun j _ hjm hja hjc => ?_, by omega⟩
        have hjb : j < b.size := by omega
        rw [hall1 j (Nat.zero_le _) (by omega) hja hjb, hpre2 j (Nat.zero_le _) (by omega) hjb hjc]
    · right
      refine ⟨fun j _ hjm hja hjc => ?_, by omega⟩
      have hjb : j < b.size := by omega
      rw [hall1 j (Nat.zero_le _) (by omega) hja hjb, hall2 j (Nat.zero_le _) (by omega) hjb hjc]

/-! ## 2. Output sizes of SHA-256 midstate primitives and keygen/pubkeyFromSeckey -/

private theorem pushU32BE_size (out : ByteArray) (x : UInt32) :
    (pushU32BE out x).size = out.size + 4 := by
  unfold pushU32BE
  simp only [ByteArray.size_push]

private theorem stateToBytes16_size (s : Secp.Sha256.State) :
    (stateToBytes16 s).size = 16 := by
  unfold stateToBytes16
  simp only [pushU32BE_size]
  rfl

private theorem hashFromMidstate16_size (mid : Secp.Sha256.State) (prefixLen : Nat) (suffix : ByteArray) :
    (hashFromMidstate16 mid prefixLen suffix).size = 16 := by
  unfold hashFromMidstate16
  dsimp only [Id.run, Bind.bind, Pure.pure, bind, pure]
  exact stateToBytes16_size _

private theorem hashWithSeed16_size {seed : SeedMidstate} {mid : Secp.Sha256.State}
    (hmid : seed.mid = some mid) (suffix : ByteArray) :
    (hashWithSeed16 seed suffix).size = 16 := by
  unfold hashWithSeed16
  rw [hmid]
  exact hashFromMidstate16_size mid 64 suffix

private theorem T_slWith_size {seed : SeedMidstate} {mid : Secp.Sha256.State}
    (hmid : seed.mid = some mid) (adrs : WotsTwPk) (ml : ByteArray) :
    (T_slWith seed adrs ml).size = 16 :=
  hashWithSeed16_size hmid _

private theorem T_sfWith_size {seed : SeedMidstate} {mid : Secp.Sha256.State}
    (hmid : seed.mid = some mid) (adrs : WotsCPk) (ml : ByteArray) :
    (T_sfWith seed adrs ml).size = 16 :=
  hashWithSeed16_size hmid _

private theorem HWith_size {seed : SeedMidstate} {mid : Secp.Sha256.State}
    (hmid : seed.mid = some mid) (adrs : HAdrs) (m2 : ByteArray) :
    (HWith seed adrs m2).size = 16 := by
  unfold HWith
  rw [hmid]
  dsimp only
  by_cases hm : (m2.size == 32) = true
  · rw [ite_eq_left hm]; exact stateToBytes16_size _
  · rw [ite_eq_right hm]; exact hashFromMidstate16_size mid 64 _

private theorem wotsTwPubkeyGenWith_size {seed : SeedMidstate} {mid : Secp.Sha256.State}
    (hmid : seed.mid = some mid) (skSeed : ByteArray) (layer : UInt8) (treeAddress : UInt64)
    (keypairIndex : UInt32) :
    (wotsTwPubkeyGenWith seed skSeed layer treeAddress keypairIndex).size = 16 := by
  unfold wotsTwPubkeyGenWith
  dsimp only [Id.run, Bind.bind, Pure.pure, bind, pure]
  exact T_slWith_size hmid _ _

private theorem wotsCPubkeyGenWith_size {seed : SeedMidstate} {mid : Secp.Sha256.State}
    (hmid : seed.mid = some mid) (skSeed : ByteArray) (nodeHeight : UInt8) (nodeIndex : UInt64)
    (treeShape treeDepth : UInt8) :
    (wotsCPubkeyGenWith seed skSeed nodeHeight nodeIndex treeShape treeDepth).size = 16 := by
  unfold wotsCPubkeyGenWith
  dsimp only [Id.run, Bind.bind, Pure.pure, bind, pure]
  exact T_sfWith_size hmid _ _

private theorem xmssNodeWith_size {seed : SeedMidstate} {mid : Secp.Sha256.State}
    (hmid : seed.mid = some mid) (skSeed : ByteArray) (nodeIndex : UInt32) (nodeHeight : Nat)
    (layer : UInt8) (treeAddress : UInt64) :
    (xmssNodeWith seed skSeed nodeIndex nodeHeight layer treeAddress).size = 16 := by
  cases nodeHeight with
  | zero => exact wotsTwPubkeyGenWith_size hmid skSeed layer treeAddress nodeIndex
  | succ h => exact HWith_size hmid _ _

private theorem fxmssNodeGo_size {seed : SeedMidstate} {mid : Secp.Sha256.State}
    (hmid : seed.mid = some mid) (skSeed : ByteArray) (treeShape treeDepth : UInt8)
    (nodeIndex : UInt64) (nodeHeight : UInt8) (fuel : Nat) :
    (fxmssNodeGo seed skSeed treeShape treeDepth nodeIndex nodeHeight fuel).size = 16 := by
  cases fuel with
  | zero => exact wotsCPubkeyGenWith_size hmid skSeed nodeHeight nodeIndex treeShape treeDepth
  | succ f =>
    unfold fxmssNodeGo
    by_cases hu : (treeShape == FXMSS_SHAPE_UNBALANCED && nodeIndex == 1) = true
    · rw [ite_eq_left hu]; exact wotsCPubkeyGenWith_size hmid skSeed nodeHeight nodeIndex treeShape treeDepth
    · rw [ite_eq_right hu]; exact HWith_size hmid _ _

private theorem fxmssNodeWith_size {seed : SeedMidstate} {mid : Secp.Sha256.State}
    (hmid : seed.mid = some mid) (skSeed : ByteArray) (nodeIndex : UInt64) (nodeHeight : UInt8)
    (treeShape treeDepth : UInt8) :
    (fxmssNodeWith seed skSeed nodeIndex nodeHeight treeShape treeDepth).size = 16 :=
  fxmssNodeGo_size hmid skSeed treeShape treeDepth nodeIndex nodeHeight _

private theorem ofPkSeed_mid {pkSeed : ByteArray} (h : pkSeed.size = 16) :
    ∃ mid, (SeedMidstate.ofPkSeed pkSeed).mid = some mid := by
  unfold SeedMidstate.ofPkSeed
  simp [h]

private theorem parseFxmssStructure_size {sfStructure : ByteArray} {shape depth : UInt8}
    (h : parseFxmssStructure sfStructure = .ok (shape, depth)) :
    sfStructure.size = 2 := by
  unfold parseFxmssStructure at h
  split at h
  · assumption
  · cases h

private theorem list_drop_append_eq {α : Type} (l1 l2 : List α) (n : Nat) (h : l1.length = n) :
    (l1 ++ l2).drop n = l2 := by
  subst h
  simp

private theorem list_take_append_eq {α : Type} (l1 l2 : List α) (n : Nat) (h : l1.length = n) :
    (l1 ++ l2).take n = l1 := by
  subst h
  simp

private theorem pubkeyFromSeckey_parts {skSeed skPrf pkSeed slRoot sfStructure sfRoot : ByteArray}
    (h1 : skSeed.size = 16) (h2 : skPrf.size = 16) (h3 : pkSeed.size = 16)
    (h4 : slRoot.size = 16) (h5 : sfStructure.size = 2) (h6 : sfRoot.size = 16) :
    pubkeyFromSeckey (skSeed ++ skPrf ++ pkSeed ++ slRoot ++ sfStructure ++ sfRoot) =
      pkSeed ++ slRoot ++ sfRoot := by
  apply ba_ext
  unfold pubkeyFromSeckey
  simp only [append_toList, extract_toList]
  have hlen1 : (skSeed.data.toList ++ skPrf.data.toList).length = 32 := by
    simp [h1, h2]
  have hlen2 : (pkSeed.data.toList ++ slRoot.data.toList).length = 32 := by
    simp [h3, h4]
  have hlen3 : ((skSeed.data.toList ++ skPrf.data.toList) ++
      (pkSeed.data.toList ++ slRoot.data.toList) ++ sfStructure.data.toList).length = 66 := by
    simp [h1, h2, h3, h4, h5]
  have hlen4 : sfRoot.data.toList.length = 16 := by
    simp [h6]
  have hslice1 : (((skSeed.data.toList ++ skPrf.data.toList ++ pkSeed.data.toList ++
      slRoot.data.toList ++ sfStructure.data.toList ++ sfRoot.data.toList).drop 32).take (64 - 32)) =
      pkSeed.data.toList ++ slRoot.data.toList := by
    have hre : skSeed.data.toList ++ skPrf.data.toList ++ pkSeed.data.toList ++
        slRoot.data.toList ++ sfStructure.data.toList ++ sfRoot.data.toList =
        (skSeed.data.toList ++ skPrf.data.toList) ++
        ((pkSeed.data.toList ++ slRoot.data.toList) ++ (sfStructure.data.toList ++ sfRoot.data.toList)) := by
      simp only [List.append_assoc]
    rw [hre, list_drop_append_eq _ _ 32 hlen1, show 64 - 32 = 32 from rfl,
        list_take_append_eq _ _ 32 hlen2]
  have hslice2 : (((skSeed.data.toList ++ skPrf.data.toList ++ pkSeed.data.toList ++
      slRoot.data.toList ++ sfStructure.data.toList ++ sfRoot.data.toList).drop 66).take (82 - 66)) =
      sfRoot.data.toList := by
    have hre : skSeed.data.toList ++ skPrf.data.toList ++ pkSeed.data.toList ++
        slRoot.data.toList ++ sfStructure.data.toList ++ sfRoot.data.toList =
        ((skSeed.data.toList ++ skPrf.data.toList) ++
          (pkSeed.data.toList ++ slRoot.data.toList) ++ sfStructure.data.toList) ++
        sfRoot.data.toList := by
      simp only [List.append_assoc]
    rw [hre, list_drop_append_eq _ _ 66 hlen3, show 82 - 66 = 16 from rfl,
        List.take_of_length_le (by omega)]
  rw [hslice1, hslice2]

/-- **Key derivation consistency (`pubkeyFromSeckey` recovers `keygen`'s public key).**
Whenever `keygen seed sfStructure` succeeds with `(seckey, pubkey)`, `pubkeyFromSeckey seckey` equals
`pubkey` byte-for-byte, `seckey.size = 82`, and `pubkey.size = 48`. -/
theorem pubkeyFromSeckey_keygen {seed sfStructure seckey pubkey : ByteArray}
    (h : keygen seed sfStructure = .ok (seckey, pubkey)) :
    pubkeyFromSeckey seckey = pubkey ∧
    seckey.size = SHRINCS_SECKEY_SIZE ∧
    pubkey.size = SHRINCS_PUBKEY_SIZE := by
  unfold keygen at h
  by_cases hsz : seed.size = SHRINCS_SEED_SIZE
  · have hne : (seed.size != SHRINCS_SEED_SIZE) = false := by simp [hsz]
    simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
    cases hp : parseFxmssStructure sfStructure with
    | error e => rw [hp, error_bind] at h; cases h
    | ok sd =>
      rcases sd with ⟨treeShape, treeDepth⟩
      rw [hp, ok_bind] at h
      dsimp only at h
      rw [pure_eq] at h
      injection h with hpair
      injection hpair with hsk hpk
      have hsf_sz : sfStructure.size = 2 := parseFxmssStructure_size hp
      have hskSeed_sz : (seed.extract 0 16).size = 16 := by
        rw [ByteArray.size_extract]; simp only [SHRINCS_SEED_SIZE] at hsz; omega
      have hskPrf_sz : (seed.extract 16 32).size = 16 := by
        rw [ByteArray.size_extract]; simp only [SHRINCS_SEED_SIZE] at hsz; omega
      have hpkSeed_sz : (seed.extract 32 48).size = 16 := by
        rw [ByteArray.size_extract]; simp only [SHRINCS_SEED_SIZE] at hsz; omega
      obtain ⟨mid, hmid⟩ := ofPkSeed_mid hpkSeed_sz
      have hsl_sz : (xmssNodeWith (SeedMidstate.ofPkSeed (seed.extract 32 48)) (seed.extract 0 16)
          0 SPHX_XMSS_HEIGHT (SPHX_LAYER_COUNT - 1).toUInt8 0).size = 16 :=
        xmssNodeWith_size hmid _ _ _ _ _
      have hsfRoot_sz : (fxmssNodeWith (SeedMidstate.ofPkSeed (seed.extract 32 48)) (seed.extract 0 16)
          0 FXMSS_HEIGHT_U8 treeShape treeDepth).size = 16 :=
        fxmssNodeWith_size hmid _ _ _ _ _
      rw [← hsk, ← hpk]
      refine ⟨pubkeyFromSeckey_parts hskSeed_sz hskPrf_sz hpkSeed_sz hsl_sz hsf_sz hsfRoot_sz, ?_, ?_⟩
      · simp only [ByteArray.size_append, hskSeed_sz, hskPrf_sz, hpkSeed_sz, hsl_sz, hsf_sz,
          hsfRoot_sz, SHRINCS_SECKEY_SIZE]
      · simp only [ByteArray.size_append, hpkSeed_sz, hsl_sz, hsfRoot_sz, SHRINCS_PUBKEY_SIZE]
  · have hne : (seed.size != SHRINCS_SEED_SIZE) = true := by simp [hsz]
    rw [ite_eq_left hne] at h
    cases h

/-- Non-vacuity witness for `keygen`: every 48-byte seed and valid FXMSS structure succeeds. -/
theorem keygen_succeeds {seed sfStructure : ByteArray}
    (hseed : seed.size = SHRINCS_SEED_SIZE)
    (hsf : (parseFxmssStructure sfStructure).isOk = true) :
    ∃ seckey pubkey, keygen seed sfStructure = .ok (seckey, pubkey) := by
  unfold keygen
  have hne : (seed.size != SHRINCS_SEED_SIZE) = false := by simp [hseed]
  rw [ite_eq_right (by simp [hne])]
  cases hp : parseFxmssStructure sfStructure with
  | error e => rw [hp] at hsf; cases hsf
  | ok sd =>
    rcases sd with ⟨treeShape, treeDepth⟩
    rw [ok_bind]
    dsimp only
    rw [pure_eq]
    exact ⟨_, _, rfl⟩

/-! ## 3. `sfLeafSelect`: injectivity (no leaf reuse) and BIP validity invariants -/

/-- **No stateful WOTS+C leaf reuse (`sfLeafSelect_injective`).**
For any FXMSS structure (UXMSS or BXMSS) and any two distinct counters `c1 ≠ c2`, if both counters
select stateful leaves `pos1` and `pos2`, then `pos1 ≠ pos2`. -/
theorem sfLeafSelect_injective {sfStructure : ByteArray} {c1 c2 : UInt64} {pos1 pos2 : UInt64 × UInt8}
    (h1 : sfLeafSelect sfStructure (some c1) = some pos1)
    (h2 : sfLeafSelect sfStructure (some c2) = some pos2)
    (hne : c1 ≠ c2) :
    pos1 ≠ pos2 := by
  unfold sfLeafSelect at h1 h2
  by_cases hsz : sfStructure.size = 2
  · rw [dite_eq_left hsz] at h1 h2
    dsimp only at h1 h2
    have hdepth_lt : (sfStructure[1]'(by omega)).toNat < 256 := (sfStructure[1]'(by omega)).toNat_lt
    by_cases hv : validFxmssStructure (sfStructure[0]'(by omega)) (sfStructure[1]'(by omega)) = true
    · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1 h2
      by_cases hu : ((sfStructure[0]'(by omega)) == FXMSS_SHAPE_UNBALANCED) = true
      · simp only [hu, ↓reduceIte] at h1 h2
        by_cases hc1_eq : c1.toNat = (sfStructure[1]'(by omega)).toNat
        · have hc1b : (c1.toNat == (sfStructure[1]'(by omega)).toNat) = true := by simp [hc1_eq]
          simp only [hc1b, ↓reduceIte] at h1
          injection h1 with hp1
          by_cases hc2_eq : c2.toNat = (sfStructure[1]'(by omega)).toNat
          · exact absurd (UInt64.toNat_inj.mp (by omega)) hne
          · have hc2b : (c2.toNat == (sfStructure[1]'(by omega)).toNat) = false := by simp [hc2_eq]
            simp only [hc2b, Bool.false_eq_true, ↓reduceIte] at h2
            split at h2
            · injection h2 with hp2
              intro heq
              rw [← hp1, ← hp2] at heq
              injection heq with hidx _
              cases hidx
            · cases h2
        · have hc1b : (c1.toNat == (sfStructure[1]'(by omega)).toNat) = false := by simp [hc1_eq]
          simp only [hc1b, Bool.false_eq_true, ↓reduceIte] at h1
          split at h1
          · rename_i hc1_lt
            injection h1 with hp1
            by_cases hc2_eq : c2.toNat = (sfStructure[1]'(by omega)).toNat
            · have hc2b : (c2.toNat == (sfStructure[1]'(by omega)).toNat) = true := by simp [hc2_eq]
              simp only [hc2b, ↓reduceIte] at h2
              injection h2 with hp2
              intro heq
              rw [← hp1, ← hp2] at heq
              injection heq with hidx _
              cases hidx
            · have hc2b : (c2.toNat == (sfStructure[1]'(by omega)).toNat) = false := by simp [hc2_eq]
              simp only [hc2b, Bool.false_eq_true, ↓reduceIte] at h2
              split at h2
              · rename_i hc2_lt
                injection h2 with hp2
                intro heq
                rw [← hp1, ← hp2] at heq
                injection heq with _ hh
                have hnat := congrArg UInt8.toNat hh
                simp only [UInt8.toNat_ofNat', FXMSS_HEIGHT] at hnat
                rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
                exact hne (UInt64.toNat_inj.mp (by omega))
              · cases h2
          · cases h1
      · simp only [hu, Bool.false_eq_true, ↓reduceIte] at h1 h2
        by_cases hb : ((sfStructure[0]'(by omega)) == FXMSS_SHAPE_BALANCED) = true
        · simp only [hb, ↓reduceIte] at h1 h2
          split at h1
          · injection h1 with hp1
            split at h2
            · injection h2 with hp2
              intro heq
              rw [← hp1, ← hp2] at heq
              injection heq with hidx _
              exact hne hidx
            · cases h2
          · cases h1
        · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h1
          cases h1
    · have hnv : (!validFxmssStructure (sfStructure[0]'(by omega)) (sfStructure[1]'(by omega))) = true := by
        cases h : validFxmssStructure (sfStructure[0]'(by omega)) (sfStructure[1]'(by omega)) <;> simp_all
      simp only [hnv, ↓reduceIte] at h1
      cases h1
  · rw [dite_eq_right hsz] at h1
    cases h1

/-- **BIP SHRINCS leaf-selection validity (`sfLeafSelect_valid`).**
Every leaf `(idx, height)` returned by `sfLeafSelect` comes from a valid FXMSS structure `(shape, depth)`
and satisfies `height < FXMSS_HEIGHT`, `FXMSS_HEIGHT - height ≤ depth`,
`idx < 2 ^ (FXMSS_HEIGHT - height)`, UXMSS spine constraint `idx = 0 ∨ idx = 1`, and the leaf
placement invariant (`FXMSS_HEIGHT - height = depth ∨ (shape = UXMSS ∧ idx = 1)`). -/
theorem sfLeafSelect_valid {sfStructure : ByteArray} {ctr : UInt64} {idx : UInt64} {height : UInt8}
    (h : sfLeafSelect sfStructure (some ctr) = some (idx, height)) :
    ∃ shape depth,
      parseFxmssStructure sfStructure = .ok (shape, depth) ∧
      height.toNat < FXMSS_HEIGHT ∧
      FXMSS_HEIGHT - height.toNat ≤ depth.toNat ∧
      idx.toNat < 2 ^ (FXMSS_HEIGHT - height.toNat) ∧
      (shape = FXMSS_SHAPE_UNBALANCED → idx = 0 ∨ idx = 1) ∧
      (FXMSS_HEIGHT - height.toNat = depth.toNat ∨ (shape = FXMSS_SHAPE_UNBALANCED ∧ idx = 1)) := by
  unfold sfLeafSelect at h
  by_cases hsz : sfStructure.size = 2
  · rw [dite_eq_left hsz] at h
    dsimp only at h
    generalize hsh : sfStructure[0]'(by omega) = shape at h
    generalize hdp : sfStructure[1]'(by omega) = depth at h
    by_cases hv : validFxmssStructure shape depth = true
    · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      have hparse : parseFxmssStructure sfStructure = .ok (shape, depth) := by
        unfold parseFxmssStructure
        rw [dite_eq_left hsz]
        dsimp only
        rw [hsh, hdp, ite_eq_left hv]
      have hv' := hv
      unfold validFxmssStructure at hv'
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hv'
      rcases hv' with ⟨⟨_, hdepth_ne0⟩, hbal_depth⟩
      have hdepth_pos : 0 < depth.toNat := by
        have : depth.toNat ≠ 0 := fun h0 => hdepth_ne0 (UInt8.toNat_inj.mp h0)
        omega
      have hdepth_lt : depth.toNat < 256 := depth.toNat_lt
      refine ⟨shape, depth, hparse, ?_⟩
      by_cases hu : (shape == FXMSS_SHAPE_UNBALANCED) = true
      · have hshape_u : shape = FXMSS_SHAPE_UNBALANCED := beq_iff_eq.mp hu
        simp only [hu, ↓reduceIte] at h
        by_cases hceq : ctr.toNat = depth.toNat
        · have hcb : (ctr.toNat == depth.toNat) = true := by simp [hceq]
          simp only [hcb, ↓reduceIte] at h
          injection h with hp
          injection hp with hidx hh
          rw [← hidx, ← hh]
          have hht : (UInt8.ofNat (FXMSS_HEIGHT - depth.toNat)).toNat = FXMSS_HEIGHT - depth.toNat := by
            rw [UInt8.toNat_ofNat']
            exact Nat.mod_eq_of_lt (by simp only [FXMSS_HEIGHT]; omega)
          rw [hht]
          have hpow_pos : 0 < 2 ^ (FXMSS_HEIGHT - (FXMSS_HEIGHT - depth.toNat)) := Nat.two_pow_pos _
          refine ⟨by simp only [FXMSS_HEIGHT]; omega, by simp only [FXMSS_HEIGHT]; omega,
            by simpa using hpow_pos, fun _ => Or.inl rfl, Or.inl (by simp only [FXMSS_HEIGHT]; omega)⟩
        · have hcb : (ctr.toNat == depth.toNat) = false := by simp [hceq]
          simp only [hcb, Bool.false_eq_true, ↓reduceIte] at h
          split at h
          · rename_i hclt
            injection h with hp
            injection hp with hidx hh
            rw [← hidx, ← hh]
            have hht : (UInt8.ofNat (FXMSS_HEIGHT - 1 - ctr.toNat)).toNat = FXMSS_HEIGHT - 1 - ctr.toNat := by
              rw [UInt8.toNat_ofNat']
              exact Nat.mod_eq_of_lt (by simp only [FXMSS_HEIGHT]; omega)
            rw [hht]
            have hdepth_node : FXMSS_HEIGHT - (FXMSS_HEIGHT - 1 - ctr.toNat) = ctr.toNat + 1 := by
              simp only [FXMSS_HEIGHT]; omega
            have hpow_gt1 : 1 < 2 ^ (ctr.toNat + 1) := by
              rw [Nat.pow_succ]
              have := Nat.two_pow_pos ctr.toNat
              omega
            refine ⟨by simp only [FXMSS_HEIGHT]; omega, by omega, by rw [hdepth_node]; simp,
              fun _ => Or.inr rfl, Or.inr ⟨hshape_u, rfl⟩⟩
          · cases h
      · simp only [hu, Bool.false_eq_true, ↓reduceIte] at h
        have hshape_ne_u : shape ≠ FXMSS_SHAPE_UNBALANCED := fun heq => hu (beq_iff_eq.mpr heq)
        by_cases hb : (shape == FXMSS_SHAPE_BALANCED) = true
        · have hshape_b : shape = FXMSS_SHAPE_BALANCED := beq_iff_eq.mp hb
          have hdepth_le64 : depth.toNat ≤ BXMSS_MAX_DEPTH := by
            rcases hbal_depth with hne | hle
            · exact absurd hshape_b hne
            · exact hle
          simp only [hb, ↓reduceIte] at h
          split at h
          · rename_i hguard
            injection h with hp
            injection hp with hidx hh
            rw [← hidx, ← hh]
            have hht : (UInt8.ofNat (FXMSS_HEIGHT - depth.toNat)).toNat = FXMSS_HEIGHT - depth.toNat := by
              rw [UInt8.toNat_ofNat']
              exact Nat.mod_eq_of_lt (by simp only [FXMSS_HEIGHT]; omega)
            rw [hht]
            have hnode_depth : FXMSS_HEIGHT - (FXMSS_HEIGHT - depth.toNat) = depth.toNat := by
              simp only [FXMSS_HEIGHT]; omega
            have hidx_lt : ctr.toNat < 2 ^ depth.toNat := by
              simp only [Bool.or_eq_true, decide_eq_true_eq] at hguard
              rcases hguard with hge | hlt
              · have hd64 : depth.toNat = 64 := by
                  simp only [FXMSS_INDEX_BITS, BXMSS_MAX_DEPTH] at hge hdepth_le64; omega
                rw [hd64]
                exact ctr.toNat_lt
              · rw [Nat.shiftLeft_eq, Nat.one_mul] at hlt
                exact hlt
            refine ⟨by simp only [FXMSS_HEIGHT]; omega, by omega, by rw [hnode_depth]; exact hidx_lt,
              fun heq => absurd heq hshape_ne_u, Or.inl hnode_depth⟩
          · cases h
        · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
          cases h
    · have hnv : (!validFxmssStructure shape depth) = true := by
        cases hv0 : validFxmssStructure shape depth <;> simp_all
      simp only [hnv, ↓reduceIte] at h
      cases h
  · rw [dite_eq_right hsz] at h
    cases h

/-! ## 4. WOTS-TW and WOTS+C chain iteration compositionality -/

/-- Additive composition of `chainIterSteps`: running `k1` steps from `start` then `k2` steps from
`start + k1` equals running `k1 + k2` steps from `start`. -/
theorem chainIterSteps_add (step : UInt32 → ByteArray → ByteArray) (node : ByteArray)
    (start : UInt32) (k1 k2 : Nat) :
    chainIterSteps step (chainIterSteps step node start k1) (start + k1.toUInt32) k2 =
      chainIterSteps step node start (k1 + k2) := by
  induction k1 generalizing node start with
  | zero =>
    simp only [chainIterSteps, Nat.zero_add]
    have h0 : start + (0 : Nat).toUInt32 = start := by
      apply UInt32.toNat_inj.mp
      simp
    rw [h0]
  | succ k1 ih =>
    rw [show k1 + 1 + k2 = (k1 + k2) + 1 by omega]
    simp only [chainIterSteps]
    have hshift : start + (k1 + 1).toUInt32 = (start + 1) + k1.toUInt32 := by
      apply UInt32.toNat_inj.mp
      simp only [UInt32.toNat_add, Nat.toUInt32, UInt32.toNat_ofNat',
        show (1 : UInt32).toNat = 1 from rfl]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [← Nat.add_mod (start.toNat + 1) k1]
      congr 1; omega
    rw [hshift]
    exact ih (step start node) (start + 1)

/-- **Generic Winternitz chain iteration compositionality (`chainIterLoop_comp`).**
For any step function and `a ≤ b ≤ c`, iterating from `a` to `b` and then `b` to `c` yields the
exact same hash as iterating directly from `a` to `c`. -/
theorem chainIterLoop_comp (step : UInt32 → ByteArray → ByteArray) (node : ByteArray)
    {a b c : UInt32} (hab : a ≤ b) (hbc : b ≤ c) :
    chainIterLoop step (chainIterLoop step node a b) b c = chainIterLoop step node a c := by
  have hab_n : a.toNat ≤ b.toNat := UInt32.le_iff_toNat_le.mp hab
  have hbc_n : b.toNat ≤ c.toNat := UInt32.le_iff_toNat_le.mp hbc
  unfold chainIterLoop
  by_cases h1 : a < b
  · by_cases h2 : b < c
    · have h3 : a < c := UInt32.lt_trans h1 h2
      rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h3]
      have hb_eq : b = a + (b.toNat - a.toNat).toUInt32 := by
        apply UInt32.toNat_inj.mp
        have hblt := b.toNat_lt
        simp only [UInt32.toNat_add, Nat.toUInt32, UInt32.toNat_ofNat']
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      have hres := chainIterSteps_add step node a (b.toNat - a.toNat) (c.toNat - b.toNat)
      rw [← hb_eq] at hres
      rw [hres]
      congr 1
      omega
    · have hbe : b = c := UInt32.le_antisymm hbc (UInt32.not_lt.mp h2)
      subst hbe
      rw [ite_eq_right h2]
  · have hae : a = b := UInt32.le_antisymm hab (UInt32.not_lt.mp h1)
    subst hae
    rw [ite_eq_right h1]

/-- **WOTS-TW chain compositionality (`wotsTwChainIterWith`).** -/
theorem wotsTwChainIterWith_comp (seed : SeedMidstate) (node : ByteArray)
    {a b c : UInt32} (hab : a ≤ b) (hbc : b ≤ c)
    (layer : UInt8) (treeAddress : UInt64) (keypairIndex chainIndex : UInt32) :
    wotsTwChainIterWith seed
        (wotsTwChainIterWith seed node a b layer treeAddress keypairIndex chainIndex)
        b c layer treeAddress keypairIndex chainIndex =
      wotsTwChainIterWith seed node a c layer treeAddress keypairIndex chainIndex :=
  chainIterLoop_comp _ node hab hbc

/-- **WOTS-TW chain compositionality (`wotsTwChainIter`).** -/
theorem wotsTwChainIter_comp (node : ByteArray) {a b c : UInt32} (hab : a ≤ b) (hbc : b ≤ c)
    (pkSeed : ByteArray) (layer : UInt8) (treeAddress : UInt64) (keypairIndex chainIndex : UInt32) :
    wotsTwChainIter
        (wotsTwChainIter node a b pkSeed layer treeAddress keypairIndex chainIndex)
        b c pkSeed layer treeAddress keypairIndex chainIndex =
      wotsTwChainIter node a c pkSeed layer treeAddress keypairIndex chainIndex :=
  wotsTwChainIterWith_comp (SeedMidstate.ofPkSeed pkSeed) node hab hbc layer treeAddress keypairIndex chainIndex

/-- **WOTS+C chain compositionality (`wotsCChainIterWith`).** -/
theorem wotsCChainIterWith_comp (seed : SeedMidstate) (node : ByteArray)
    {a b c : UInt32} (hab : a ≤ b) (hbc : b ≤ c)
    (nodeHeight : UInt8) (nodeIndex : UInt64) (chainIndex : UInt32) :
    wotsCChainIterWith seed
        (wotsCChainIterWith seed node a b nodeHeight nodeIndex chainIndex)
        b c nodeHeight nodeIndex chainIndex =
      wotsCChainIterWith seed node a c nodeHeight nodeIndex chainIndex :=
  chainIterLoop_comp _ node hab hbc

/-- **WOTS+C chain compositionality (`wotsCChainIter`).** -/
theorem wotsCChainIter_comp (node : ByteArray) {a b c : UInt32} (hab : a ≤ b) (hbc : b ≤ c)
    (pkSeed : ByteArray) (nodeHeight : UInt8) (nodeIndex : UInt64) (chainIndex : UInt32) :
    wotsCChainIter
        (wotsCChainIter node a b pkSeed nodeHeight nodeIndex chainIndex)
        b c pkSeed nodeHeight nodeIndex chainIndex =
      wotsCChainIter node a c pkSeed nodeHeight nodeIndex chainIndex :=
  wotsCChainIterWith_comp (SeedMidstate.ofPkSeed pkSeed) node hab hbc nodeHeight nodeIndex chainIndex

/-! ## 5. Stateful signer counter invariants (`Winnow.Shrincs.State`) -/

private theorem u64_max_comm (a b : UInt64) : max a b = max b a := by
  show (if a ≤ b then b else a) = (if b ≤ a then a else b)
  split <;> split
  · exact UInt64.le_antisymm ‹_› ‹_›
  · rfl
  · rfl
  · rename_i h1 h2
    rw [UInt64.le_iff_toNat_le] at h1 h2
    omega

private theorem u64_max_idem (a : UInt64) : max a a = a := by
  show (if a ≤ a then a else a) = a
  simp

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

theorem CounterState.le_refl (a : CounterState) : a ≤ a := by
  cases a with
  | active x => exact UInt64.le_refl x
  | exhausted => trivial

theorem CounterState.le_trans {a b c : CounterState} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  cases a <;> cases b <;> cases c
  · exact UInt64.le_trans h1 h2
  · trivial
  · exact False.elim h2
  · trivial
  · exact False.elim h1
  · trivial
  · exact False.elim h2
  · trivial

theorem CounterState.lt_of_lt_of_le {a b c : CounterState} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  cases a <;> cases b <;> cases c
  · exact UInt64.lt_of_lt_of_le h1 h2
  · trivial
  · exact False.elim h2
  · trivial
  · exact False.elim h1
  · exact False.elim h1
  · exact False.elim h1
  · exact False.elim h1

theorem CounterState.merge_comm (a b : CounterState) :
    CounterState.merge a b = CounterState.merge b a := by
  cases a <;> cases b <;> simp [CounterState.merge, u64_max_comm]

theorem CounterState.merge_idem (a : CounterState) :
    CounterState.merge a a = a := by
  cases a <;> simp [CounterState.merge, u64_max_idem]

theorem CounterState.merge_assoc (a b c : CounterState) :
    CounterState.merge (CounterState.merge a b) c = CounterState.merge a (CounterState.merge b c) := by
  cases a <;> cases b <;> cases c <;> simp [CounterState.merge, u64_max_assoc]

theorem CounterState.le_merge_left (a b : CounterState) : a ≤ CounterState.merge a b := by
  cases a <;> cases b
  · exact u64_le_max_left _ _
  · trivial
  · trivial
  · trivial

theorem CounterState.le_merge_right (a b : CounterState) : b ≤ CounterState.merge a b := by
  rw [CounterState.merge_comm]
  exact CounterState.le_merge_left b a

theorem CounterState.merge_exhausted_left (b : CounterState) :
    CounterState.merge .exhausted b = .exhausted := by
  cases b <;> rfl

theorem CounterState.merge_exhausted_right (a : CounterState) :
    CounterState.merge a .exhausted = .exhausted := by
  cases a <;> rfl

/-- **`reserveNext` strictly advances state whenever it issues a stateful counter.** -/
theorem KeyState.reserveNext_some {s s' : KeyState} {c : UInt64}
    (h : s.reserveNext = (s', some c)) :
    s.counter = .active c ∧
    s.counter < s'.counter ∧
    (sfLeafSelect s.sfStructure (some c)).isSome = true ∧
    s'.pubkey = s.pubkey ∧
    s'.sfStructure = s.sfStructure := by
  unfold KeyState.reserveNext at h
  cases hc : s.counter with
  | exhausted => rw [hc] at h; cases h
  | active x =>
    rw [hc] at h
    dsimp only at h
    cases hl : sfLeafSelect s.sfStructure (some x) with
    | none => rw [hl] at h; cases h
    | some pos =>
      rw [hl] at h
      dsimp only at h
      split at h
      · rename_i hno_ovf
        cases hl2 : sfLeafSelect s.sfStructure (some (x + 1)) with
        | some pos2 =>
          rw [hl2] at h
          injection h with hs' hopt
          injection hopt with hxc
          subst hxc
          rw [← hs']
          have hlt : x < x + 1 := by
            rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt hno_ovf]
            omega
          exact ⟨rfl, hlt, by simp [hl], rfl, rfl⟩
        | none =>
          rw [hl2] at h
          injection h with hs' hopt
          injection hopt with hxc
          subst hxc
          rw [← hs']
          exact ⟨rfl, trivial, by simp [hl], rfl, rfl⟩
      · injection h with hs' hopt
        injection hopt with hxc
        subst hxc
        rw [← hs']
        exact ⟨rfl, trivial, by simp [hl], rfl, rfl⟩

/-- **Whenever `reserveNext` declines to issue a stateful counter, the resulting state is exhausted.** -/
theorem KeyState.reserveNext_none {s s' : KeyState}
    (h : s.reserveNext = (s', none)) :
    s'.counter = .exhausted ∧
    s'.exhausted = true ∧
    s'.pubkey = s.pubkey ∧
    s'.sfStructure = s.sfStructure := by
  unfold KeyState.reserveNext at h
  cases hc : s.counter with
  | exhausted =>
    rw [hc] at h
    injection h with hs' _
    rw [← hs']
    exact ⟨hc, by simp [KeyState.exhausted, hc, CounterState.isExhausted], rfl, rfl⟩
  | active x =>
    rw [hc] at h
    dsimp only at h
    cases hl : sfLeafSelect s.sfStructure (some x) with
    | none =>
      rw [hl] at h
      injection h with hs' _
      rw [← hs']
      exact ⟨rfl, rfl, rfl, rfl⟩
    | some pos =>
      rw [hl] at h
      dsimp only at h
      split at h
      · cases hl2 : sfLeafSelect s.sfStructure (some (x + 1)) <;> rw [hl2] at h <;> cases h
      · cases h

/-- **No counter reuse across monotonic reservations (`KeyState.reserveNext_no_reuse`).**
Once `s.reserveNext` reserves `c1` and transitions to `s1`, any subsequent state `s2` with
`s1.counter ≤ s2.counter` that reserves `c2` must satisfy `c1 < c2` (hence `c1 ≠ c2`). -/
theorem KeyState.reserveNext_no_reuse {s s1 s2 s3 : KeyState} {c1 c2 : UInt64}
    (h1 : s.reserveNext = (s1, some c1))
    (hmono : s1.counter ≤ s2.counter)
    (h2 : s2.reserveNext = (s3, some c2)) :
    c1 < c2 := by
  obtain ⟨hs, hlt, _, _, _⟩ := KeyState.reserveNext_some h1
  obtain ⟨hs2, _, _, _, _⟩ := KeyState.reserveNext_some h2
  have hlt2 : s.counter < s2.counter := CounterState.lt_of_lt_of_le hlt hmono
  rw [hs, hs2] at hlt2
  exact hlt2

/-- **`markExhausted` is permanent**: once exhausted, the key never reserves another stateful counter
and cannot be un-exhausted by `advanceTo` or `merge` from either side. -/
theorem KeyState.markExhausted_permanent (s : KeyState) :
    s.markExhausted.exhausted = true ∧
    s.markExhausted.reserveNext = (s.markExhausted, none) ∧
    (∀ t, (s.markExhausted.advanceTo t).exhausted = true) ∧
    (∀ other, (KeyState.merge s.markExhausted other).exhausted = true ∧
              (KeyState.merge other s.markExhausted).exhausted = true) := by
  refine ⟨rfl, rfl, fun t => ?_, fun other => ⟨?_, ?_⟩⟩
  · unfold KeyState.advanceTo KeyState.markExhausted KeyState.exhausted
    simp [CounterState.merge_exhausted_left, CounterState.isExhausted]
  · unfold KeyState.merge KeyState.markExhausted KeyState.exhausted
    split
    · simp [CounterState.merge_exhausted_left, CounterState.isExhausted]
    · split <;> rfl
  · unfold KeyState.merge KeyState.markExhausted KeyState.exhausted
    split
    · simp [CounterState.merge_exhausted_right, CounterState.isExhausted]
    · split <;> rfl

theorem KeyState.merge_idem (a : KeyState) : KeyState.merge a a = a := by
  unfold KeyState.merge
  have hp : (a.pubkey == a.pubkey) = true := (ba_beq_iff _ _).mpr rfl
  have hs : (a.sfStructure == a.sfStructure) = true := (ba_beq_iff _ _).mpr rfl
  simp [hp, hs, CounterState.merge_idem]

theorem KeyState.merge_comm {a b : KeyState} (hpk : a.pubkey = b.pubkey) :
    KeyState.merge a b = KeyState.merge b a := by
  unfold KeyState.merge
  have hpab : (a.pubkey == b.pubkey) = true := (ba_beq_iff _ _).mpr hpk
  have hpba : (b.pubkey == a.pubkey) = true := (ba_beq_iff _ _).mpr hpk.symm
  by_cases hsf : a.sfStructure = b.sfStructure
  · have hsab : (a.sfStructure == b.sfStructure) = true := (ba_beq_iff _ _).mpr hsf
    have hsba : (b.sfStructure == a.sfStructure) = true := (ba_beq_iff _ _).mpr hsf.symm
    simp only [hpab, hpba, hsab, hsba, Bool.and_self, ↓reduceIte]
    cases a; cases b; simp only at hpk hsf; subst hpk; subst hsf
    simp [CounterState.merge_comm]
  · have hsab : (a.sfStructure == b.sfStructure) = false := ba_beq_false hsf
    have hsba : (b.sfStructure == a.sfStructure) = false := ba_beq_false (Ne.symm hsf)
    simp only [hpab, hpba, hsab, hsba, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    rw [hpk]
    cases hlt : a.sfStructure.lexLt b.sfStructure
    · cases hgt : b.sfStructure.lexLt a.sfStructure
      · exact absurd (eq_of_not_lexLt hlt hgt) hsf
      · simp
    · simp [lexLt_asymm hlt]

private def minLex (a b : ByteArray) : ByteArray :=
  if a.lexLt b then a else b

private theorem minLex_idem (a : ByteArray) : minLex a a = a := by
  unfold minLex; simp [lexLt_irrefl]

private theorem minLex_assoc (a b c : ByteArray) :
    minLex (minLex a b) c = minLex a (minLex b c) := by
  unfold minLex
  cases hab : a.lexLt b <;> cases hbc : b.lexLt c
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hba : b.lexLt a
    · have h := eq_of_not_lexLt hab hba; subst h; simp [hbc]
    · cases hcb : c.lexLt b
      · have h := eq_of_not_lexLt hbc hcb; subst h; simp [hab]
      · have hca : c.lexLt a := lexLt_trans hcb hba
        have hac : a.lexLt c = false := lexLt_asymm hca
        simp [hac, hbc]
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hac : a.lexLt c <;> simp [hab, hbc]
  · simp only [↓reduceIte]
    cases hcb : c.lexLt b
    · have h := eq_of_not_lexLt hbc hcb; subst h; simp [hab]
    · cases hac : a.lexLt c <;> simp [hac]
  · simp only [↓reduceIte]
    have hac : a.lexLt c := lexLt_trans hab hbc
    simp [hab, hac]

theorem KeyState.merge_assoc {a b c : KeyState}
    (hab : a.pubkey = b.pubkey) (hbc : b.pubkey = c.pubkey) :
    KeyState.merge (KeyState.merge a b) c = KeyState.merge a (KeyState.merge b c) := by
  have hchar : ∀ x y : KeyState, x.pubkey = y.pubkey →
      KeyState.merge x y =
        { pubkey := x.pubkey
          sfStructure := minLex x.sfStructure y.sfStructure
          counter := if x.sfStructure = y.sfStructure then CounterState.merge x.counter y.counter else .exhausted } := by
    intro x y hxy
    unfold KeyState.merge minLex
    have hpxy : (x.pubkey == y.pubkey) = true := (ba_beq_iff _ _).mpr hxy
    by_cases hsf : x.sfStructure = y.sfStructure
    · have hsxy : (x.sfStructure == y.sfStructure) = true := (ba_beq_iff _ _).mpr hsf
      simp only [hpxy, hsxy, Bool.and_self, ↓reduceIte]
      rw [hsf, lexLt_irrefl]
      simp
    · have hsxy : (x.sfStructure == y.sfStructure) = false := ba_beq_false hsf
      simp [hpxy, hsxy, hsf]
  have hac : a.pubkey = c.pubkey := hab.trans hbc
  have h1 := hchar a b hab
  have h2 := hchar b c hbc
  rw [h1, h2]
  have h3 := hchar
    { pubkey := a.pubkey
      sfStructure := minLex a.sfStructure b.sfStructure
      counter := if a.sfStructure = b.sfStructure then CounterState.merge a.counter b.counter else .exhausted }
    c hac
  have h4 := hchar a
    { pubkey := b.pubkey
      sfStructure := minLex b.sfStructure c.sfStructure
      counter := if b.sfStructure = c.sfStructure then CounterState.merge b.counter c.counter else .exhausted }
    hab
  rw [h3, h4]
  simp only [KeyState.mk.injEq, true_and]
  refine ⟨minLex_assoc a.sfStructure b.sfStructure c.sfStructure, ?_⟩
  by_cases hs1 : a.sfStructure = b.sfStructure
  · by_cases hs2 : b.sfStructure = c.sfStructure
    · simp [hs1, hs2, minLex_idem, CounterState.merge_assoc]
    · simp [hs1, hs2, minLex_idem, CounterState.merge_exhausted_right]
  · by_cases hs2 : b.sfStructure = c.sfStructure
    · rw [← hs2]
      simp [hs1, minLex_idem, CounterState.merge_exhausted_left]
    · simp only [hs1, hs2, ↓reduceIte]
      split <;> split
      · rw [CounterState.merge_exhausted_left, CounterState.merge_exhausted_right]
      · exact CounterState.merge_exhausted_left _
      · exact (CounterState.merge_exhausted_right _).symm
      · rfl

theorem KeyState.le_merge_left (a b : KeyState) :
    a.counter ≤ (KeyState.merge a b).counter := by
  unfold KeyState.merge
  split
  · exact CounterState.le_merge_left a.counter b.counter
  · split <;> trivial

theorem KeyState.le_merge_right (a b : KeyState) :
    b.counter ≤ (KeyState.merge a b).counter := by
  unfold KeyState.merge
  split
  · exact CounterState.le_merge_right a.counter b.counter
  · split <;> trivial

theorem KeyState.merge_exhausted_left {a b : KeyState} (h : a.exhausted = true) :
    (KeyState.merge a b).exhausted = true := by
  have ha : a.counter = .exhausted := by
    unfold KeyState.exhausted at h
    cases hc : a.counter <;> simp [hc, CounterState.isExhausted] at h ⊢
  unfold KeyState.merge KeyState.exhausted
  split
  · simp [ha, CounterState.merge_exhausted_left, CounterState.isExhausted]
  · split <;> rfl

theorem KeyState.merge_exhausted_right {a b : KeyState} (h : b.exhausted = true) :
    (KeyState.merge a b).exhausted = true := by
  have hb : b.counter = .exhausted := by
    unfold KeyState.exhausted at h
    cases hc : b.counter <;> simp [hc, CounterState.isExhausted] at h ⊢
  unfold KeyState.merge KeyState.exhausted
  split
  · simp [hb, CounterState.merge_exhausted_right, CounterState.isExhausted]
  · split <;> rfl

/-! ## 6. Verifier input rejections (`Winnow.Shrincs.verify`) -/

/-- `verify` rejects any public key whose length is not 48 bytes (`SHRINCS_PUBKEY_SIZE`). -/
theorem verify_rejects_bad_pubkey_len (message signature ctx pubkey : ByteArray)
    (h : pubkey.size ≠ SHRINCS_PUBKEY_SIZE) :
    verify message signature ctx pubkey = false := by
  unfold verify
  by_cases hctx : ctx.size > SHRINCS_MAX_CTX_SIZE
  · simp [hctx]
  · have hpk : (pubkey.size != SHRINCS_PUBKEY_SIZE) = true := by simp [h]
    simp [hctx, hpk]

/-- `verify` rejects any context longer than 255 bytes (`SHRINCS_MAX_CTX_SIZE`). -/
theorem verify_rejects_oversized_ctx (message signature ctx pubkey : ByteArray)
    (h : ctx.size > SHRINCS_MAX_CTX_SIZE) :
    verify message signature ctx pubkey = false := by
  unfold verify
  simp [h]

/-- `verify` rejects empty signatures. -/
theorem verify_rejects_empty_sig (message signature ctx pubkey : ByteArray)
    (h : signature.size = 0) :
    verify message signature ctx pubkey = false := by
  unfold verify
  by_cases hctx : ctx.size > SHRINCS_MAX_CTX_SIZE
  · simp [hctx]
  · by_cases hpk : pubkey.size = SHRINCS_PUBKEY_SIZE
    · have hpkb : (pubkey.size != SHRINCS_PUBKEY_SIZE) = false := by simp [hpk]
      simp [hctx, hpkb, h]
    · have hpkb : (pubkey.size != SHRINCS_PUBKEY_SIZE) = true := by simp [hpk]
      simp [hctx, hpkb]

end Winnow.Proofs.Shrincs
