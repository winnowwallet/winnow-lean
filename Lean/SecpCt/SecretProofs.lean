import SecpCt.Proofs
import SecpCt.ScalarProofs
import SecpCt.SecretOps

/-! # The secret field and scalar operations are the plain ones (`SecpCt.SecretProofs`)

For each operation of `SecpCt/SecretOps.lean`: what it leaves in its cell, read as an `Fe` or an `Sc`
(`toFe`, `toSc`), is what the function of `SecpCt/Field.lean` or `SecpCt/Scalar.lean` returns for the same
words. So every theorem about `Fe` and `Sc` holds of the secret code. `declassify%` and the `CT` barriers are
the identity to the kernel, and these proofs see through them by `rfl`. -/

namespace SecpCt

theorem sMask_eq_mask {b : UInt64} (hb : b = 0 ∨ b = 1) : sMask b = mask b := by
  rcases hb with rfl | rfl <;> decide

theorem sSelect_eq_select (b x y : UInt64) (hb : b = 0 ∨ b = 1) :
    sSelect (sMask b) x y = select (mask b) x y := by
  apply UInt64.eq_of_toBitVec_eq
  rw [sSelect, CT.select64, CT.barrier64, sMask_eq_mask hb, select]
  rcases hb with rfl | rfl
  · have hm : (mask 0).toBitVec = 0#64 := by decide
    rw [UInt64.toBitVec_xor, UInt64.toBitVec_and, UInt64.toBitVec_xor,
        UInt64.toBitVec_or, UInt64.toBitVec_and, UInt64.toBitVec_and,
        UInt64.toBitVec_not, hm]
    ext i hi
    simp only [BitVec.getElem_xor, BitVec.getElem_and, BitVec.getElem_or,
               BitVec.getElem_not, BitVec.getElem_zero]
    cases x.toBitVec[i] <;> cases y.toBitVec[i] <;> rfl
  · have hm : (mask 1).toBitVec = BitVec.allOnes 64 := by decide
    rw [UInt64.toBitVec_xor, UInt64.toBitVec_and, UInt64.toBitVec_xor,
        UInt64.toBitVec_or, UInt64.toBitVec_and, UInt64.toBitVec_and,
        UInt64.toBitVec_not, hm]
    ext i hi
    simp only [BitVec.getElem_xor, BitVec.getElem_and, BitVec.getElem_or,
               BitVec.getElem_not, BitVec.getElem_allOnes]
    cases x.toBitVec[i] <;> cases y.toBitVec[i] <;> rfl

theorem sCarryOf_le_one (a b s : UInt64) : sCarryOf a b s = 0 ∨ sCarryOf a b s = 1 := by
  have h : (sCarryOf a b s).toNat < 2 := by
    change ((((a &&& b) ||| ((a ||| b) &&& ~~~s)) >>> 63)).toNat < 2
    rw [UInt64.toNat_shiftRight]
    have hx : ((a &&& b) ||| ((a ||| b) &&& ~~~s)).toNat < 2 ^ 64 := UInt64.toNat_lt _
    have hs : UInt64.toNat 63 % 64 = 63 := by decide
    rw [hs, Nat.shiftRight_eq_div_pow]
    omega
  cases hval : (sCarryOf a b s).toNat with
  | zero => exact Or.inl (UInt64.toNat_inj.mp hval)
  | succ n =>
    have hn : n = 0 := by omega
    subst hn
    exact Or.inr (UInt64.toNat_inj.mp hval)

theorem sBorrowOf_le_one (a b d : UInt64) : sBorrowOf a b d = 0 ∨ sBorrowOf a b d = 1 := by
  have h : (sBorrowOf a b d).toNat < 2 := by
    change ((((~~~a &&& b) ||| ((~~~a ||| b) &&& d)) >>> 63)).toNat < 2
    rw [UInt64.toNat_shiftRight]
    have hx : ((~~~a &&& b) ||| ((~~~a ||| b) &&& d)).toNat < 2 ^ 64 := UInt64.toNat_lt _
    have hs : UInt64.toNat 63 % 64 = 63 := by decide
    rw [hs, Nat.shiftRight_eq_div_pow]
    omega
  cases hval : (sBorrowOf a b d).toNat with
  | zero => exact Or.inl (UInt64.toNat_inj.mp hval)
  | succ n =>
    have hn : n = 0 := by omega
    subst hn
    exact Or.inr (UInt64.toNat_inj.mp hval)

theorem sCarryOf_eq (a b s : UInt64) : sCarryOf a b s = carryOf a b s := rfl
private theorem sBorrowOf_eq (a b d : UInt64) : sBorrowOf a b d = borrowOf a b d := rfl
private theorem lcDeclassify_eq (reason : String) (x : UInt64) : lcDeclassify reason x = x := rfl

theorem isZero64_eq_nonzero_xor_one (x : UInt64) : CT.isZero64 x = nonzero x ^^^ 1 := rfl

namespace SecretFe

theorem canonInPlace_toFe (u0 u1 u2 u3 : UInt64) :
    (canonInPlace u0 u1 u2 u3).toFe = Fe.canon u0 u1 u2 u3 := by
  unfold canonInPlace Fe.canon SecretFe.toFe adc
  simp only [UInt64.add_zero, sCarryOf_eq]
  have hk := sCarryOf_le_one u3 0 (u3 + carryOf u2 0 (u2 + carryOf u1 0 (u1 + carryOf u0 Fe.c (u0 + Fe.c))))
  rw [sCarryOf_eq] at hk
  simp only [sSelect_eq_select _ _ _ hk]

theorem addInPlace_toFe (a b : SecretFe) :
    (addInPlace a b).toFe = Fe.add a.toFe b.toFe := by
  unfold addInPlace Fe.add SecretFe.toFe adc
  simp only [UInt64.add_zero, sCarryOf_eq]
  have hk := sCarryOf_le_one a.a3 b.a3 (a.a3 + b.a3 + sCarryOf a.a2 b.a2 (a.a2 + b.a2 + sCarryOf a.a1 b.a1 (a.a1 + b.a1 + sCarryOf a.a0 b.a0 (a.a0 + b.a0))))
  simp only [sCarryOf_eq] at hk
  rw [sMask_eq_mask hk]
  exact canonInPlace_toFe _ _ _ _

theorem subInPlace_toFe (a b : SecretFe) :
    (subInPlace a b).toFe = Fe.sub a.toFe b.toFe := by
  unfold subInPlace Fe.sub SecretFe.toFe sbb
  simp only [UInt64.sub_zero, sBorrowOf_eq]
  have hk := sBorrowOf_le_one a.a3 b.a3 (a.a3 - b.a3 - sBorrowOf a.a2 b.a2 (a.a2 - b.a2 - sBorrowOf a.a1 b.a1 (a.a1 - b.a1 - sBorrowOf a.a0 b.a0 (a.a0 - b.a0))))
  simp only [sBorrowOf_eq] at hk
  rw [sMask_eq_mask hk]

theorem chooseInPlace_toFe {bit : UInt64} (hb : bit = 0 ∨ bit = 1) (a b : SecretFe) :
    (chooseInPlace bit a b).toFe = Fe.choose (mask bit) a.toFe b.toFe := by
  unfold chooseInPlace Fe.choose SecretFe.toFe
  simp only [sSelect_eq_select _ _ _ hb]

theorem ctEq_eq (a b : SecretFe) : ctEq a b = Fe.ctEq a.toFe b.toFe := by
  unfold ctEq Fe.ctEq SecretFe.toFe
  rw [lcDeclassify_eq]
  rfl

theorem tempStackEq_eq (a b : SecretFe) (m : UInt64) :
    tempStackEq a b m = Fe.ctEq ⟨a.a0 ^^^ m, a.a1 ^^^ m, a.a2 ^^^ m, a.a3 ^^^ m⟩ b.toFe := by
  unfold tempStackEq
  exact ctEq_eq _ _

end SecretFe

namespace SecretSc

theorem bit_or_xor_one_le_one {k below : UInt64}
    (hk : k = 0 ∨ k = 1) (hb : below = 0 ∨ below = 1) :
    (k ||| (below ^^^ 1)) = 0 ∨ (k ||| (below ^^^ 1)) = 1 := by
  rcases hk with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

theorem reduceOnceInPlace_toSc (u0 u1 u2 u3 k : UInt64) (hk : k = 0 ∨ k = 1) :
    (reduceOnceInPlace u0 u1 u2 u3 k).toSc = Sc.reduceOnce u0 u1 u2 u3 k := by
  unfold reduceOnceInPlace Sc.reduceOnce Sc.lessN SecretSc.toSc sbb
  simp only [UInt64.sub_zero, sBorrowOf_eq]
  have hb := sBorrowOf_le_one u3 Sc.n3 (u3 - Sc.n3 - sBorrowOf u2 Sc.n2 (u2 - Sc.n2 - sBorrowOf u1 Sc.n1 (u1 - Sc.n1 - sBorrowOf u0 Sc.n0 (u0 - Sc.n0))))
  rw [sBorrowOf_eq] at hb
  have hm := bit_or_xor_one_le_one hk hb
  change Sc.mk (sSelect (sMask _) _ _) (sSelect (sMask _) _ _) (sSelect (sMask _) _ _) (sSelect (sMask _) _ _) =
    Sc.mk (select (mask _) _ _) (select (mask _) _ _) (select (mask _) _ _) (select (mask _) _ _)
  congr 1 <;> exact sSelect_eq_select _ _ _ hm

theorem addInPlace_toSc (a b : SecretSc) :
    (addInPlace a b).toSc = Sc.add a.toSc b.toSc := by
  unfold addInPlace Sc.add SecretSc.toSc adc
  simp only [UInt64.add_zero, sCarryOf_eq]
  have hk := sCarryOf_le_one a.a3 b.a3 (a.a3 + b.a3 + sCarryOf a.a2 b.a2 (a.a2 + b.a2 + sCarryOf a.a1 b.a1 (a.a1 + b.a1 + sCarryOf a.a0 b.a0 (a.a0 + b.a0))))
  rw [sCarryOf_eq] at hk
  exact reduceOnceInPlace_toSc _ _ _ _ _ hk

theorem chooseInPlace_toSc {bit : UInt64} (hb : bit = 0 ∨ bit = 1) (a b : SecretSc) :
    (chooseInPlace bit a b).toSc = Sc.choose (mask bit) a.toSc b.toSc := by
  unfold chooseInPlace Sc.choose SecretSc.toSc
  simp only [sSelect_eq_select _ _ _ hb]

theorem ctEq_eq (a b : SecretSc) : ctEq a b = Sc.ctEq a.toSc b.toSc := by
  unfold ctEq Sc.ctEq SecretSc.toSc
  rw [lcDeclassify_eq]
  rfl

theorem isBelowN_eq (s : SecretSc) : isBelowN s = (Sc.lessN s.a0 s.a1 s.a2 s.a3).2 := by
  unfold isBelowN Sc.lessN sbb
  simp only [UInt64.sub_zero, sBorrowOf_eq, lcDeclassify_eq]

theorem isBelowNWords_eq (u0 u1 u2 u3 : UInt64) :
    isBelowNWords u0 u1 u2 u3 = (Sc.lessN u0 u1 u2 u3).2 := by
  unfold isBelowNWords
  exact isBelowN_eq _

theorem isKey_eq (s : SecretSc) :
    isKey s = ((Sc.lessN s.a0 s.a1 s.a2 s.a3).2 &&& nonzero (s.a0 ||| s.a1 ||| s.a2 ||| s.a3)) := by
  unfold isKey Sc.lessN sbb
  simp only [UInt64.sub_zero, sBorrowOf_eq, isZero64_eq_nonzero_xor_one, lcDeclassify_eq]
  have hz : (nonzero (s.a0 ||| s.a1 ||| s.a2 ||| s.a3)).toNat < 2 := by
    change (((s.a0 ||| s.a1 ||| s.a2 ||| s.a3) ||| (0 - (s.a0 ||| s.a1 ||| s.a2 ||| s.a3))) >>> 63).toNat < 2
    rw [UInt64.toNat_shiftRight]
    have hx := UInt64.toNat_lt ((s.a0 ||| s.a1 ||| s.a2 ||| s.a3) ||| (0 - (s.a0 ||| s.a1 ||| s.a2 ||| s.a3)))
    have hs : UInt64.toNat 63 % 64 = 63 := by decide
    rw [hs, Nat.shiftRight_eq_div_pow]
    omega
  have h01 : nonzero (s.a0 ||| s.a1 ||| s.a2 ||| s.a3) = 0 ∨ nonzero (s.a0 ||| s.a1 ||| s.a2 ||| s.a3) = 1 := by
    cases hval : (nonzero (s.a0 ||| s.a1 ||| s.a2 ||| s.a3)).toNat with
    | zero => exact Or.inl (UInt64.toNat_inj.mp hval)
    | succ n =>
      have hn : n = 0 := by omega
      subst hn
      exact Or.inr (UInt64.toNat_inj.mp hval)
  rcases h01 with h | h <;> simp [h]

end SecretSc

/-! ## Multiplication, and what the ladder's steps are made of -/

set_option maxRecDepth 100000 in
theorem Fe.mul_eq_words (a b : Fe) :
    Fe.mul a b =
      Fe.canon (Fe.mulWords a.a0 a.a1 a.a2 a.a3 b.a0 b.a1 b.a2 b.a3).1
        (Fe.mulWords a.a0 a.a1 a.a2 a.a3 b.a0 b.a1 b.a2 b.a3).2.1
        (Fe.mulWords a.a0 a.a1 a.a2 a.a3 b.a0 b.a1 b.a2 b.a3).2.2.1
        (Fe.mulWords a.a0 a.a1 a.a2 a.a3 b.a0 b.a1 b.a2 b.a3).2.2.2 := rfl

namespace SecretFe

theorem mulInPlace_toFe (a b : SecretFe) : (mulInPlace a b).toFe = Fe.mul a.toFe b.toFe := by
  rw [Fe.mul_eq_words]
  simp only [mulInPlace]
  rw [canonInPlace_toFe]
  simp only [SecretFe.toFe]

theorem setInPlace_toFe (a b : SecretFe) : (setInPlace a b).toFe = a.toFe := by
  rw [setInPlace, chooseInPlace_toFe (Or.inr rfl), Fe.choose_one]

theorem mulTo_toFe (a b t : SecretFe) : (mulTo a b t).toFe = Fe.mul a.toFe b.toFe := by
  rw [mulTo, mulInPlace_toFe, setInPlace_toFe]

theorem addTo_toFe (a b t : SecretFe) : (addTo a b t).toFe = Fe.add a.toFe b.toFe := by
  rw [addTo, addInPlace_toFe, setInPlace_toFe]

theorem subTo_toFe (a b t : SecretFe) : (subTo a b t).toFe = Fe.sub a.toFe b.toFe := by
  rw [subTo, subInPlace_toFe, setInPlace_toFe]

theorem isZero_eq (a : SecretFe) : isZero a = Fe.isZero a.toFe := rfl

theorem ofFe_toFe (a : Fe) : (ofFe a).toFe = a := rfl

theorem reveal_eq (a : SecretFe) : reveal a = a.toFe := rfl

end SecretFe

namespace SecretSc

theorem reduceInPlace_toSc (s : SecretSc) : (reduceInPlace s).toSc = Sc.reduceOnce s.a0 s.a1 s.a2 s.a3 0 :=
  reduceOnceInPlace_toSc _ _ _ _ _ (Or.inl rfl)

theorem load_reduce (b : ByteArray) : (reduceInPlace (load b)).toSc = Sc.ofBytes b :=
  reduceInPlace_toSc _

theorem load_isKey (b : ByteArray) : isKey (load b) = Sc.isKey b := by
  rw [isKey_eq]; rfl

theorem bitAt_eq (k : SecretSc) (i : UInt64) : k.bitAt i = k.toSc.bitAt i := rfl

end SecretSc

/-! ## The scalar operations signing adds -/

/-- The barrier's choice is the mask's choice, for any mask: both take each bit from `a` where the mask's bit
is set and from `b` where it is not. -/
theorem select64_eq_select (m a b : UInt64) : CT.select64 m a b = select m a b := by
  apply UInt64.eq_of_toBitVec_eq
  simp only [CT.select64, CT.barrier64, select, UInt64.toBitVec_xor, UInt64.toBitVec_and, UInt64.toBitVec_or,
    UInt64.toBitVec_not]
  ext i hi
  simp only [BitVec.getElem_xor, BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not]
  cases m.toBitVec[i] <;> cases a.toBitVec[i] <;> cases b.toBitVec[i] <;> rfl

theorem Sc.neg_eq_words (a : Sc) :
    Sc.neg a = ⟨(Sc.negWords a.a0 a.a1 a.a2 a.a3).1, (Sc.negWords a.a0 a.a1 a.a2 a.a3).2.1,
      (Sc.negWords a.a0 a.a1 a.a2 a.a3).2.2.1, (Sc.negWords a.a0 a.a1 a.a2 a.a3).2.2.2⟩ := rfl

namespace SecretSc

theorem reduceWideInPlace_toSc (t : SecretWide) (out : SecretSc) :
    (reduceWideInPlace t out).toSc = Sc.reduceWide t.w0 t.w1 t.w2 t.w3 t.w4 t.w5 t.w6 t.w7 := by
  have chosen := Sc.choose_one (Sc.reduceWide t.w0 t.w1 t.w2 t.w3 t.w4 t.w5 t.w6 t.w7) out.toSc
  simp only [reduceWideInPlace, SecretSc.toSc, sSelect_eq_select _ _ _ (Or.inr rfl)]
  exact chosen

theorem negIfInPlace_toSc {bit : UInt64} (hb : bit = 0 ∨ bit = 1) (a : SecretSc) :
    (negIfInPlace bit a).toSc = Sc.negIf bit a.toSc := by
  rw [Sc.negIf, Sc.neg_eq_words]
  simp only [negIfInPlace, SecretSc.toSc, Sc.choose, sSelect_eq_select _ _ _ hb]

theorem lowSInPlace_toSc (a : SecretSc) :
    (lowSInPlace a).toSc = Sc.negIf (Sc.isHigh a.toSc) a.toSc := by
  have hb := sBorrowOf_le_one Sc.half3 a.a3
    (Sc.half3 - a.a3 - sBorrowOf Sc.half2 a.a2
      (Sc.half2 - a.a2 - sBorrowOf Sc.half1 a.a1
        (Sc.half1 - a.a1 - sBorrowOf Sc.half0 a.a0 (Sc.half0 - a.a0))))
  have hHigh : Sc.isHigh a.toSc = sBorrowOf Sc.half3 a.a3
      (Sc.half3 - a.a3 - sBorrowOf Sc.half2 a.a2
        (Sc.half2 - a.a2 - sBorrowOf Sc.half1 a.a1
          (Sc.half1 - a.a1 - sBorrowOf Sc.half0 a.a0 (Sc.half0 - a.a0)))) := by
    unfold Sc.isHigh SecretSc.toSc sbb
    simp only [UInt64.sub_zero, sBorrowOf_eq]
  rw [Sc.negIf, Sc.neg_eq_words, hHigh]
  simp only [lowSInPlace, SecretSc.toSc, Sc.choose, sSelect_eq_select _ _ _ hb]

theorem isZero_eq (a : SecretSc) : isZero a = Sc.isZero a.toSc := rfl

theorem ofSc_toSc (a : Sc) : (ofSc a).toSc = a := rfl

theorem reveal_eq (a : SecretSc) : reveal a = a.toSc := rfl

theorem toBytes_eq (a : SecretSc) : a.toBytes = a.toSc.bytes := rfl

end SecretSc

namespace SecretWide

theorem setLowInPlace_low (b : SecretSc) (t : SecretWide) : (setLowInPlace b t).low = b.toSc := by
  have chosen := Sc.choose_one b.toSc t.low
  simp only [setLowInPlace, SecretWide.low, SecretSc.toSc, sSelect_eq_select _ _ _ (Or.inr rfl)]
  exact chosen

theorem mulInPlace_words (a : SecretSc) (t : SecretWide) :
    (mulInPlace a t).words = Sc.mulWide4 a.toSc t.low := by
  simp only [mulInPlace, SecretWide.words, SecretSc.toSc, SecretWide.low]

end SecretWide

/-- **A product in three steps is `Sc.mul`.** With `b` put in a wide cell, the cell multiplied by `a` and the
cell reduced into `out`, `out` holds `a · b` modulo N. -/
theorem SecretSc.mul_steps (a b out : SecretSc) (t : SecretWide) :
    (SecretSc.reduceWideInPlace (SecretWide.mulInPlace a (SecretWide.setLowInPlace b t)) out).toSc =
      Sc.mul a.toSc b.toSc := by
  rw [SecretSc.reduceWideInPlace_toSc]
  have words := SecretWide.mulInPlace_words a (SecretWide.setLowInPlace b t)
  rw [SecretWide.setLowInPlace_low] at words
  generalize SecretWide.mulInPlace a (SecretWide.setLowInPlace b t) = p at words
  unfold Sc.mul
  rw [← words]
  rfl

theorem SecretScPow.square_mk (r : SecretSc) (wide : SecretWide) :
    SecretScPow.square ⟨r, wide⟩ =
      let w := SecretWide.mulInPlace r (SecretWide.setLowInPlace r wide)
      ⟨SecretSc.reduceWideInPlace w r, w⟩ := rfl

theorem SecretScPow.mul_mk (a r : SecretSc) (wide : SecretWide) :
    SecretScPow.mul a ⟨r, wide⟩ =
      let w := SecretWide.mulInPlace r (SecretWide.setLowInPlace a wide)
      ⟨SecretSc.reduceWideInPlace w r, w⟩ := rfl

theorem SecretScPow.result_mk (r : SecretSc) (wide : SecretWide) :
    SecretScPow.result ⟨r, wide⟩ = r := rfl

theorem SecretScPow.square_r_toSc (st : SecretScPow) :
    (SecretScPow.square st).r.toSc = Sc.mul st.r.toSc st.r.toSc := by
  cases st with | mk r wide =>
  rw [SecretScPow.square_mk]
  exact SecretSc.mul_steps r r r wide

theorem SecretScPow.mul_r_toSc (a : SecretSc) (st : SecretScPow) :
    (SecretScPow.mul a st).r.toSc = Sc.mul st.r.toSc a.toSc := by
  cases st with | mk r wide =>
  rw [SecretScPow.mul_mk]
  exact SecretSc.mul_steps r a r wide

theorem SecretScPow.result_toSc (st : SecretScPow) :
    (SecretScPow.result st).toSc = st.r.toSc := by
  cases st; rfl

theorem SecretSc.powerFrom_toSc (a : SecretSc) (word : UInt64) (n : Nat) :
    ∀ (i : UInt64), i.toNat = n → ∀ (st : SecretScPow),
      (SecretSc.powerFrom a word i st).r.toSc = Sc.powerFrom a.toSc word i st.r.toSc := by
  induction n with
  | zero =>
    intro i hi st
    have hnot : ¬ (0 < i) := by
      intro hlt
      have h1 : (0 : UInt64).toNat < i.toNat := UInt64.lt_iff_toNat_lt.mp hlt
      have h0 : (0 : UInt64).toNat = 0 := rfl
      omega
    rw [SecretSc.powerFrom, Sc.powerFrom]
    simp only [hnot, ↓reduceDIte]
  | succ n ih =>
    intro i hi st
    have h0 : (0 : UInt64).toNat = 0 := rfl
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hpos : 0 < i := UInt64.lt_iff_toNat_lt.mpr (by omega)
    have hdec : (i - 1).toNat = n := by
      have one : (1 : UInt64) ≤ i := UInt64.le_iff_toNat_le.mpr (by omega)
      rw [UInt64.toNat_sub_of_le _ _ one]
      omega
    rw [SecretSc.powerFrom, Sc.powerFrom]
    simp only [hpos, ↓reduceDIte]
    by_cases hbit : ((word >>> (i - 1)) &&& 1 == 1) = true
    · simp only [hbit, ↓reduceIte]
      rw [ih (i - 1) hdec, SecretScPow.mul_r_toSc, SecretScPow.square_r_toSc]
    · simp only [hbit, Bool.false_eq_true, ↓reduceIte]
      rw [ih (i - 1) hdec, SecretScPow.square_r_toSc]

/-- **Scalar inversion in secret cells is `Sc.inv`.** -/
theorem SecretSc.inv_toSc (a : SecretSc) : (SecretSc.inv a).toSc = Sc.inv a.toSc := by
  unfold SecretSc.inv Sc.inv Sc.power
  rw [SecretScPow.result_toSc,
      SecretSc.powerFrom_toSc a _ 64 64 rfl,
      SecretSc.powerFrom_toSc a _ 64 64 rfl,
      SecretSc.powerFrom_toSc a _ 64 64 rfl,
      SecretSc.powerFrom_toSc a _ 64 64 rfl]
  rfl

end SecpCt
