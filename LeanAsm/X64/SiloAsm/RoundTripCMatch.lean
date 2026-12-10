/-
  SiloAsm.RoundTripCMatch

  Kernel equivalence proofs for the multi-pass `Lean -> C -> Lean` round-trip (`Stage 1`):
  `Lean_0 (SecpCt) -> C_1 -> Lean_1 -> C_2 -> Lean_2 -> C_3 -> Lean_3 (-> C_4)`.

  Proves via `bv_decide` that the lifted definitions at Pass 1, Pass 2, and Pass 3 compute the
  exact functions of Silo's pinned `SecpCt.Field` source (`Fe.add`, `Fe.sub`, `Fe.choose`,
  `Fe.same`), and proves via `rfl` that all five lifted functions (including 756-binding `Fe.mul`)
  reach an exact syntactic fixed point at Pass 1 (`p1 = p2 = p3`).
-/

import SiloAsm.RoundTripCGen
import Std.Tactic.BVDecide

namespace SiloAsm.RoundTripC

private theorem fe_ext {x y : SecpCt.Fe}
    (h0 : x.a0 = y.a0) (h1 : x.a1 = y.a1) (h2 : x.a2 = y.a2) (h3 : x.a3 = y.a3) : x = y := by
  cases x; cases y; simp_all

/-! ## `Fe.add`: Pass 1, Pass 2, Pass 3 functional equivalence to `SecpCt.Fe.add` -/

set_option maxHeartbeats 1600000 in
theorem feAdd_c_p1_eq (a b : SecpCt.Fe) : feAdd_c_p1 a b = SecpCt.Fe.add a b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  apply fe_ext <;>
  · simp only [feAdd_c_p1, SecpCt.Fe.add, SecpCt.Fe.canon, SecpCt.adc, SecpCt.carryOf,
      SecpCt.mask, SecpCt.select, SecpCt.Fe.c]
    bv_decide

set_option maxHeartbeats 1600000 in
theorem feAdd_c_p2_eq (a b : SecpCt.Fe) : feAdd_c_p2 a b = SecpCt.Fe.add a b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  apply fe_ext <;>
  · simp only [feAdd_c_p2, SecpCt.Fe.add, SecpCt.Fe.canon, SecpCt.adc, SecpCt.carryOf,
      SecpCt.mask, SecpCt.select, SecpCt.Fe.c]
    bv_decide

set_option maxHeartbeats 1600000 in
theorem feAdd_c_p3_eq (a b : SecpCt.Fe) : feAdd_c_p3 a b = SecpCt.Fe.add a b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  apply fe_ext <;>
  · simp only [feAdd_c_p3, SecpCt.Fe.add, SecpCt.Fe.canon, SecpCt.adc, SecpCt.carryOf,
      SecpCt.mask, SecpCt.select, SecpCt.Fe.c]
    bv_decide

/-! ## `Fe.sub`: Pass 1, Pass 2, Pass 3 functional equivalence to `SecpCt.Fe.sub` -/

set_option maxHeartbeats 1600000 in
theorem feSub_c_p1_eq (a b : SecpCt.Fe) : feSub_c_p1 a b = SecpCt.Fe.sub a b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  apply fe_ext <;>
  · simp only [feSub_c_p1, SecpCt.Fe.sub, SecpCt.sbb, SecpCt.borrowOf, SecpCt.mask, SecpCt.Fe.c]
    bv_decide

set_option maxHeartbeats 1600000 in
theorem feSub_c_p2_eq (a b : SecpCt.Fe) : feSub_c_p2 a b = SecpCt.Fe.sub a b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  apply fe_ext <;>
  · simp only [feSub_c_p2, SecpCt.Fe.sub, SecpCt.sbb, SecpCt.borrowOf, SecpCt.mask, SecpCt.Fe.c]
    bv_decide

set_option maxHeartbeats 1600000 in
theorem feSub_c_p3_eq (a b : SecpCt.Fe) : feSub_c_p3 a b = SecpCt.Fe.sub a b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  apply fe_ext <;>
  · simp only [feSub_c_p3, SecpCt.Fe.sub, SecpCt.sbb, SecpCt.borrowOf, SecpCt.mask, SecpCt.Fe.c]
    bv_decide

/-! ## `Fe.choose`: Pass 1, Pass 2, Pass 3 functional equivalence to `SecpCt.Fe.choose` -/

theorem feChoose_c_p1_eq (m : UInt64) (a b : SecpCt.Fe) :
    feChoose_c_p1 m a b = SecpCt.Fe.choose m a b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  apply fe_ext <;>
  · unfold feChoose_c_p1 SecpCt.Fe.choose SecpCt.select
    bv_decide

theorem feChoose_c_p2_eq (m : UInt64) (a b : SecpCt.Fe) :
    feChoose_c_p2 m a b = SecpCt.Fe.choose m a b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  apply fe_ext <;>
  · unfold feChoose_c_p2 SecpCt.Fe.choose SecpCt.select
    bv_decide

theorem feChoose_c_p3_eq (m : UInt64) (a b : SecpCt.Fe) :
    feChoose_c_p3 m a b = SecpCt.Fe.choose m a b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  apply fe_ext <;>
  · unfold feChoose_c_p3 SecpCt.Fe.choose SecpCt.select
    bv_decide

/-! ## `Fe.same` (negative control with 3 short-circuit branches): Pass 1..3 equivalence -/

theorem feSame_c_p1_eq (a b : SecpCt.Fe) : feSame_c_p1 a b = SecpCt.Fe.same a b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  simp only [feSame_c_p1, SecpCt.Fe.same]
  split <;> try bv_decide
  split <;> try bv_decide
  split <;> bv_decide

theorem feSame_c_p2_eq (a b : SecpCt.Fe) : feSame_c_p2 a b = SecpCt.Fe.same a b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  simp only [feSame_c_p2, SecpCt.Fe.same]
  split <;> try bv_decide
  split <;> try bv_decide
  split <;> bv_decide

theorem feSame_c_p3_eq (a b : SecpCt.Fe) : feSame_c_p3 a b = SecpCt.Fe.same a b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  simp only [feSame_c_p3, SecpCt.Fe.same]
  split <;> try bv_decide
  split <;> try bv_decide
  split <;> bv_decide

/-! ## Exact syntactic fixed-point convergence across Passes 1, 2, and 3 (`rfl`) -/

theorem feAdd_c_fixedpoint (a b : SecpCt.Fe) :
    feAdd_c_p1 a b = feAdd_c_p2 a b ∧ feAdd_c_p2 a b = feAdd_c_p3 a b :=
  ⟨rfl, rfl⟩

theorem feSub_c_fixedpoint (a b : SecpCt.Fe) :
    feSub_c_p1 a b = feSub_c_p2 a b ∧ feSub_c_p2 a b = feSub_c_p3 a b :=
  ⟨rfl, rfl⟩

theorem feChoose_c_fixedpoint (m : UInt64) (a b : SecpCt.Fe) :
    feChoose_c_p1 m a b = feChoose_c_p2 m a b ∧ feChoose_c_p2 m a b = feChoose_c_p3 m a b :=
  ⟨rfl, rfl⟩

theorem feSame_c_fixedpoint (a b : SecpCt.Fe) :
    feSame_c_p1 a b = feSame_c_p2 a b ∧ feSame_c_p2 a b = feSame_c_p3 a b :=
  ⟨rfl, rfl⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem feMul_c_fixedpoint (a b : SecpCt.Fe) :
    feMul_c_p1 a b = feMul_c_p2 a b ∧ feMul_c_p2 a b = feMul_c_p3 a b :=
  ⟨rfl, rfl⟩

/-! ## `Fe.mul`: Pass 1..3 functional equivalence to `SecpCt.Fe.mul` -/

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6400000 in
theorem feMul_c_p3_eq (a b : SecpCt.Fe) : feMul_c_p3 a b = SecpCt.Fe.mul a b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  apply fe_ext <;>
  · simp only [feMul_c_p3, SecpCt.Fe.mul, SecpCt.Fe.reduce, SecpCt.Fe.canon,
      SecpCt.mulAdd, SecpCt.mulWide, SecpCt.adc, SecpCt.carryOf,
      SecpCt.mask, SecpCt.select, SecpCt.low32, SecpCt.Fe.c]
    bv_normalize

theorem feMul_c_p1_eq (a b : SecpCt.Fe) : feMul_c_p1 a b = SecpCt.Fe.mul a b :=
  (feMul_c_fixedpoint a b).1.trans ((feMul_c_fixedpoint a b).2.trans (feMul_c_p3_eq a b))

theorem feMul_c_p2_eq (a b : SecpCt.Fe) : feMul_c_p2 a b = SecpCt.Fe.mul a b :=
  (feMul_c_fixedpoint a b).2.trans (feMul_c_p3_eq a b)

end SiloAsm.RoundTripC

#print axioms SiloAsm.RoundTripC.feAdd_c_p1_eq
#print axioms SiloAsm.RoundTripC.feAdd_c_p3_eq
#print axioms SiloAsm.RoundTripC.feSub_c_p3_eq
#print axioms SiloAsm.RoundTripC.feChoose_c_p3_eq
#print axioms SiloAsm.RoundTripC.feSame_c_p3_eq
#print axioms SiloAsm.RoundTripC.feMul_c_p3_eq
#print axioms SiloAsm.RoundTripC.feMul_c_fixedpoint
