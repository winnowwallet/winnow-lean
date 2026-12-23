import SecpCt.CurveProofs
import SecpCt.SecretProofs
import SecpCt.SecretLadder

/-! # Multiplying under secret types is `Point.mul` (`SecpCt.SecretLadderProofs`)

`SecretSc.mulAffine_eq`: for a scalar in secret words and any point, what the ladder of
`SecpCt/SecretLadder.lean` reads off is `(Point.mul k p).affine`. Every theorem about `Point.mul`
(`mul_rep`: it is the specification's multiplication) is therefore a theorem about the secret code.

The way there: each step leaves in the cells what the corresponding lines of `Point.double` and `Point.add`
compute (`double_spec`, `add_spec`, `choose_spec`); the loop is `Point.mulFrom` (`run_spec`); the power loop is
`Fe.powerFrom` (`powerFrom_spec`), so the division is `Fe.inv` (`invert_spec`). -/

namespace SecpCt

namespace SecretLadder
open SecretFe

/-- The running point. -/
noncomputable def acc (w : SecretLadder) : Point := ⟨w.x.toFe, w.y.toFe, w.z.toFe⟩
/-- The running point plus the point being multiplied, once `add` has run. -/
noncomputable def sum (w : SecretLadder) : Point := ⟨w.sx.toFe, w.sy.toFe, w.sz.toFe⟩
/-- The point being multiplied. -/
noncomputable def base (w : SecretLadder) : Point := ⟨w.px.toFe, w.py.toFe, w.pz.toFe⟩
/-- The cells no step writes. -/
noncomputable def fixed (w : SecretLadder) : Point × Fe × Fe := (w.base, w.c21.toFe, w.one.toFe)

theorem double1_mk (x y z sx sy sz px py pz c21 one t0 t1 t2 t3 t4 t5 t6 t7 : SecretFe) :
    double1 ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, t5, t6, t7⟩ =
      ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, (mulTo y y t0), (addTo (addTo (addTo (mulTo y y t0) (mulTo y y t0) t1) (addTo (mulTo y y t0) (mulTo y y t0) t1) t2) (addTo (addTo (mulTo y y t0) (mulTo y y t0) t1) (addTo (mulTo y y t0) (mulTo y y t0) t1) t2) (addTo (mulTo y y t0) (mulTo y y t0) t1)), (mulTo y z (addTo (addTo (mulTo y y t0) (mulTo y y t0) t1) (addTo (mulTo y y t0) (mulTo y y t0) t1) t2)), t3, t4, t5, t6, t7⟩ := rfl

theorem double2_mk (x y z sx sy sz px py pz c21 one t0 t1 t2 t3 t4 t5 t6 t7 : SecretFe) :
    double2 ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, t5, t6, t7⟩ =
      ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, (subTo t0 (addTo (addTo (mulTo c21 (mulTo z z t3) t4) (mulTo c21 (mulTo z z t3) t4) (mulTo z z t3)) (mulTo c21 (mulTo z z t3) t4) t5) (addTo (mulTo c21 (mulTo z z t3) t4) (mulTo c21 (mulTo z z t3) t4) (mulTo z z t3))), (mulTo c21 (mulTo z z t3) t4), (addTo (addTo (mulTo c21 (mulTo z z t3) t4) (mulTo c21 (mulTo z z t3) t4) (mulTo z z t3)) (mulTo c21 (mulTo z z t3) t4) t5), t6, t7⟩ := rfl

theorem double3_mk (x y z sx sy sz px py pz c21 one t0 t1 t2 t3 t4 t5 t6 t7 : SecretFe) :
    double3 ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, t5, t6, t7⟩ =
      ⟨(addTo (mulTo t3 (mulTo x y t5) t6) (mulTo t3 (mulTo x y t5) t6) x), y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, (mulTo x y t5), (mulTo t3 (mulTo x y t5) t6), t7⟩ := rfl

theorem double4_mk (x y z sx sy sz px py pz c21 one t0 t1 t2 t3 t4 t5 t6 t7 : SecretFe) :
    double4 ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, t5, t6, t7⟩ =
      ⟨x, (addTo (mulTo t4 t1 (addTo t0 t4 t6)) (mulTo t3 (addTo t0 t4 t6) t0) y), z, sx, sy, sz, px, py, pz, c21, one, (mulTo t3 (addTo t0 t4 t6) t0), t1, t2, t3, t4, t5, (mulTo t4 t1 (addTo t0 t4 t6)), t7⟩ := rfl

theorem double5_mk (x y z sx sy sz px py pz c21 one t0 t1 t2 t3 t4 t5 t6 t7 : SecretFe) :
    double5 ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, t5, t6, t7⟩ =
      ⟨x, y, (mulTo t2 t1 z), sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, t5, t6, t7⟩ := rfl

theorem add1_mk (x y z sx sy sz px py pz c21 one t0 t1 t2 t3 t4 t5 t6 t7 : SecretFe) :
    add1 ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, t5, t6, t7⟩ =
      ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, (mulTo x px t0), (mulTo y py t1), t2, t3, t4, t5, t6, t7⟩ := rfl

theorem add2_mk (x y z sx sy sz px py pz c21 one t0 t1 t2 t3 t4 t5 t6 t7 : SecretFe) :
    add2 ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, t5, t6, t7⟩ =
      ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, (mulTo z pz t2), t3, t4, t5, t6, t7⟩ := rfl

theorem add3_mk (x y z sx sy sz px py pz c21 one t0 t1 t2 t3 t4 t5 t6 t7 : SecretFe) :
    add3 ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, t5, t6, t7⟩ =
      ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, (addTo x y t3), (addTo px py t4), (mulTo (addTo x y t3) (addTo px py t4) t5), t6, t7⟩ := rfl

theorem add4_mk (x y z sx sy sz px py pz c21 one t0 t1 t2 t3 t4 t5 t6 t7 : SecretFe) :
    add4 ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, t5, t6, t7⟩ =
      ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, (addTo t0 t1 t3), (subTo t5 (addTo t0 t1 t3) t4), t5, t6, t7⟩ := rfl

theorem add5_mk (x y z sx sy sz px py pz c21 one t0 t1 t2 t3 t4 t5 t6 t7 : SecretFe) :
    add5 ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, t5, t6, t7⟩ =
      ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, (addTo y z t3), t4, (addTo py pz t5), (mulTo (addTo y z t3) (addTo py pz t5) t6), t7⟩ := rfl

theorem add6_mk (x y z sx sy sz px py pz c21 one t0 t1 t2 t3 t4 t5 t6 t7 : SecretFe) :
    add6 ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, t5, t6, t7⟩ =
      ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, (addTo t1 t2 t3), t4, (subTo t6 (addTo t1 t2 t3) t5), t6, t7⟩ := rfl

theorem add7_mk (x y z sx sy sz px py pz c21 one t0 t1 t2 t3 t4 t5 t6 t7 : SecretFe) :
    add7 ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, t5, t6, t7⟩ =
      ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, (addTo x z t3), t4, t5, (addTo px pz t6), (mulTo (addTo x z t3) (addTo px pz t6) t7)⟩ := rfl

theorem add8_mk (x y z sx sy sz px py pz c21 one t0 t1 t2 t3 t4 t5 t6 t7 : SecretFe) :
    add8 ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, t5, t6, t7⟩ =
      ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, (addTo t0 t2 t3), t4, t5, (subTo t7 (addTo t0 t2 t3) t6), t7⟩ := rfl

theorem add9_mk (x y z sx sy sz px py pz c21 one t0 t1 t2 t3 t4 t5 t6 t7 : SecretFe) :
    add9 ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, t5, t6, t7⟩ =
      ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, (mulTo c21 t6 (mulTo c21 t2 t0)), t1, (addTo t1 (mulTo c21 t2 t0) t2), (subTo t1 (mulTo c21 t2 t0) (addTo t0 t0 t3)), t4, t5, t6, (addTo (addTo t0 t0 t3) t0 t7)⟩ := rfl

theorem add10_mk (x y z sx sy sz px py pz c21 one t0 t1 t2 t3 t4 t5 t6 t7 : SecretFe) :
    add10 ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, t5, t6, t7⟩ =
      ⟨x, y, z, (subTo (mulTo t4 t3 t1) (mulTo t5 t0 t6) sx), sy, sz, px, py, pz, c21, one, t0, (mulTo t4 t3 t1), t2, t3, t4, t5, (mulTo t5 t0 t6), t7⟩ := rfl

theorem add11_mk (x y z sx sy sz px py pz c21 one t0 t1 t2 t3 t4 t5 t6 t7 : SecretFe) :
    add11 ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, t5, t6, t7⟩ =
      ⟨x, y, z, sx, (addTo (mulTo t2 t3 t1) (mulTo t0 t7 t6) sy), sz, px, py, pz, c21, one, t0, (mulTo t2 t3 t1), t2, t3, t4, t5, (mulTo t0 t7 t6), t7⟩ := rfl

theorem add12_mk (x y z sx sy sz px py pz c21 one t0 t1 t2 t3 t4 t5 t6 t7 : SecretFe) :
    add12 ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, t5, t6, t7⟩ =
      ⟨x, y, z, sx, sy, (addTo (mulTo t5 t2 t1) (mulTo t7 t4 t6) sz), px, py, pz, c21, one, t0, (mulTo t5 t2 t1), t2, t3, t4, t5, (mulTo t7 t4 t6), t7⟩ := rfl

theorem powerStart_mk (x y z sx sy sz px py pz c21 one t0 t1 t2 t3 t4 t5 t6 t7 : SecretFe) :
    powerStart ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, t5, t6, t7⟩ =
      ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, (setInPlace one t0), t1, t2, t3, t4, t5, t6, t7⟩ := rfl

theorem powerSquare_mk (x y z sx sy sz px py pz c21 one t0 t1 t2 t3 t4 t5 t6 t7 : SecretFe) :
    powerSquare ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, t5, t6, t7⟩ =
      ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, (mulTo t0 t0 t1), t0, t2, t3, t4, t5, t6, t7⟩ := rfl

theorem powerMultiply_mk (x y z sx sy sz px py pz c21 one t0 t1 t2 t3 t4 t5 t6 t7 : SecretFe) :
    powerMultiply ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, t5, t6, t7⟩ =
      ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, (mulTo t0 z t1), t0, t2, t3, t4, t5, t6, t7⟩ := rfl

theorem affineStep_mk (x y z sx sy sz px py pz c21 one t0 t1 t2 t3 t4 t5 t6 t7 : SecretFe) :
    affineStep ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, t5, t6, t7⟩ =
      ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, (mulTo x t0 t1), (mulTo y t0 t2), t3, t4, t5, t6, t7⟩ := rfl

theorem choose_mk (bit : UInt64) (x y z sx sy sz px py pz c21 one t0 t1 t2 t3 t4 t5 t6 t7 : SecretFe) :
    choose bit ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, t5, t6, t7⟩ =
      ⟨chooseInPlace bit sx x, chooseInPlace bit sy y, chooseInPlace bit sz z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, t5, t6, t7⟩ := rfl

theorem double_spec (w : SecretLadder) (h : w.c21.toFe = Point.b3) :
    (double w).acc = Point.double w.acc ∧ (double w).fixed = w.fixed := by
  obtain ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, t5, t6, t7⟩ := w
  simp only at h
  simp only [double, double1_mk, double2_mk, double3_mk, double4_mk, double5_mk, acc, fixed, base, mulTo_toFe, addTo_toFe,
    subTo_toFe, Point.double, h, and_self]

theorem add_spec (w : SecretLadder) (h : w.c21.toFe = Point.b3) :
    (add w).sum = Point.add w.acc w.base ∧ (add w).acc = w.acc ∧ (add w).fixed = w.fixed := by
  obtain ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, t5, t6, t7⟩ := w
  simp only at h
  simp only [add, add1_mk, add2_mk, add3_mk, add4_mk, add5_mk, add6_mk, add7_mk, add8_mk, add9_mk, add10_mk, add11_mk, add12_mk, acc, sum, fixed, base,
    mulTo_toFe, addTo_toFe, subTo_toFe, Point.add, h, and_self]

theorem choose_spec (bit : UInt64) (hb : bit = 0 ∨ bit = 1) (w : SecretLadder) :
    (choose bit w).acc = Point.choose (mask bit) w.sum w.acc ∧ (choose bit w).fixed = w.fixed := by
  obtain ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, t5, t6, t7⟩ := w
  simp only [choose_mk, acc, sum, fixed, base, chooseInPlace_toFe hb, Point.choose, and_self]


theorem bit_cases (k : Sc) (i : UInt64) : k.bitAt i = 0 ∨ k.bitAt i = 1 := by
  simp only [Sc.bitAt]
  exact and_one_cases _

theorem run_spec (k : SecretSc) (n : Nat) :
    ∀ (i : UInt64), i.toNat = n → ∀ w : SecretLadder, w.c21.toFe = Point.b3 →
      (run k i w).acc = Point.mulFrom k.toSc w.base i w.acc ∧ (run k i w).fixed = w.fixed := by
  induction n with
  | zero =>
    intro i hi w _
    rw [run, Point.mulFrom]
    simp only [counter_zero hi, ↓reduceDIte, and_self]
  | succ n ih =>
    intro i hi w hc
    obtain ⟨pos, hj⟩ := counter_succ hi
    obtain ⟨dAcc, dFixed⟩ := double_spec w hc
    have dc : (double w).c21.toFe = Point.b3 := by rw [← hc]; exact congrArg (·.2.1) dFixed
    obtain ⟨aSum, aAcc, aFixed⟩ := add_spec (double w) dc
    obtain ⟨cAcc, cFixed⟩ := choose_spec (k.bitAt (i - 1)) (bit_cases k.toSc (i - 1)) (add (double w))
    have fixed : (choose (k.bitAt (i - 1)) (add (double w))).fixed = w.fixed := by rw [cFixed, aFixed, dFixed]
    have cc : (choose (k.bitAt (i - 1)) (add (double w))).c21.toFe = Point.b3 := by
      rw [← hc]; exact congrArg (·.2.1) fixed
    have base : (choose (k.bitAt (i - 1)) (add (double w))).base = w.base := congrArg (·.1) fixed
    have dBase : (double w).base = w.base := congrArg (·.1) dFixed
    rw [run, Point.mulFrom]
    simp only [pos, ↓reduceDIte]
    obtain ⟨rAcc, rFixed⟩ := ih (i - 1) hj _ cc
    rw [rAcc, rFixed, fixed, base, cAcc, aSum, aAcc, dAcc, dBase]
    exact ⟨rfl, rfl⟩

theorem and_one_pos (x : UInt64) : (0 < x &&& 1) ↔ (x &&& 1 == 1) = true := by
  rcases and_one_cases x with h | h <;> rw [h] <;> decide

/-- What the power loop keeps and what it computes: the running point, and `t0`. -/
theorem powerFrom_spec (word : UInt64) (n : Nat) :
    ∀ (i : UInt64), i.toNat = n → ∀ w : SecretLadder,
      (powerFrom word i w).t0.toFe = Fe.powerFrom w.z.toFe word i w.t0.toFe ∧
      (powerFrom word i w).acc = w.acc := by
  induction n with
  | zero =>
    intro i hi w
    rw [powerFrom, Fe.powerFrom]
    simp only [counter_zero hi, ↓reduceDIte, and_self]
  | succ n ih =>
    intro i hi w
    obtain ⟨pos, hj⟩ := counter_succ hi
    obtain ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, t5, t6, t7⟩ := w
    rw [powerFrom, Fe.powerFrom]
    simp only [pos, ↓reduceDIte, and_one_pos]
    split
    · obtain ⟨r, a⟩ := ih (i - 1) hj (powerMultiply (powerSquare ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, t5, t6, t7⟩))
      rw [r, a]
      simp only [powerSquare_mk, powerMultiply_mk, acc, mulTo_toFe, Fe.sqr, and_self]
    · obtain ⟨r, a⟩ := ih (i - 1) hj (powerSquare ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, t5, t6, t7⟩)
      rw [r, a]
      simp only [powerSquare_mk, acc, mulTo_toFe, Fe.sqr, and_self]

theorem invert_spec (w : SecretLadder) (h : w.one.toFe = Fe.one) :
    (invert w).t0.toFe = Fe.inv w.z.toFe ∧ (invert w).acc = w.acc := by
  have startT0 : (powerStart w).t0.toFe = Fe.one := by
    obtain ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, t5, t6, t7⟩ := w
    simp only at h
    simp only [powerStart_mk, setInPlace_toFe, h]
  have startAcc : (powerStart w).acc = w.acc := by
    obtain ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, t5, t6, t7⟩ := w
    simp only [powerStart_mk, acc]
  have z (v : SecretLadder) (e : v.acc = w.acc) : v.z.toFe = w.z.toFe := congrArg Point.z e
  obtain ⟨r3, a3⟩ := powerFrom_spec 0xFFFFFFFFFFFFFFFF 64 64 rfl (powerStart w)
  obtain ⟨r2, a2⟩ := powerFrom_spec 0xFFFFFFFFFFFFFFFF 64 64 rfl (powerFrom 0xFFFFFFFFFFFFFFFF 64 (powerStart w))
  obtain ⟨r1, a1⟩ := powerFrom_spec 0xFFFFFFFFFFFFFFFF 64 64 rfl
    (powerFrom 0xFFFFFFFFFFFFFFFF 64 (powerFrom 0xFFFFFFFFFFFFFFFF 64 (powerStart w)))
  obtain ⟨r0, a0⟩ := powerFrom_spec 0xFFFFFFFEFFFFFC2D 64 64 rfl
    (powerFrom 0xFFFFFFFFFFFFFFFF 64 (powerFrom 0xFFFFFFFFFFFFFFFF 64 (powerFrom 0xFFFFFFFFFFFFFFFF 64 (powerStart w))))
  have acc3 := a3.trans startAcc
  have acc2 := a2.trans acc3
  have acc1 := a1.trans acc2
  refine ⟨?_, a0.trans acc1⟩
  rw [invert, r0, r1, r2, r3, z _ acc1, z _ acc2, z _ acc3, z _ startAcc, startT0, Fe.inv, Fe.power]

theorem affineStep_spec (w : SecretLadder) :
    (affineStep w).t1.toFe = Fe.mul w.x.toFe w.t0.toFe ∧ (affineStep w).t2.toFe = Fe.mul w.y.toFe w.t0.toFe ∧
    (affineStep w).z = w.z := by
  obtain ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, t5, t6, t7⟩ := w
  simp only [affineStep_mk, mulTo_toFe, and_self]

theorem revealAffine_eq (w : SecretLadder) : revealAffine w = (w.t1.toFe, w.t2.toFe, Fe.isZero w.z.toFe) := rfl

theorem start_acc (p : Point) : (start p).acc = Point.infinity := rfl
theorem start_base (p : Point) : (start p).base = p := rfl
theorem start_c21 (p : Point) : (start p).c21.toFe = Point.b3 := rfl
theorem start_one (p : Point) : (start p).one.toFe = Fe.one := rfl

end SecretLadder

/-- **Multiplying under secret types is `Point.mul`**, read off as `Point.affine` reads it. -/
theorem SecretSc.mulAffine_eq (k : SecretSc) (p : Point) :
    SecretSc.mulAffine k p = (Point.mul k.toSc p).affine := by
  obtain ⟨rAcc, rFixed⟩ := SecretLadder.run_spec k 256 256 rfl (SecretLadder.start p) (SecretLadder.start_c21 p)
  have one : (SecretLadder.run k 256 (SecretLadder.start p)).one.toFe = Fe.one := by
    rw [← SecretLadder.start_one p]; exact congrArg (·.2.2) rFixed
  obtain ⟨iT0, iAcc⟩ := SecretLadder.invert_spec _ one
  obtain ⟨a1, a2, az⟩ := SecretLadder.affineStep_spec (SecretLadder.invert (SecretLadder.run k 256 (SecretLadder.start p)))
  rw [SecretLadder.start_base, SecretLadder.start_acc] at rAcc
  have rAcc : (SecretLadder.run k 256 (SecretLadder.start p)).acc = Point.mul k.toSc p := rAcc
  have accEq := iAcc.trans rAcc
  have hx : (SecretLadder.invert (SecretLadder.run k 256 (SecretLadder.start p))).x.toFe = (Point.mul k.toSc p).x :=
    congrArg Point.x accEq
  have hy : (SecretLadder.invert (SecretLadder.run k 256 (SecretLadder.start p))).y.toFe = (Point.mul k.toSc p).y :=
    congrArg Point.y accEq
  have hz : (SecretLadder.invert (SecretLadder.run k 256 (SecretLadder.start p))).z.toFe = (Point.mul k.toSc p).z :=
    congrArg Point.z accEq
  have hzRun : (SecretLadder.run k 256 (SecretLadder.start p)).z.toFe = (Point.mul k.toSc p).z :=
    congrArg Point.z rAcc
  rw [SecretSc.mulAffine, SecretLadder.revealAffine_eq, a1, a2, az, iT0, hx, hy, hz, hzRun, Point.affine]

end SecpCt
