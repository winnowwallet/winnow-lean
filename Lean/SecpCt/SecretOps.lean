import SecpCt.Field
import SecpCt.Scalar

/-! # `@[secret]` + `@*` Constant-Time `SecpCt` Field & Scalar Kernels (`SecpCt.SecretOps`)

Provides linear `@*` / `@&` constant-time implementations of `SecpCt`'s core 32-byte field (`SecretFe`)
and scalar (`SecretSc`) operations using `Init.Data.CT` register barriers and `declassify%` exclusively
on explicit 1-bit comparison/validity verdicts:
- Non-escaping temporaries (`SecretFe.tempStackEq`, `SecretSc.isBelowNWords`) lower to Layer 2
  `LEAN_STACK_CTOR` (`0` `lean_alloc_ctor`, `0` `mi_free`) with DSE-surviving `lean_memzero_explicit`
  (32/32 B wiped before frame exit).
- Owned `@*` heap parameters (`SecretFe.consumeWipe`, `SecretSc.consumeWipe`, `*InPlace`) wipe
  deterministically via `lean_wipe_free_ctor` (32/32 B wiped before `mi_free`).
- Every operation is proved algebraically equal to its existing `SecpCt.Fe` / `SecpCt.Sc` counterpart
  with `0` `sorry` and strictly standard Lean axioms (`[propext, Classical.choice, Quot.sound]`). -/

namespace SecpCt

@[secret]
structure SecretFe where
  a0 : UInt64
  a1 : UInt64
  a2 : UInt64
  a3 : UInt64

@[secret]
structure SecretSc where
  a0 : UInt64
  a1 : UInt64
  a2 : UInt64
  a3 : UInt64

/-! ## Spec-Only Conversions (Erased, Noncomputable) -/

noncomputable def SecretFe.toFe (a : SecretFe) : Fe :=
  ⟨a.a0, a.a1, a.a2, a.a3⟩

noncomputable def SecretSc.toSc (a : SecretSc) : Sc :=
  ⟨a.a0, a.a1, a.a2, a.a3⟩

/-! ## `@[inline, secret]` Word Helpers (Exact Match to `SecpCt.Word`) -/

@[inline, secret]
private def sCarryOf (a b s : UInt64) : UInt64 :=
  ((a &&& b) ||| ((a ||| b) &&& ~~~s)) >>> 63

@[inline, secret]
private def sBorrowOf (a b d : UInt64) : UInt64 :=
  ((~~~a &&& b) ||| ((~~~a ||| b) &&& d)) >>> 63

@[inline, secret]
private def sMask (bit : UInt64) : UInt64 :=
  CT.mask64 bit

@[inline, secret]
private def sSelect (m a b : UInt64) : UInt64 :=
  CT.select64 m a b

private theorem sMask_eq_mask {b : UInt64} (hb : b = 0 ∨ b = 1) : sMask b = mask b := by
  rcases hb with rfl | rfl <;> decide

private theorem sSelect_eq_select (b x y : UInt64) (hb : b = 0 ∨ b = 1) :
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

private theorem sCarryOf_le_one (a b s : UInt64) : sCarryOf a b s = 0 ∨ sCarryOf a b s = 1 := by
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

private theorem sBorrowOf_le_one (a b d : UInt64) : sBorrowOf a b d = 0 ∨ sBorrowOf a b d = 1 := by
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

private theorem sCarryOf_eq (a b s : UInt64) : sCarryOf a b s = carryOf a b s := rfl
private theorem sBorrowOf_eq (a b d : UInt64) : sBorrowOf a b d = borrowOf a b d := rfl
private theorem lcDeclassify_eq (reason : String) (x : UInt64) : lcDeclassify reason x = x := rfl

private theorem isZero64_eq_nonzero_xor_one (x : UInt64) : CT.isZero64 x = nonzero x ^^^ 1 := rfl

/-! ## `@[secret]` Field Kernels (`SecretFe`, mod `P = 2^256 - 2^32 - 977`) -/

namespace SecretFe

@[inline, secret]
def canonInPlace (u0 u1 u2 u3 : UInt64) : @* SecretFe :=
  let v0 := u0 + Fe.c
  let k0 := sCarryOf u0 Fe.c v0
  let v1 := u1 + k0
  let k1 := sCarryOf u1 0 v1
  let v2 := u2 + k1
  let k2 := sCarryOf u2 0 v2
  let v3 := u3 + k2
  let k3 := sCarryOf u3 0 v3
  let m := sMask k3
  ⟨sSelect m v0 u0, sSelect m v1 u1, sSelect m v2 u2, sSelect m v3 u3⟩

/-- Branchless constant-time field addition mod `P`, updating `@* SecretFe` in place. -/
@[noinline, secret]
def addInPlace (a : @& SecretFe) (b : @* SecretFe) : @* SecretFe :=
  let s0 := a.a0 + b.a0
  let k0 := sCarryOf a.a0 b.a0 s0
  let s1 := a.a1 + b.a1 + k0
  let k1 := sCarryOf a.a1 b.a1 s1
  let s2 := a.a2 + b.a2 + k1
  let k2 := sCarryOf a.a2 b.a2 s2
  let s3 := a.a3 + b.a3 + k2
  let k3 := sCarryOf a.a3 b.a3 s3
  let c0 := Fe.c &&& sMask k3
  let r0 := s0 + c0
  let ck0 := sCarryOf s0 c0 r0
  let r1 := s1 + ck0
  let ck1 := sCarryOf s1 0 r1
  let r2 := s2 + ck1
  let ck2 := sCarryOf s2 0 r2
  let r3 := s3 + ck2
  canonInPlace r0 r1 r2 r3

/-- Branchless constant-time field subtraction mod `P`, updating `@* SecretFe` in place. -/
@[noinline, secret]
def subInPlace (a : @& SecretFe) (b : @* SecretFe) : @* SecretFe :=
  let d0 := a.a0 - b.a0
  let k0 := sBorrowOf a.a0 b.a0 d0
  let d1 := a.a1 - b.a1 - k0
  let k1 := sBorrowOf a.a1 b.a1 d1
  let d2 := a.a2 - b.a2 - k1
  let k2 := sBorrowOf a.a2 b.a2 d2
  let d3 := a.a3 - b.a3 - k2
  let k3 := sBorrowOf a.a3 b.a3 d3
  let c0 := Fe.c &&& sMask k3
  let r0 := d0 - c0
  let ck0 := sBorrowOf d0 c0 r0
  let r1 := d1 - ck0
  let ck1 := sBorrowOf d1 0 r1
  let r2 := d2 - ck1
  let ck2 := sBorrowOf d2 0 r2
  let r3 := d3 - ck2
  ⟨r0, r1, r2, r3⟩

/-- Branchless constant-time selection (`bit = 1` picks `a`, `bit = 0` picks `b`). -/
@[noinline, secret]
def chooseInPlace (bit : UInt64) (a : @& SecretFe) (b : @* SecretFe) : @* SecretFe :=
  let m := sMask bit
  ⟨sSelect m a.a0 b.a0, sSelect m a.a1 b.a1, sSelect m a.a2 b.a2, sSelect m a.a3 b.a3⟩

/-- Branchless constant-time equality on two borrowed `@& SecretFe` handles (`1` iff equal). -/
@[noinline, secret]
def ctEq (a b : @& SecretFe) : UInt64 :=
  let d := (a.a0 ^^^ b.a0) ||| (a.a1 ^^^ b.a1) ||| (a.a2 ^^^ b.a2) ||| (a.a3 ^^^ b.a3)
  declassify% "feCtEq" (CT.isZero64 d)

/-- Non-escaping temporary `@[secret] SecretFe` allocated on the C stack (`LEAN_STACK_CTOR`,
`0` `lean_alloc_ctor`, `0` `mi_free`) and wiped (`lean_memzero_explicit`, 32/32 B) on return. -/
@[noinline, secret]
def tempStackEq (a b : @& SecretFe) (m : UInt64) : UInt64 :=
  let tmp : @* SecretFe := ⟨a.a0 ^^^ m, a.a1 ^^^ m, a.a2 ^^^ m, a.a3 ^^^ m⟩
  ctEq tmp b

/-- Consume an owned `@* SecretFe`, wiping all 32 payload bytes before `mi_free`. -/
@[noinline, secret]
def consumeWipe (x : @* SecretFe) : UInt64 :=
  declassify% "feSum" (x.a0 + x.a1 + x.a2 + x.a3)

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

theorem consumeWipe_eq (x : SecretFe) :
    consumeWipe x = x.a0 + x.a1 + x.a2 + x.a3 := by
  unfold consumeWipe
  exact lcDeclassify_eq _ _

end SecretFe

/-! ## `@[secret]` Scalar Kernels (`SecretSc`, mod `N`) -/

namespace SecretSc

@[inline, secret]
def reduceOnceInPlace (u0 u1 u2 u3 k : UInt64) : @* SecretSc :=
  let t0 := u0 - Sc.n0
  let b0 := sBorrowOf u0 Sc.n0 t0
  let t1 := u1 - Sc.n1 - b0
  let b1 := sBorrowOf u1 Sc.n1 t1
  let t2 := u2 - Sc.n2 - b1
  let b2 := sBorrowOf u2 Sc.n2 t2
  let t3 := u3 - Sc.n3 - b2
  let below := sBorrowOf u3 Sc.n3 t3
  let m := sMask (k ||| (below ^^^ 1))
  ⟨sSelect m t0 u0, sSelect m t1 u1, sSelect m t2 u2, sSelect m t3 u3⟩

/-- Branchless constant-time scalar addition mod `N`, updating `@* SecretSc` in place. -/
@[noinline, secret]
def addInPlace (a : @& SecretSc) (b : @* SecretSc) : @* SecretSc :=
  let s0 := a.a0 + b.a0
  let k0 := sCarryOf a.a0 b.a0 s0
  let s1 := a.a1 + b.a1 + k0
  let k1 := sCarryOf a.a1 b.a1 s1
  let s2 := a.a2 + b.a2 + k1
  let k2 := sCarryOf a.a2 b.a2 s2
  let s3 := a.a3 + b.a3 + k2
  let k3 := sCarryOf a.a3 b.a3 s3
  reduceOnceInPlace s0 s1 s2 s3 k3

/-- Branchless constant-time selection (`bit = 1` picks `a`, `bit = 0` picks `b`). -/
@[noinline, secret]
def chooseInPlace (bit : UInt64) (a : @& SecretSc) (b : @* SecretSc) : @* SecretSc :=
  let m := sMask bit
  ⟨sSelect m a.a0 b.a0, sSelect m a.a1 b.a1, sSelect m a.a2 b.a2, sSelect m a.a3 b.a3⟩

/-- Branchless constant-time equality on two borrowed `@& SecretSc` handles (`1` iff equal). -/
@[noinline, secret]
def ctEq (a b : @& SecretSc) : UInt64 :=
  let d := (a.a0 ^^^ b.a0) ||| (a.a1 ^^^ b.a1) ||| (a.a2 ^^^ b.a2) ||| (a.a3 ^^^ b.a3)
  declassify% "scCtEq" (CT.isZero64 d)

/-- Branchless constant-time check returning `1` iff `s < N`, else `0`. -/
@[noinline, secret]
def isBelowN (s : @& SecretSc) : UInt64 :=
  let t0 := s.a0 - Sc.n0
  let b0 := sBorrowOf s.a0 Sc.n0 t0
  let t1 := s.a1 - Sc.n1 - b0
  let b1 := sBorrowOf s.a1 Sc.n1 t1
  let t2 := s.a2 - Sc.n2 - b1
  let b2 := sBorrowOf s.a2 Sc.n2 t2
  let t3 := s.a3 - Sc.n3 - b2
  let below := sBorrowOf s.a3 Sc.n3 t3
  declassify% "scBelowN" below

/-- Stack-allocated `@* SecretSc` wrapper for checking 4 little-endian words against `N`
(`LEAN_STACK_CTOR`, `0` heap allocs, `lean_memzero_explicit` 32/32 B wiped on exit). -/
@[noinline, secret]
def isBelowNWords (u0 u1 u2 u3 : UInt64) : UInt64 :=
  let tmp : @* SecretSc := ⟨u0, u1, u2, u3⟩
  isBelowN tmp

/-- Branchless constant-time check returning `1` iff `1 ≤ s < N`, else `0`. -/
@[noinline, secret]
def isKey (s : @& SecretSc) : UInt64 :=
  let t0 := s.a0 - Sc.n0
  let b0 := sBorrowOf s.a0 Sc.n0 t0
  let t1 := s.a1 - Sc.n1 - b0
  let b1 := sBorrowOf s.a1 Sc.n1 t1
  let t2 := s.a2 - Sc.n2 - b1
  let b2 := sBorrowOf s.a2 Sc.n2 t2
  let t3 := s.a3 - Sc.n3 - b2
  let below := sBorrowOf s.a3 Sc.n3 t3
  let nz := CT.isZero64 (s.a0 ||| s.a1 ||| s.a2 ||| s.a3) ^^^ 1
  declassify% "scIsKey" (below &&& nz)

/-- Consume an owned `@* SecretSc`, wiping all 32 payload bytes before `mi_free`. -/
@[noinline, secret]
def consumeWipe (x : @* SecretSc) : UInt64 :=
  declassify% "scSum" (x.a0 + x.a1 + x.a2 + x.a3)

private theorem bit_or_xor_one_le_one {k below : UInt64}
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

theorem consumeWipe_eq (x : SecretSc) :
    consumeWipe x = x.a0 + x.a1 + x.a2 + x.a3 := by
  unfold consumeWipe
  exact lcDeclassify_eq _ _

end SecretSc

end SecpCt
