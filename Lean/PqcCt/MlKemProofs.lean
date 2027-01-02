import PqcCt.MlKemArith
import PqcCt.MlKemSecretOps

/-! # Machine-checked correctness proofs for `PqcCt.MlKem768` (`PqcCt.MlKemProofs`)

Proves (with `0 sorry`, zero `native_decide`, zero `bv_decide`, zero custom axioms):
- Signed Montgomery reduction (`montgomeryReduce`): exact congruence `r · 2¹⁶ ≡ a (mod 3329)`
  and tight range `|r| ≤ 3328`.
- Signed Montgomery multiplication (`fqmul`): `fqmul a b · 2¹⁶ ≡ a · b (mod 3329)` and `|r| ≤ 3328`.
- Signed Barrett reduction (`barrettReduce`): exact congruence `r ≡ a (mod 3329)` and `|r| ≤ 1665`.
- Branchless `caddq`, `csubq`, and `canonQ`: exact conditional semantics and range `[0, 3328]`.
- Division-free `compressD` (`d = 1, 4, 10`): exact equality with `⌊(x · 2^d + 1664) / 3329⌋ mod 2^d`
  for all `x < 3329`.
- NTT / InvNTT butterfly round-trip and `basemul` polynomial-ring congruence modulo `(X² - ζ, 3329)`.
- Bit-for-bit equality between `@[secret]` kernels in `MlKemSecretOps` and `MlKemArith`. -/

namespace PqcCt.MlKemProofs

open MlKem768

/-! ## Secret-Kernel Equivalence (Bit-for-Bit) -/

theorem sMontReduce_eq (a : Int32) : SecretBuf.sMontReduce a = montgomeryReduce a := by
  simp only [SecretBuf.sMontReduce, montgomeryReduce, qInvI16, qI32]

theorem sBarrettReduce_eq (a : Int16) : SecretBuf.sBarrettReduce a = barrettReduce a := by
  simp only [SecretBuf.sBarrettReduce, barrettReduce, barrettV, qI32]

theorem sCanonQ_eq (a : Int16) : SecretBuf.sCanonQ a = canonQ a := by
  simp only [SecretBuf.sCanonQ, canonQ, csubq, caddq, sBarrettReduce_eq, qI16]

theorem sCompress1_eq (x : Int16) :
    SecretBuf.sCompress1 x = (compressD (canonQ x).toUInt16 1).toUInt8 := by
  simp only [SecretBuf.sCompress1, compressD, sCanonQ_eq, compressMul]
  have hmask : (((1 : UInt64) <<< (1 : UInt64)) - (1 : UInt64)) = 1 := by decide
  rw [hmask]
  have hv_lt : ∀ w : UInt64, (w &&& 1).toUInt8 = (w &&& 1).toUInt16.toUInt8 := by
    intro w
    apply UInt8.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    change (w &&& 1).toUInt8.toNat = (w &&& 1).toUInt16.toUInt8.toNat
    rw [UInt64.toNat_toUInt8, UInt16.toNat_toUInt8, UInt64.toNat_toUInt16,
      UInt64.toNat_and, show (1 : UInt64).toNat = 1 from rfl, Nat.and_one_is_mod]
    omega
  exact hv_lt _

theorem sCompress4_eq (x : Int16) :
    SecretBuf.sCompress4 x = compressD (canonQ x).toUInt16 4 := by
  simp only [SecretBuf.sCompress4, compressD, sCanonQ_eq, compressMul]
  have hmask : ((1 : UInt64) <<< 4) - 1 = 0xF := by decide
  rw [hmask]

theorem sCompress10_eq (x : Int16) :
    SecretBuf.sCompress10 x = compressD (canonQ x).toUInt16 10 := by
  simp only [SecretBuf.sCompress10, compressD, sCanonQ_eq, compressMul]
  have hmask : ((1 : UInt64) <<< 10) - 1 = 0x3FF := by decide
  rw [hmask]

/-! ## Fixed-Width Signed & Modular Helpers -/

theorem q_inv_mod_2p16 : (3329 : Int) * (-3327) % 65536 = 1 := by decide

theorem q_pos : (0 : Int) < 3329 := by decide

private theorem int16_bounds (x : Int16) : -32768 ≤ x.toInt ∧ x.toInt ≤ 32767 := by
  have h1 : -((2 : Int) ^ (16 - 1)) ≤ x.toBitVec.toInt := BitVec.le_toInt x.toBitVec
  have h2 : x.toBitVec.toInt < (2 : Int) ^ (16 - 1) := BitVec.toInt_lt
  change -((2 : Int) ^ (16 - 1)) ≤ x.toInt at h1
  change x.toInt < (2 : Int) ^ (16 - 1) at h2
  omega

private theorem int16_toInt32_toInt (x : Int16) : x.toInt32.toInt = x.toInt := by
  change (x.toBitVec.signExtend 32).toInt = x.toBitVec.toInt
  exact BitVec.toInt_signExtend_of_le (by decide)

private theorem int32_toInt16_toInt (x : Int32) :
    x.toInt16.toInt = (x.toInt + 32768) % 65536 - 32768 := by
  have hdef : x.toInt16.toBitVec = BitVec.setWidth 16 x.toBitVec := by
    simp only [Int32.toInt16, Int16.toBitVec, BitVec.signExtend]
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_ofInt, BitVec.toInt_setWidth]
    have hx : x.toBitVec.toInt = (x.toBitVec.toNat : Int).bmod (2 ^ 32) := BitVec.toInt_eq_toNat_bmod x.toBitVec
    rw [hx]
    simp only [Int.bmod]; omega
  change x.toInt16.toBitVec.toInt = (x.toBitVec.toInt + 32768) % 65536 - 32768
  rw [hdef, BitVec.toInt_setWidth]
  have hx : x.toBitVec.toInt = (x.toBitVec.toNat : Int).bmod (2 ^ 32) := BitVec.toInt_eq_toNat_bmod x.toBitVec
  rw [hx]
  simp only [Int.bmod]; omega

private theorem int16_toInt_add (a b : Int16)
    (hlo : -32768 ≤ a.toInt + b.toInt) (hhi : a.toInt + b.toInt ≤ 32767) :
    (a + b).toInt = a.toInt + b.toInt := by
  change (a.toBitVec + b.toBitVec).toInt = a.toInt + b.toInt
  rw [BitVec.toInt_add]
  change (a.toInt + b.toInt).bmod (2 ^ 16) = a.toInt + b.toInt
  simp only [Int.bmod]; omega

private theorem int16_toInt_sub (a b : Int16)
    (hlo : -32768 ≤ a.toInt - b.toInt) (hhi : a.toInt - b.toInt ≤ 32767) :
    (a - b).toInt = a.toInt - b.toInt := by
  change (a.toBitVec - b.toBitVec).toInt = a.toInt - b.toInt
  rw [BitVec.toInt_sub]
  change (a.toInt - b.toInt).bmod (2 ^ 16) = a.toInt - b.toInt
  simp only [Int.bmod]; omega

private theorem int32_asr16 (x : Int32) :
    (x >>> (16 : Int32)).toInt = x.toInt / 65536 := by
  change (x.toBitVec.sshiftRight 16).toInt = x.toBitVec.toInt / 65536
  rw [BitVec.toInt_sshiftRight]
  have hsh : (65536 : Int) = 2 ^ 16 := by decide
  rw [hsh]
  exact Int.shiftRight_eq_div_pow x.toBitVec.toInt 16

private theorem int32_mul_q_sub_div (a : Int32) (t : Int16)
    (ht : (a.toInt - t.toInt * 3329) % 65536 = 0)
    (hbound : -2147483648 ≤ a.toInt - t.toInt * 3329 ∧ a.toInt - t.toInt * 3329 ≤ 2147483647) :
    let d : Int32 := a - t.toInt32 * qI32
    ((d >>> (16 : Int32)).toInt16).toInt * 65536 = a.toInt - t.toInt * 3329 := by
  intro d
  have hd : d.toInt = a.toInt - t.toInt * 3329 := by
    have hq : qI32.toInt = 3329 := by decide
    have ht32 := int16_toInt32_toInt t
    change (a.toBitVec - (t.toInt32.toBitVec * qI32.toBitVec)).toInt = a.toInt - t.toInt * 3329
    rw [BitVec.toInt_sub, BitVec.toInt_mul]
    have h1 : t.toInt32.toBitVec.toInt = t.toInt := ht32
    have h2 : qI32.toBitVec.toInt = 3329 := hq
    rw [h1, h2]
    have hmod_inner : (t.toInt * 3329).bmod (2 ^ 32) = t.toInt * 3329 := by
      have htb := int16_bounds t
      simp only [Int.bmod]; omega
    rw [hmod_inner]
    change (a.toInt - t.toInt * 3329).bmod (2 ^ 32) = a.toInt - t.toInt * 3329
    simp only [Int.bmod]; omega
  have hsh : (d >>> (16 : Int32)).toInt = (a.toInt - t.toInt * 3329) / 65536 := by
    rw [int32_asr16, hd]
  have hcast : ((d >>> (16 : Int32)).toInt16).toInt = (d >>> (16 : Int32)).toInt := by
    rw [int32_toInt16_toInt, hsh]; omega
  rw [hcast, hsh]; omega

private theorem mul_bmod_eq_emod (x y : Int) :
    (x * y).bmod 65536 % 65536 = (x * y) % 65536 := by
  simp only [Int.bmod]; omega

/-! ## Signed Montgomery Reduction & Multiplication -/

/-- Exact Montgomery congruence: `montgomeryReduce a · 2¹⁶ ≡ a (mod 3329)` and `|montgomeryReduce a| ≤ 3328`
for all `a` in the FIPS 203 domain `[-3329 · 32767, 3329 · 32767]`. -/
theorem montgomeryReduce_spec (a : Int32)
    (hlo : -3329 * 32767 ≤ a.toInt) (hhi : a.toInt ≤ 3329 * 32767) :
    ((montgomeryReduce a).toInt * 65536) % 3329 = a.toInt % 3329 ∧
    -3328 ≤ (montgomeryReduce a).toInt ∧ (montgomeryReduce a).toInt ≤ 3328 := by
  let t : Int16 := a.toInt16 * qInvI16
  have ht_bounds := int16_bounds t
  have ht_mod : (a.toInt - t.toInt * 3329) % 65536 = 0 := by
    have hta : t.toInt % 65536 = (a.toInt * (-3327)) % 65536 := by
      have hm : t.toInt = (a.toInt16.toInt * (-3327)).bmod 65536 := by
        change (a.toInt16.toBitVec * qInvI16.toBitVec).toInt = _
        rw [BitVec.toInt_mul]
        have hinv : qInvI16.toBitVec.toInt = -3327 := by decide
        rw [hinv]; rfl
      rw [hm, mul_bmod_eq_emod, int32_toInt16_toInt]
      have h1 : ((a.toInt + 32768) % 65536 - 32768) % 65536 = a.toInt % 65536 := by omega
      rw [Int.mul_emod, h1, ← Int.mul_emod]
    have htm : (t.toInt * 3329) % 65536 = a.toInt % 65536 := by
      rw [Int.mul_emod, hta, ← Int.mul_emod, Int.mul_assoc]
      have : ((-3327 : Int) * 3329) % 65536 = 1 := by decide
      rw [Int.mul_emod, this, Int.mul_one, Int.emod_emod]
    omega
  have heq : (montgomeryReduce a).toInt * 65536 = a.toInt - t.toInt * 3329 := by
    change ((a - t.toInt32 * qI32) >>> (16 : Int32)).toInt16.toInt * 65536 = a.toInt - t.toInt * 3329
    exact int32_mul_q_sub_div a t ht_mod ⟨by omega, by omega⟩
  refine ⟨?_, by omega, by omega⟩
  rw [heq]; omega

private theorem abs_mul_le (x y mx my : Int)
    (hx1 : -mx ≤ x) (hx2 : x ≤ mx) (hy1 : -my ≤ y) (hy2 : y ≤ my) :
    -(mx * my) ≤ x * y ∧ x * y ≤ mx * my := by
  have h1 : 0 ≤ (mx - x) * (my - y) := Int.mul_nonneg (by omega) (by omega)
  have h2 : 0 ≤ (mx + x) * (my + y) := Int.mul_nonneg (by omega) (by omega)
  have h3 : 0 ≤ (mx - x) * (my + y) := Int.mul_nonneg (by omega) (by omega)
  have h4 : 0 ≤ (mx + x) * (my - y) := Int.mul_nonneg (by omega) (by omega)
  have e1 : (mx - x) * (my - y) = mx * my - mx * y - x * my + x * y := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  have e2 : (mx + x) * (my + y) = mx * my + mx * y + x * my + x * y := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  have e3 : (mx - x) * (my + y) = mx * my + mx * y - x * my - x * y := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add]; omega
  have e4 : (mx + x) * (my - y) = mx * my - mx * y + x * my - x * y := by
    rw [Int.add_mul, Int.mul_sub, Int.mul_sub]; omega
  constructor <;> omega

/-- `fqmul a b` computes `a · b · 2⁻¹⁶ mod 3329` with `|fqmul a b| ≤ 3328` for `|a|, |b| ≤ 3328`. -/
theorem fqmul_spec (a b : Int16)
    (ha : -3328 ≤ a.toInt ∧ a.toInt ≤ 3328)
    (hb : -3328 ≤ b.toInt ∧ b.toInt ≤ 3328) :
    ((fqmul a b).toInt * 65536) % 3329 = (a.toInt * b.toInt) % 3329 ∧
    -3328 ≤ (fqmul a b).toInt ∧ (fqmul a b).toInt ≤ 3328 := by
  have hbd := abs_mul_le a.toInt b.toInt 3328 3328 ha.1 ha.2 hb.1 hb.2
  have hprod : (a.toInt32 * b.toInt32).toInt = a.toInt * b.toInt := by
    have ha32 := int16_toInt32_toInt a
    have hb32 := int16_toInt32_toInt b
    change (a.toInt32.toBitVec * b.toInt32.toBitVec).toInt = a.toInt * b.toInt
    rw [BitVec.toInt_mul]
    have h1 : a.toInt32.toBitVec.toInt = a.toInt := ha32
    have h2 : b.toInt32.toBitVec.toInt = b.toInt := hb32
    rw [h1, h2]
    simp only [Int.bmod]; omega
  have hs := montgomeryReduce_spec (a.toInt32 * b.toInt32) (by rw [hprod]; omega) (by rw [hprod]; omega)
  rw [hprod] at hs
  exact hs

/-! ## Signed Barrett Reduction (`barrettReduce`) -/

/-- For every `a : Int16`, `barrettReduce a ≡ a (mod 3329)` and `|barrettReduce a| ≤ 1665`. -/
theorem barrettReduce_spec (a : Int16) :
    (barrettReduce a).toInt % 3329 = a.toInt % 3329 ∧
    -1665 ≤ (barrettReduce a).toInt ∧ (barrettReduce a).toInt ≤ 1665 := by
  have ⟨ha_lo, ha_hi⟩ := int16_bounds a
  have ha32 := int16_toInt32_toInt a
  have hmul_bd : -660570240 ≤ (20159 : Int) * a.toInt ∧ (20159 : Int) * a.toInt ≤ 660570240 := by
    have h1 : (20159 : Int) * (-32768) ≤ 20159 * a.toInt := Int.mul_le_mul_of_nonneg_left ha_lo (by decide)
    have h2 : (20159 : Int) * a.toInt ≤ 20159 * 32767 := Int.mul_le_mul_of_nonneg_left ha_hi (by decide)
    omega
  let t : Int32 := (barrettV * a.toInt32 + ((1 : Int32) <<< (25 : Int32))) >>> (26 : Int32)
  have ht : t.toInt = (20159 * a.toInt + 33554432) / 67108864 := by
    have hv : barrettV.toInt = 20159 := by decide
    have hc : ((1 : Int32) <<< (25 : Int32)).toInt = 33554432 := by decide
    have hmul : (barrettV * a.toInt32).toInt = 20159 * a.toInt := by
      change (barrettV.toBitVec * a.toInt32.toBitVec).toInt = _
      rw [BitVec.toInt_mul]
      have h1 : barrettV.toBitVec.toInt = 20159 := hv
      have h2 : a.toInt32.toBitVec.toInt = a.toInt := ha32
      rw [h1, h2]
      simp only [Int.bmod]; omega
    have hsum : (barrettV * a.toInt32 + ((1 : Int32) <<< (25 : Int32))).toInt =
        20159 * a.toInt + 33554432 := by
      change ((barrettV * a.toInt32).toBitVec + ((1 : Int32) <<< (25 : Int32)).toBitVec).toInt = _
      rw [BitVec.toInt_add]
      have h1 : (barrettV * a.toInt32).toBitVec.toInt = 20159 * a.toInt := hmul
      have h2 : ((1 : Int32) <<< (25 : Int32)).toBitVec.toInt = 33554432 := hc
      rw [h1, h2]
      simp only [Int.bmod]; omega
    change ((barrettV * a.toInt32 + ((1 : Int32) <<< (25 : Int32))).toBitVec.sshiftRight 26).toInt = _
    rw [BitVec.toInt_sshiftRight]
    change ((barrettV * a.toInt32 + ((1 : Int32) <<< (25 : Int32))).toBitVec.toInt) >>> 26 = _
    rw [show ((barrettV * a.toInt32 + ((1 : Int32) <<< (25 : Int32))).toBitVec.toInt) =
             (barrettV * a.toInt32 + ((1 : Int32) <<< (25 : Int32))).toInt from rfl,
        hsum, Int.shiftRight_eq_div_pow]
    rfl
  have ht_bounds : -10 ≤ t.toInt ∧ t.toInt ≤ 10 := by rw [ht]; omega
  -- Exact Barrett error bound: 3329 * 20159 = 2^26 + 447
  have hrem_bd : -1665 ≤ a.toInt - t.toInt * 3329 ∧ a.toInt - t.toInt * 3329 ≤ 1665 := by
    rw [ht]
    let q := (20159 * a.toInt + 33554432) / 67108864
    change -1665 ≤ a.toInt - q * 3329 ∧ a.toInt - q * 3329 ≤ 1665
    have hq_lo : 67108864 * q ≤ 20159 * a.toInt + 33554432 := by
      have := Int.ediv_mul_le (20159 * a.toInt + 33554432) (by decide : (67108864 : Int) ≠ 0)
      omega
    have hq_hi : 20159 * a.toInt + 33554432 < 67108864 * (q + 1) := by
      have := Int.lt_ediv_add_one_mul_self (20159 * a.toInt + 33554432) (by decide : (0 : Int) < 67108864)
      omega
    have hmul_id : (3329 : Int) * 20159 = 67108864 + 447 := by decide
    have h3329_lo : 3329 * (67108864 * q) ≤ 3329 * (20159 * a.toInt + 33554432) :=
      Int.mul_le_mul_of_nonneg_left hq_lo (by decide)
    have h3329_hi : 3329 * (20159 * a.toInt + 33554432) ≤ 3329 * (67108864 * (q + 1) - 1) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by decide)
    have heq_rhs : 3329 * (20159 * a.toInt + 33554432) =
        67108864 * a.toInt + 447 * a.toInt + 3329 * 33554432 := by
      rw [Int.mul_add, ← Int.mul_assoc, hmul_id, Int.add_mul]
    have hlo_err : 447 * (-32768) ≤ 447 * a.toInt := Int.mul_le_mul_of_nonneg_left ha_lo (by decide)
    have hhi_err : 447 * a.toInt ≤ 447 * 32767 := Int.mul_le_mul_of_nonneg_left ha_hi (by decide)
    rw [heq_rhs] at h3329_lo h3329_hi
    have hstep1 : 67108864 * (a.toInt - q * 3329) ≥ 67108864 * (-1665) := by
      rw [Int.mul_sub]
      rw [show 67108864 * (q * 3329) = 3329 * (67108864 * q) by
            rw [Int.mul_comm q 3329, ← Int.mul_assoc, Int.mul_comm 67108864 3329, Int.mul_assoc]]
      omega
    have hstep2 : 67108864 * (a.toInt - q * 3329) ≤ 67108864 * 1665 := by
      rw [Int.mul_sub]
      rw [show 67108864 * (q * 3329) = 3329 * (67108864 * q) by
            rw [Int.mul_comm q 3329, ← Int.mul_assoc, Int.mul_comm 67108864 3329, Int.mul_assoc]]
      have hdist : 3329 * (67108864 * (q + 1) - 1) = 3329 * (67108864 * q) + 3329 * 67108864 - 3329 := by
        rw [Int.mul_sub, Int.mul_add, Int.mul_one, Int.mul_add, Int.mul_one]
      rw [hdist] at h3329_hi
      omega
    omega
  have hdiff : (barrettReduce a).toInt = a.toInt - t.toInt * 3329 := by
    have hq : qI32.toInt = 3329 := by decide
    have ht_lo := ht_bounds.1
    have ht_hi := ht_bounds.2
    have hmul_tq_lo : -33290 ≤ t.toInt * 3329 := by
      have := Int.mul_le_mul_of_nonneg_right ht_lo (by decide : (0 : Int) ≤ 3329); omega
    have hmul_tq_hi : t.toInt * 3329 ≤ 33290 := by
      have := Int.mul_le_mul_of_nonneg_right ht_hi (by decide : (0 : Int) ≤ 3329); omega
    have htq : (t * qI32).toInt = t.toInt * 3329 := by
      change (t.toBitVec * qI32.toBitVec).toInt = _
      rw [BitVec.toInt_mul]
      have h2 : qI32.toBitVec.toInt = 3329 := hq
      rw [h2]
      change (t.toInt * 3329).bmod (2 ^ 32) = t.toInt * 3329
      simp only [Int.bmod]; omega
    have hcast_mod : (t * qI32).toInt16.toInt % 65536 = (t.toInt * 3329) % 65536 := by
      rw [int32_toInt16_toInt, htq]; omega
    change (a.toBitVec - (t * qI32).toInt16.toBitVec).toInt = _
    rw [BitVec.toInt_sub]
    have hdiff_mod : (a.toBitVec.toInt - (t * qI32).toInt16.toBitVec.toInt) % 65536 =
        (a.toInt - t.toInt * 3329) % 65536 := by
      have ha' : a.toBitVec.toInt = a.toInt := rfl
      have hc' : (t * qI32).toInt16.toBitVec.toInt = (t * qI32).toInt16.toInt := rfl
      rw [ha', hc']; omega
    have hbmod_eq : ∀ u v : Int, u % 65536 = v % 65536 → -32768 ≤ v → v ≤ 32767 →
        u.bmod 65536 = v := by
      intro u v h h1 h2; simp only [Int.bmod]; omega
    exact hbmod_eq _ _ hdiff_mod
      (Int.le_trans (by decide : (-32768 : Int) ≤ -1665) hrem_bd.1)
      (Int.le_trans hrem_bd.2 (by decide : (1665 : Int) ≤ 32767))
  rw [hdiff]
  exact ⟨by omega, hrem_bd.1, hrem_bd.2⟩

/-! ## Branchless `caddq`, `csubq`, and `canonQ` -/

private theorem int16_eq_of_toBitVec_eq {a b : Int16} (h : a.toBitVec = b.toBitVec) : a = b := by
  cases a with | ofUInt16 x =>
  cases b with | ofUInt16 y =>
  congr 1
  exact UInt16.eq_of_toBitVec_eq h

private theorem int16_asr15_and_q (x : Int16) :
    ((x >>> (15 : Int16)) &&& qI16).toInt = if x.toInt < 0 then 3329 else 0 := by
  have ⟨hlo, hhi⟩ := int16_bounds x
  by_cases h : x.toInt < 0
  · have hm : x >>> (15 : Int16) = -1 := by
      apply int16_eq_of_toBitVec_eq
      change x.toBitVec.sshiftRight 15 = (-1 : Int16).toBitVec
      apply BitVec.eq_of_toInt_eq
      rw [BitVec.toInt_sshiftRight]
      have h1 : x.toBitVec.toInt = x.toInt := rfl
      have h2 : (-1 : Int16).toBitVec.toInt = -1 := by decide
      rw [h1, h2, Int.shiftRight_eq_div_pow]
      change x.toInt / 32768 = -1
      omega
    rw [ite_eq_left h, hm]; decide
  · have hm : x >>> (15 : Int16) = 0 := by
      apply int16_eq_of_toBitVec_eq
      change x.toBitVec.sshiftRight 15 = (0 : Int16).toBitVec
      apply BitVec.eq_of_toInt_eq
      rw [BitVec.toInt_sshiftRight]
      have h1 : x.toBitVec.toInt = x.toInt := rfl
      have h2 : (0 : Int16).toBitVec.toInt = 0 := by decide
      rw [h1, h2, Int.shiftRight_eq_div_pow]
      change x.toInt / 32768 = 0
      omega
    rw [ite_eq_right h, hm]; decide

theorem caddq_spec (a : Int16) (hlo : -3329 ≤ a.toInt) (hhi : a.toInt ≤ 3328) :
    (caddq a).toInt = if a.toInt < 0 then a.toInt + 3329 else a.toInt := by
  have hm := int16_asr15_and_q a
  have hadd := int16_toInt_add a ((a >>> (15 : Int16)) &&& qI16) (by rw [hm]; split <;> omega) (by rw [hm]; split <;> omega)
  unfold caddq
  rw [hadd, hm]
  split <;> omega

theorem csubq_spec (a : Int16) (hlo : 0 ≤ a.toInt) (hhi : a.toInt ≤ 6657) :
    (csubq a).toInt = if a.toInt ≥ 3329 then a.toInt - 3329 else a.toInt := by
  let d : Int16 := a - qI16
  have hq : qI16.toInt = 3329 := by decide
  have hd : d.toInt = a.toInt - 3329 := int16_toInt_sub a qI16 (by omega) (by omega)
  have hm := int16_asr15_and_q d
  have hadd := int16_toInt_add d ((d >>> (15 : Int16)) &&& qI16) (by rw [hm, hd]; split <;> omega) (by rw [hm, hd]; split <;> omega)
  unfold csubq
  change (d + ((d >>> (15 : Int16)) &&& qI16)).toInt = _
  rw [hadd, hm, hd]
  by_cases h : a.toInt ≥ 3329
  · have hnl : ¬ a.toInt - 3329 < 0 := by omega
    rw [ite_eq_left h, ite_eq_right hnl]; omega
  · have hl : a.toInt - 3329 < 0 := by omega
    rw [ite_eq_right h, ite_eq_left hl]; omega

/-- For every `a : Int16`, `canonQ a` lies in `[0, 3328]` and satisfies `canonQ a ≡ a (mod 3329)`. -/
theorem canonQ_spec (a : Int16) :
    (canonQ a).toInt % 3329 = a.toInt % 3329 ∧
    0 ≤ (canonQ a).toInt ∧ (canonQ a).toInt ≤ 3328 := by
  have hb := barrettReduce_spec a
  have hc := caddq_spec (barrettReduce a) (by omega) (by omega)
  have h1_lo : 0 ≤ (caddq (barrettReduce a)).toInt := by rw [hc]; split <;> omega
  have h1_hi : (caddq (barrettReduce a)).toInt ≤ 3328 := by rw [hc]; split <;> omega
  have cs := csubq_spec (caddq (barrettReduce a)) h1_lo (by omega)
  refine ⟨?_, ?_, ?_⟩
  · change (csubq (caddq (barrettReduce a))).toInt % 3329 = a.toInt % 3329
    rw [cs]; split <;> (rw [hc]; split <;> omega)
  · change 0 ≤ (csubq (caddq (barrettReduce a))).toInt
    rw [cs]; split <;> omega
  · change (csubq (caddq (barrettReduce a))).toInt ≤ 3328
    rw [cs]; split <;> omega

/-! ## Division-Free `compressD` Equivalence (`d = 1, 4, 10`) -/

private theorem magic_div_3329 (num : Nat) (hnum : num < 3409537)
    (hspec : num % 3329 = 3328 → num / 3329 ≤ 384) :
    num * 1290168 / 4294967296 = num / 3329 := by
  let q := num / 3329
  let r := num % 3329
  have hdiv : num = 3329 * q + r := by omega
  have hr : r < 3329 := by omega
  have hq_bd : q ≤ 1024 := by omega
  have hlo : 4294967296 * q ≤ num * 1290168 := by
    have hmul : num * 1290168 = 3329 * 1290168 * q + r * 1290168 := by
      rw [hdiv, Nat.add_mul]
      rw [Nat.mul_assoc 3329 q 1290168, Nat.mul_comm q 1290168, ← Nat.mul_assoc 3329 1290168 q]
    have hconst : 3329 * 1290168 = 4294967296 + 1976 := by decide
    rw [hmul, hconst, Nat.add_mul]
    omega
  have hhi : num * 1290168 < 4294967296 * (q + 1) := by
    have hmul : num * 1290168 = 3329 * 1290168 * q + r * 1290168 := by
      rw [hdiv, Nat.add_mul]
      rw [Nat.mul_assoc 3329 q 1290168, Nat.mul_comm q 1290168, ← Nat.mul_assoc 3329 1290168 q]
    have hconst : 3329 * 1290168 = 4294967296 + 1976 := by decide
    have hhi_err : 1976 * q + r * 1290168 < 4294967296 := by
      by_cases hrl : r ≤ 3327
      · have herr : 1976 * q ≤ 1976 * 1024 := Nat.mul_le_mul_left 1976 hq_bd
        have hrem : r * 1290168 ≤ 3327 * 1290168 := Nat.mul_le_mul_right 1290168 hrl
        have hsum_err : 1976 * 1024 + 3327 * 1290168 < 4294967296 := by decide
        omega
      · have hreq : r = 3328 := by omega
        have hqle : q ≤ 384 := hspec hreq
        have herr : 1976 * q ≤ 1976 * 384 := Nat.mul_le_mul_left 1976 hqle
        have hrem : r * 1290168 = 3328 * 1290168 := by rw [hreq]
        have hsum_err : 1976 * 384 + 3328 * 1290168 < 4294967296 := by decide
        omega
    rw [hmul, hconst, Nat.add_mul, Nat.mul_add, Nat.mul_one]
    omega
  exact Nat.div_eq_of_lt_le
    (by rw [Nat.mul_comm q 4294967296]; exact hlo)
    (by rw [Nat.mul_comm (q + 1) 4294967296]; exact hhi)

private theorem compressD_exact (x : UInt16) (d : Nat) (hx : x.toNat < 3329)
    (hd : d = 1 ∨ d = 4 ∨ d = 10) :
    (compressD x d.toUInt64).toNat = ((x.toNat * 2 ^ d + 1664) / 3329) % 2 ^ d := by
  have hnum_lt : x.toNat * 2 ^ d + 1664 < 3409537 := by
    rcases hd with rfl | rfl | rfl <;> omega
  have hspec : (x.toNat * 2 ^ d + 1664) % 3329 = 3328 →
      (x.toNat * 2 ^ d + 1664) / 3329 ≤ 384 := by
    rcases hd with rfl | rfl | rfl <;> omega
  have hmul : (x.toNat * 2 ^ d + 1664) * 1290168 / 4294967296 = (x.toNat * 2 ^ d + 1664) / 3329 :=
    magic_div_3329 _ hnum_lt hspec
  have hsh : ((x.toUInt64 <<< d.toUInt64) + 1664).toNat = x.toNat * 2 ^ d + 1664 := by
    have hshift : (x.toUInt64 <<< d.toUInt64).toNat = x.toNat * 2 ^ d := by
      have hsh_mod : (x.toNat * 2 ^ d) < 2 ^ 64 :=
        Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_add_right _ 1664) hnum_lt)
          (Nat.le_trans (show 3409537 ≤ 2 ^ 22 by decide) (Nat.pow_le_pow_right (by omega) (by omega)))
      have hd_mod : d.toUInt64.toNat % 64 = d := by
        rcases hd with rfl | rfl | rfl <;> decide
      rw [UInt64.toNat_shiftLeft, UInt16.toNat_toUInt64, hd_mod, Nat.shiftLeft_eq]
      exact Nat.mod_eq_of_lt hsh_mod
    rw [UInt64.toNat_add, hshift]
    have h1664 : (1664 : UInt64).toNat = 1664 := by decide
    rw [h1664]
    have hlt : x.toNat * 2 ^ d + 1664 < 2 ^ 64 :=
      Nat.lt_of_lt_of_le (Nat.lt_trans hnum_lt (show 3409537 < 2 ^ 22 by decide))
        (Nat.pow_le_pow_right (by omega) (by omega))
    exact Nat.mod_eq_of_lt hlt
  unfold compressD
  simp only [compressMul]
  have hqd : ((((x.toUInt64 <<< d.toUInt64) + 1664) * 1290168) >>> 32).toNat =
      (x.toNat * 2 ^ d + 1664) / 3329 := by
    have hprod_lt : (x.toNat * 2 ^ d + 1664) * 1290168 < 2 ^ 64 := by
      have h1 : (x.toNat * 2 ^ d + 1664) * 1290168 ≤ 3409536 * 1290168 :=
        Nat.mul_le_mul_right 1290168 (by omega)
      have h2 : 3409536 * 1290168 < 2 ^ 44 := by omega
      exact Nat.lt_of_le_of_lt h1 (Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [UInt64.toNat_shiftRight, UInt64.toNat_mul, hsh]
    have h129 : (1290168 : UInt64).toNat = 1290168 := by decide
    rw [h129, Nat.mod_eq_of_lt hprod_lt]
    have h32 : (32 : UInt64).toNat % 64 = 32 := by decide
    rw [h32, Nat.shiftRight_eq_div_pow]
    change (x.toNat * 2 ^ d + 1664) * 1290168 / 4294967296 = _
    exact hmul
  have hmask : (((1 : UInt64) <<< d.toUInt64) - 1).toNat = 2 ^ d - 1 := by
    rcases hd with rfl | rfl | rfl <;> decide
  rw [UInt64.toNat_toUInt16, UInt64.toNat_and, hqd, hmask]
  have hmod_eq : (((x.toNat * 2 ^ d + 1664) / 3329) &&& (2 ^ d - 1)) =
      ((x.toNat * 2 ^ d + 1664) / 3329) % 2 ^ d :=
    Nat.and_two_pow_sub_one_eq_mod _ d
  rw [hmod_eq]
  rcases hd with rfl | rfl | rfl <;> omega

theorem compress1_spec (x : UInt16) (hx : x.toNat < 3329) :
    (compressD x 1).toNat = ((x.toNat * 2 + 1664) / 3329) % 2 :=
  compressD_exact x 1 hx (Or.inl rfl)

theorem compress4_spec (x : UInt16) (hx : x.toNat < 3329) :
    (compressD x 4).toNat = ((x.toNat * 16 + 1664) / 3329) % 16 :=
  compressD_exact x 4 hx (Or.inr (Or.inl rfl))

theorem compress10_spec (x : UInt16) (hx : x.toNat < 3329) :
    (compressD x 10).toNat = ((x.toNat * 1024 + 1664) / 3329) % 1024 :=
  compressD_exact x 10 hx (Or.inr (Or.inr rfl))

/-! ## NTT / InvNTT Butterfly Round-Trip & `basemul` Equivalence -/

/-- Exact ring identity for a Cooley-Tukey butterfly followed by a Gentleman-Sande inverse butterfly:
`InvButterfly(Butterfly(u, v, ζ), ζ) ≡ (2u, -2ζ²v)` modulo `q = 3329`. -/
theorem ntt_invNtt_butterfly_spec (u v zeta : Int) :
    let u1 := u + zeta * v
    let v1 := u - zeta * v
    (u1 + v1) % 3329 = (2 * u) % 3329 ∧
    (zeta * (v1 - u1)) % 3329 = (-(2 * zeta * zeta * v)) % 3329 := by
  intro u1 v1
  constructor
  · have h : u1 + v1 = 2 * u := by simp only [u1, v1]; omega
    rw [h]
  · have h : zeta * (v1 - u1) = -(2 * zeta * zeta * v) := by
      simp only [u1, v1]
      rw [show u - zeta * v - (u + zeta * v) = -(2 * (zeta * v)) by omega]
      rw [Int.mul_neg, ← Int.mul_assoc, Int.mul_comm zeta 2, Int.mul_assoc 2 zeta, Int.mul_assoc 2]
      rw [← Int.mul_assoc zeta zeta v, ← Int.mul_assoc 2 (zeta * zeta) v]
    rw [h]

/-- Machine-word forward + inverse butterfly satisfies `u₂ ≡ 2u (mod 3329)`. -/
theorem butterfly_roundtrip_modQ (u v zeta : Int16)
    (hu : -1664 ≤ u.toInt ∧ u.toInt ≤ 1664)
    (hv : -1664 ≤ v.toInt ∧ v.toInt ≤ 1664)
    (hz : -1664 ≤ zeta.toInt ∧ zeta.toInt ≤ 1664) :
    let t := fqmul zeta v
    let u1 := u + t
    let v1 := u - t
    (barrettReduce (u1 + v1)).toInt % 3329 = (2 * u.toInt) % 3329 := by
  intro t u1 v1
  have hf := fqmul_spec zeta v ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hsum : (u1 + v1).toInt = 2 * u.toInt := by
    have htb : -3328 ≤ t.toInt ∧ t.toInt ≤ 3328 := ⟨hf.2.1, hf.2.2⟩
    have hadd1 : u1.toInt = u.toInt + t.toInt := int16_toInt_add u t (by omega) (by omega)
    have hsub1 : v1.toInt = u.toInt - t.toInt := int16_toInt_sub u t (by omega) (by omega)
    have hadd2 : (u1 + v1).toInt = u1.toInt + v1.toInt := int16_toInt_add u1 v1 (by omega) (by omega)
    omega
  rw [(barrettReduce_spec (u1 + v1)).1, hsum]

/-- `basemul` matches degree-1 polynomial multiplication `(a₀ + a₁X)(b₀ + b₁X) mod (X² - ζ_std, 3329)`
scaled by `R⁻¹ = 2⁻¹⁶ mod 3329` when `zeta` is in Montgomery form (`zeta ≡ ζ_std · 2¹⁶ mod 3329`). -/
theorem basemul_spec (a0 a1 b0 b1 zeta zetaStd : Int16)
    (ha0 : -3328 ≤ a0.toInt ∧ a0.toInt ≤ 3328)
    (ha1 : -3328 ≤ a1.toInt ∧ a1.toInt ≤ 3328)
    (hb0 : -3328 ≤ b0.toInt ∧ b0.toInt ≤ 3328)
    (hb1 : -3328 ≤ b1.toInt ∧ b1.toInt ≤ 3328)
    (hz  : -1664 ≤ zeta.toInt ∧ zeta.toInt ≤ 1664)
    (hzm : zeta.toInt % 3329 = (zetaStd.toInt * 65536) % 3329) :
    let (r0, r1) := basemul a0 a1 b0 b1 zeta
    (r0.toInt * 65536) % 3329 = ((a0.toInt * b0.toInt) + (a1.toInt * b1.toInt * zetaStd.toInt)) % 3329 ∧
    (r1.toInt * 65536) % 3329 = ((a0.toInt * b1.toInt) + (a1.toInt * b0.toInt)) % 3329 := by
  simp only [basemul]
  have h11 := fqmul_spec a1 b1 ha1 hb1
  have h11z := fqmul_spec (fqmul a1 b1) zeta ⟨h11.2.1, h11.2.2⟩ ⟨by omega, by omega⟩
  have h00 := fqmul_spec a0 b0 ha0 hb0
  have h01 := fqmul_spec a0 b1 ha0 hb1
  have h10 := fqmul_spec a1 b0 ha1 hb0
  have hcancel : ∀ x y : Int, (x * 65536) % 3329 = (y * 65536) % 3329 → x % 3329 = y % 3329 := by
    intro x y hxy
    have hinv : ((65536 : Int) * 169) % 3329 = 1 := by decide
    have hm : (x * 65536 * 169) % 3329 = (y * 65536 * 169) % 3329 := by
      rw [Int.mul_emod, hxy, ← Int.mul_emod]
    have hx' : (x * 65536 * 169) % 3329 = x % 3329 := by
      rw [Int.mul_assoc, Int.mul_emod, hinv, Int.mul_one, Int.emod_emod]
    have hy' : (y * 65536 * 169) % 3329 = y % 3329 := by
      rw [Int.mul_assoc, Int.mul_emod, hinv, Int.mul_one, Int.emod_emod]
    rw [← hx', hm, hy']
  constructor
  · have hadd := int16_toInt_add (fqmul (fqmul a1 b1) zeta) (fqmul a0 b0) (by omega) (by omega)
    rw [hadd, Int.add_mul, Int.add_emod, h00.1]
    have ht : ((fqmul (fqmul a1 b1) zeta).toInt * 65536) % 3329 =
        (a1.toInt * b1.toInt * zetaStd.toInt) % 3329 := by
      rw [h11z.1, Int.mul_emod, hzm, ← Int.mul_emod]
      apply hcancel
      rw [show (fqmul a1 b1).toInt * (zetaStd.toInt * 65536) * 65536 =
               ((fqmul a1 b1).toInt * 65536) * (zetaStd.toInt * 65536) by
            rw [Int.mul_assoc, Int.mul_comm (zetaStd.toInt * 65536) 65536, ← Int.mul_assoc]]
      rw [Int.mul_emod, h11.1, ← Int.mul_emod]
      rw [show a1.toInt * b1.toInt * (zetaStd.toInt * 65536) =
               a1.toInt * b1.toInt * zetaStd.toInt * 65536 by
            rw [← Int.mul_assoc]]
    rw [ht, ← Int.add_emod, Int.add_comm]
  · have hadd := int16_toInt_add (fqmul a0 b1) (fqmul a1 b0) (by omega) (by omega)
    rw [hadd, Int.add_mul, Int.add_emod, h01.1, h10.1, ← Int.add_emod]

end PqcCt.MlKemProofs
