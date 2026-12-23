import SecpCt.SignProofs
import SecpCt.Ecdsa

/-! # ECDSA

`Ecdsa.signRaw_eq` and `Ecdsa.sign_eq`: whenever the reference (`Secp.Ecdsa.signWith`, `Secp/Signing.lean`,
over the specification's own `k·G`) gives a signature for a key, a digest and 32 bytes of randomness, the
constant-time code gives the same sixty-four bytes. The reference is the textbook steps on plain numbers and
is not something that runs; the constant-time code is what handles the key; this says it comes to the same
bytes on every input.

It follows the steps in order: the key as a number, the secret number the signature is made with, its
point's x reduced modulo N, the division, the sum, and the choice of the lower half. What is new beside the
BIP 340 proof (`SecpCt/SignProofs.lean`) is the division: `Sc.inv` is shown to be the power N − 2
(`Sc.inv_spec`), which is how the reference writes it too (`Secp.Ecdsa.inverse_eq`), and `Sc.isHigh` is
shown to say whether a number is above N/2 (`Sc.isHigh_spec`).

Primality of both P and N, the curve's abelian group law, and generator order N are proved unconditionally
(`Secp/Proofs/Primes.lean`, `Secp/Proofs/Group.lean`, `SecpCt/CompleteProofs.lean`). Even so, `Ecdsa.signVerified`
puts every signature to `Ecdsa.verify` before letting it out, and what that accepting means is `Ecdsa.verify_sound`
(`SecpCt/KeySpecs.lean`).

Nothing that runs imports this file; `SecpCt/Gate.lean` does. -/

namespace SecpCt
open Secp.Spec (F)
open Secp

/-! ## The scalars ECDSA adds: one, powers, the inverse, the upper half -/

theorem Sc.one_toNat : Sc.one.toNat = 1 := by
  simp only [Sc.one, Sc.toNat, value, show (0 : UInt64).toNat = 0 from rfl, show (1 : UInt64).toNat = 1 from rfl]

/-- What one bit of the exponent does to the running power: square, and multiply if the bit is set. -/
def Sc.powerStep (a : Sc) (word : UInt64) (s : Sc) (i : Nat) : Sc :=
  if word >>> UInt64.ofNat (63 - i) &&& 1 = 1 then (s.mul s).mul a else s.mul s

/-- `Sc.power` as it was written before its loop counted in a machine word. Nothing runs it;
`Sc.power_eq_powerRange` says the loop that runs computes it. -/
def Sc.powerRange (a : Sc) (e0 e1 e2 e3 : UInt64) : Sc := Id.run do
  let mut r := Sc.one
  for word in [e3, e2, e1, e0] do
    for i in [0:64] do
      r := Sc.mul r r
      if (word >>> (63 - i).toUInt64) &&& 1 == 1 then r := Sc.mul r a
  return r

theorem Sc.power_loop (l : List Nat) (a : Sc) (word : UInt64) (r : Sc) :
    (forIn l r (fun i s => if word >>> UInt64.ofNat (63 - i) &&& 1 = 1 then pure (ForInStep.yield ((s.mul s).mul a))
      else pure (ForInStep.yield (s.mul s))) : Id Sc).run = l.foldl (Sc.powerStep a word) r := by
  have body : (fun (i : Nat) (s : Sc) => (if word >>> UInt64.ofNat (63 - i) &&& 1 = 1 then pure (ForInStep.yield ((s.mul s).mul a))
      else pure (ForInStep.yield (s.mul s)) : Id (ForInStep Sc))) = fun i s => pure (ForInStep.yield (Sc.powerStep a word s i)) := by
    funext i s
    simp only [Sc.powerStep]
    split <;> rfl
  rw [body, List.forIn_pure_yield_eq_foldl]
  rfl

theorem Sc.powerRange_fold (a : Sc) (e0 e1 e2 e3 : UInt64) :
    Sc.powerRange a e0 e1 e2 e3 = (List.range' 0 64).foldl (Sc.powerStep a e0) ((List.range' 0 64).foldl (Sc.powerStep a e1)
      ((List.range' 0 64).foldl (Sc.powerStep a e2) ((List.range' 0 64).foldl (Sc.powerStep a e3) Sc.one))) := by
  simp [Sc.powerRange, -List.foldl_cons, Sc.power_loop]

/-- The loop on a machine-word position is the fold over the positions it has left. -/
theorem Sc.powerFrom_fold (a : Sc) (word : UInt64) (n : Nat) (hn : n ≤ 64) :
    ∀ (i : UInt64), i.toNat = n → ∀ r : Sc,
      Sc.powerFrom a word i r = (List.range' (64 - n) n).foldl (Sc.powerStep a word) r := by
  induction n with
  | zero =>
    intro i hi r
    rw [Sc.powerFrom]
    simp only [counter_zero hi, ↓reduceDIte]
    rfl
  | succ n ih =>
    intro i hi r
    obtain ⟨pos, hj⟩ := counter_succ hi
    rw [Sc.powerFrom]
    simp only [pos, ↓reduceDIte]
    rw [ih (by omega) (i - 1) hj, List.range'_succ, List.foldl_cons]
    have shift : i - 1 = (63 - (64 - (n + 1))).toUInt64 := by
      apply UInt64.toNat_inj.mp
      rw [hj]; simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
    rw [show 64 - (n + 1) + 1 = 64 - n by omega, shift]
    simp only [Sc.powerStep, beq_iff_eq, Nat.toUInt64_eq]

theorem Sc.power_fold (a : Sc) (e0 e1 e2 e3 : UInt64) :
    Sc.power a e0 e1 e2 e3 = (List.range' 0 64).foldl (Sc.powerStep a e0) ((List.range' 0 64).foldl (Sc.powerStep a e1)
      ((List.range' 0 64).foldl (Sc.powerStep a e2) ((List.range' 0 64).foldl (Sc.powerStep a e3) Sc.one))) := by
  simp only [Sc.power, Sc.powerFrom_fold a _ 64 (Nat.le_refl _) 64 rfl]

/-- **The loop that runs is the loop that was.** `Sc.power`, counting in a machine word, is `Sc.powerRange`. -/
theorem Sc.power_eq_powerRange (a : Sc) (e0 e1 e2 e3 : UInt64) :
    Sc.power a e0 e1 e2 e3 = Sc.powerRange a e0 e1 e2 e3 := by
  rw [Sc.power_fold, Sc.powerRange_fold]

/-- Along the bits of a word, the running power keeps being `a` to the exponent reached so far. -/
theorem Sc.power_bits (l : List Nat) (a : Sc) (word : UInt64) (r : Sc) (e : Nat) (h : r.toNat = a.toNat ^ e % N) :
    (l.foldl (Sc.powerStep a word) r).toNat = a.toNat ^ (l.foldl (exponentStep word) e) % N := by
  induction l generalizing r e with
  | nil => exact h
  | cons i l ih =>
    rw [List.foldl_cons, List.foldl_cons]
    apply ih
    have squared : (r.mul r).toNat = a.toNat ^ (2 * e) % N := by
      rw [Sc.mul_spec, h, ← Nat.mul_mod, ← Nat.pow_add, Nat.two_mul]
    simp only [Sc.powerStep, exponentStep]
    split
    · rw [Sc.mul_spec, squared, Nat.mod_mul_mod, Nat.pow_succ]
    · exact squared

/-- `power` is `a` to the exponent its four words spell, modulo N. -/
theorem Sc.power_spec (a : Sc) (e0 e1 e2 e3 : UInt64) :
    (Sc.power a e0 e1 e2 e3).toNat = a.toNat ^ ((List.range' 0 64).foldl (exponentStep e0)
      ((List.range' 0 64).foldl (exponentStep e1) ((List.range' 0 64).foldl (exponentStep e2)
        ((List.range' 0 64).foldl (exponentStep e3) 0)))) % N := by
  rw [Sc.power_fold]
  exact Sc.power_bits _ a e0 _ _ (Sc.power_bits _ a e1 _ _ (Sc.power_bits _ a e2 _ _
    (Sc.power_bits _ a e3 _ 0 (by rw [Nat.pow_zero, Sc.one_toNat]; rfl))))

/-- The four words `inv` raises to spell N − 2. -/
theorem Sc.inv_exponent :
    (List.range' 0 64).foldl (exponentStep 0xBFD25E8CD036413F) ((List.range' 0 64).foldl
      (exponentStep 0xBAAEDCE6AF48A03B) ((List.range' 0 64).foldl (exponentStep 0xFFFFFFFFFFFFFFFE)
        ((List.range' 0 64).foldl (exponentStep 0xFFFFFFFFFFFFFFFF) 0))) = N - 2 := by
  decide +kernel

/-- `inv` is `a` to the power N − 2, modulo N. -/
theorem Sc.inv_spec (a : Sc) : (Sc.inv a).toNat = a.toNat ^ (N - 2) % N := by
  rw [Sc.inv, Sc.power_spec, Sc.inv_exponent]

/-- The four words `isHigh` compares with are (N − 1)/2, which is N/2 rounded down. -/
theorem half_words : value Sc.half0 Sc.half1 Sc.half2 Sc.half3 = N / 2 := by decide

/-- The arithmetic of `isHigh`: taking `a` from `h` borrows exactly when `a` is the larger. `d` is what is
left, `b` the borrow. -/
theorem borrow_iff (d a h b : Nat) (e : d + a = h + b * 2 ^ 256) (hb : b ≤ 1) (hd : d < 2 ^ 256) :
    b = if a > h then 1 else 0 := by
  simp only [Nat.reducePow] at *
  by_cases big : a > h <;> simp only [big, ↓reduceIte] <;> omega

/-- `isHigh` is 1 for a scalar above N/2 and 0 for every other. -/
theorem Sc.isHigh_spec (a : Sc) : Sc.isHigh a = if a.toNat > N / 2 then 1 else 0 := by
  obtain ⟨e, hb⟩ := sbb4_spec Sc.half0 Sc.half1 Sc.half2 Sc.half3 a.a0 a.a1 a.a2 a.a3
  have hd := value_lt (sbb Sc.half0 a.a0 0).1 (sbb Sc.half1 a.a1 (sbb Sc.half0 a.a0 0).2).1
    (sbb Sc.half2 a.a2 (sbb Sc.half1 a.a1 (sbb Sc.half0 a.a0 0).2).2).1
    (sbb Sc.half3 a.a3 (sbb Sc.half2 a.a2 (sbb Sc.half1 a.a1 (sbb Sc.half0 a.a0 0).2).2).2).1
  rw [half_words] at e
  have bit := borrow_iff _ _ _ _ e hb hd
  simp only [Sc.isHigh]
  apply UInt64.toNat_inj.mp
  rw [bit]
  by_cases big : a.toNat > N / 2
  · have same : value a.a0 a.a1 a.a2 a.a3 > N / 2 := big
    simp only [big, same, ↓reduceIte]
    rfl
  · have same : ¬ value a.a0 a.a1 a.a2 a.a3 > N / 2 := big
    simp only [big, same, ↓reduceIte]
    rfl

/-! ## The reference's division is the same power -/

/-- The reference's `1/k` is `k` to the power N − 2, modulo N, with N as this library writes it. -/
theorem Ecdsa.reference_inverse (k : Nat) : Secp.Ecdsa.inverse k = k ^ (N - 2) % N := by
  rw [Secp.Ecdsa.inverse_eq, N_eq]

/-! ## The signature -/

/-- The arithmetic of the lower half: for `s` from 1 to N − 1 above N/2, `N − s` is below N. -/
theorem lower_half (s : Nat) (below : s < N) : (N - s) % N = if s = 0 then 0 else N - s := by
  by_cases zero : s = 0
  · simp only [zero, ↓reduceIte, Nat.sub_zero, Nat.mod_self]
  · simp only [zero, ↓reduceIte]
    exact Nat.mod_eq_of_lt (by omega)

/-- **`Ecdsa.signRaw` under secret types is what it was**: ECDSA signing step by step on plain scalars. -/
theorem Ecdsa.signRaw_def (secret digest aux : ByteArray) (hdig : digest.size = 32) :
    SecpCt.Ecdsa.signRaw secret digest aux =
      (let d := Sc.ofBytes secret
       let z := Sc.ofBytes digest
       let t := xor32 d.bytes (Secp.Sha256.tagged "winnow/ecdsa/aux" aux)
       let k := Sc.ofBytes (Secp.Sha256.tagged "winnow/ecdsa/nonce" (t ++ digest))
       let (rx, _, _) := (Point.mulGenerator k).affine
       let r := Sc.reduceOnce rx.a0 rx.a1 rx.a2 rx.a3 0
       let s0 := Sc.mul (Sc.inv k) (Sc.add z (Sc.mul r d))
       let s := Sc.negIf (Sc.isHigh s0) s0
       (r.bytes ++ s.bytes, Sc.isKey secret &&& (k.isZero ^^^ 1) &&& (r.isZero ^^^ 1) &&& (s.isZero ^^^ 1))) := by
  simp only [SecpCt.Ecdsa.signRaw, SecpCt.Ecdsa.signCell, SecretSc.mulAffine_eq, SecretSc.reduce_copy,
    SecretSc.load_isKey, SecretSc.ecdsaNonce_toSc _ _ _ (tagged_size32 _ _) hdig, SecretSc.isZero_eq,
    SecretSc.addInPlace_toSc, SecretSc.mul_steps, SecretSc.inv_toSc, SecretSc.lowSInPlace_toSc,
    SecretSc.reveal_eq, SecretSc.ofSc_toSc]
  rfl

/-- **The signature is the reference's.** Whenever the reference gives an ECDSA signature for the number
thirty-two bytes of secret spell, `signRaw` gives the same `r` and `s`, as bytes, and says they are a
signature. -/
theorem Ecdsa.signRaw_eq (secret digest aux : ByteArray) (size : secret.size = 32) {r s : Nat}
    (h : Secp.Ecdsa.signWith Spec.mulG digest (Secp.fromBE secret) aux = some (r, s)) :
    SecpCt.Ecdsa.signRaw secret digest aux = (Secp.toBE32 r ++ Secp.toBE32 s, 1) := by
  unfold Secp.Ecdsa.signWith at h
  rw [← N_eq] at h
  by_cases hd : Secp.fromBE secret = 0 ∨ Secp.fromBE secret ≥ N
  · simp [hd] at h
  by_cases hs : aux.size ≠ 32 ∨ digest.size ≠ 32
  · simp [hd, hs] at h
  simp only [hd, hs, ↓reduceIte] at h
  have positive : 0 < Secp.fromBE secret := by omega
  have below : Secp.fromBE secret < N := by omega
  have digestSize : digest.size = 32 := by omega
  have secretNumber : (Sc.ofBytes secret).toNat = Secp.fromBE secret := by
    rw [Sc.ofBytes_spec secret size, Nat.mod_eq_of_lt below]
  have key : Sc.isKey secret = 1 := by
    rw [Sc.isKey_spec secret size]
    simp only [positive, below, and_self, ↓reduceIte]
  generalize hk : Secp.Ecdsa.nonce (Secp.fromBE secret) digest aux = k at h
  by_cases hz : k = 0
  · simp [hz] at h
  simp only [hz, ↓reduceIte] at h
  cases hg : Spec.mulG k with
  | none => rw [hg] at h; cases h
  | some q =>
    rw [hg] at h
    cases q with
    | mk rx ry =>
      simp only at h
      generalize hr : rx % N = r0 at h
      by_cases hr0 : r0 = 0
      · simp [hr0] at h
      simp only [hr0, ↓reduceIte] at h
      generalize hs0 : Secp.Ecdsa.inverse k * ((Secp.fromBE digest % N + r0 * Secp.fromBE secret % N) % N) % N
        = s0 at h
      by_cases hs00 : s0 = 0
      · simp [hs00] at h
      simp only [hs00, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [Ecdsa.signRaw_def secret digest aux digestSize]
      -- the key's bytes are winnow's, and so the number the signature is made with
      have dBytes : (Sc.ofBytes secret).bytes = toBE32 (Secp.fromBE secret) := by
        rw [Sc.bytes_spec, secretNumber]
      simp only [dBytes]
      rw [xor32_eq _ _ (toBE32_size _) (tagged_size _ _)]
      have nonce := Sc.ofBytes_spec _ (tagged_size "winnow/ecdsa/nonce"
        (xorBytes (toBE32 (Secp.fromBE secret)) (Sha256.tagged "winnow/ecdsa/aux" aux) ++ digest))
      rw [N_eq] at nonce
      change _ = Secp.Ecdsa.nonce (Secp.fromBE secret) digest aux at nonce
      rw [hk] at nonce
      generalize Sc.ofBytes (Sha256.tagged "winnow/ecdsa/nonce" _) = ks at *
      -- its point's x, modulo N
      obtain ⟨hrx, _⟩ := affine_of_smul ks rx ry (by rw [nonce]; exact hg)
      have rNumber : (Sc.reduceOnce (Point.mulGenerator ks).affine.1.a0 (Point.mulGenerator ks).affine.1.a1
          (Point.mulGenerator ks).affine.1.a2 (Point.mulGenerator ks).affine.1.a3 0).toNat = r0 := by
        rw [reduceOnce_mod]
        show (Point.mulGenerator ks).affine.1.toNat % N = r0
        rw [hrx, hr]
      generalize Sc.reduceOnce (Point.mulGenerator ks).affine.1.a0 (Point.mulGenerator ks).affine.1.a1
          (Point.mulGenerator ks).affine.1.a2 (Point.mulGenerator ks).affine.1.a3 0 = rs at *
      -- the digest, the sum and the division
      have zNumber := Sc.ofBytes_spec digest digestSize
      have zBelow : (Sc.ofBytes digest).toNat < N := by
        rw [zNumber]
        exact Nat.mod_lt _ (by decide)
      generalize Sc.ofBytes digest = zs at *
      generalize Sc.ofBytes secret = ds at *
      have sNumber : (Sc.mul (Sc.inv ks) (Sc.add zs (Sc.mul rs ds))).toNat = s0 := by
        rw [Sc.mul_spec, Sc.inv_spec, Sc.add_spec zs _ zBelow (Sc.mul_lt _ _), Sc.mul_spec, zNumber, rNumber,
          secretNumber, nonce, ← Ecdsa.reference_inverse, hs0]
      have sBelow : (Sc.mul (Sc.inv ks) (Sc.add zs (Sc.mul rs ds))).toNat < N := Sc.mul_lt _ _
      generalize Sc.mul (Sc.inv ks) (Sc.add zs (Sc.mul rs ds)) = ss at *
      -- the lower half
      have chosen : (Sc.negIf (Sc.isHigh ss) ss).toNat = Secp.Ecdsa.lowS s0 := by
        rw [Sc.isHigh_spec, sNumber, Secp.Ecdsa.lowS, ← N_eq]
        by_cases high : s0 > N / 2
        · simp only [high, ↓reduceIte]
          rw [Sc.negIf_one, Sc.neg_spec ss sBelow, sNumber, lower_half s0 (sNumber ▸ sBelow)]
          simp only [hs00, ↓reduceIte]
        · simp only [high, ↓reduceIte]
          rw [Sc.negIf_zero, sNumber]
      have chosenNonzero : Secp.Ecdsa.lowS s0 ≠ 0 := by
        have := sNumber ▸ sBelow
        rw [Secp.Ecdsa.lowS, ← N_eq]
        split <;> omega
      rw [Prod.mk.injEq]
      refine ⟨?_, ?_⟩
      · rw [Sc.bytes_spec, Sc.bytes_spec, rNumber, chosen]
      · rw [key, Sc.isZero_spec, Sc.isZero_spec, Sc.isZero_spec, nonce, rNumber, chosen]
        simp only [hz, hr0, chosenNonzero, ↓reduceIte]
        rfl

/-- **`Ecdsa.sign` returns the reference's signature.** Whenever the reference gives an ECDSA signature for
the number thirty-two bytes of secret spell, `Ecdsa.sign` returns it: `r` then `s`, sixty-four bytes. -/
theorem Ecdsa.sign_eq (secret digest aux : ByteArray) (size : secret.size = 32) {signature : ByteArray}
    (h : (Secp.Ecdsa.signWith Spec.mulG digest (Secp.fromBE secret) aux).map Secp.Ecdsa.encode = some signature) :
    SecpCt.Ecdsa.sign secret digest aux = some signature := by
  cases hr : Secp.Ecdsa.signWith Spec.mulG digest (Secp.fromBE secret) aux with
  | none => rw [hr] at h; cases h
  | some pair =>
    obtain ⟨r, s⟩ := pair
    rw [hr] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    have raw := Ecdsa.signRaw_eq secret digest aux size hr
    have sizes : aux.size = 32 ∧ digest.size = 32 := by
      unfold Secp.Ecdsa.signWith at hr
      by_cases hd : Secp.fromBE secret = 0 ∨ Secp.fromBE secret ≥ Spec.N
      · simp [hd] at hr
      by_cases hs : aux.size ≠ 32 ∨ digest.size ≠ 32
      · simp [hd, hs] at hr
      omega
    simp only [SecpCt.Ecdsa.sign, size, sizes.1, sizes.2, raw]
    rfl

end SecpCt
