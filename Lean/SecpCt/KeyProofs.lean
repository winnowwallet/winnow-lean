import SecpCt.CurveProofs
import SecpCt.BytesProofs
import SecpCt.SecretLadderProofs
import SecpCt.NonceProofs
import SecpCt.Schnorr

/-! # The public key, from bytes to bytes

What the pieces add up to: for thirty-two bytes of secret, the two byte strings `publicRaw` returns are the
x and the y of `d · G` in winnow's specification, written the way winnow writes numbers, where `d` is the
number the secret's bytes spell (`publicRaw_spec`). And the bit it returns beside them says whether those
bytes are a key at all: a number from 1 to N − 1 (`Sc.isKey_spec`).

The one assumption is that of `SecpCt/CurveProofs.lean`: that P is prime, as Fermat's little theorem for P.
The theorem is about a secret whose multiple of the generator
is a point and not the point at infinity, which is every key, though that last step (no number from 1 to
N − 1 times G is the point at infinity) is a fact about the curve's order and is not proved here.

Signing is in `SecpCt/SignProofs.lean`. -/

namespace SecpCt
open Secp.Spec (F)
open Secp

/-- A valid element's number is its value in the specification's field. -/
theorem Fe.toNat_of_toF {a : Fe} {x : F} (valid : a.Valid) (h : a.toF = x) : a.toNat = x.val := by
  rw [← h, Fe.toF_val, Nat.mod_eq_of_lt valid]

/-- `isKey` says whether thirty-two bytes are a secret key as they stand: a number from 1 to N − 1. -/
theorem Sc.isKey_spec (b : ByteArray) (h : b.size = 32) :
    Sc.isKey b = if 0 < Secp.fromBE b ∧ Secp.fromBE b < N then 1 else 0 := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21,
    b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, rfl⟩ := bytes32 b h
  rw [fromBE_words]
  simp only [Sc.isKey]
  generalize wordAt _ 24 = u0
  generalize wordAt _ 16 = u1
  generalize wordAt _ 8 = u2
  generalize wordAt _ 0 = u3
  have below := lessN_below u0 u1 u2 u3
  obtain ⟨_, bit⟩ := lessN_spec u0 u1 u2 u3
  have zero := words_zero u0 u1 u2 u3
  rw [nonzero_spec]
  generalize (Sc.lessN u0 u1 u2 u3).2 = flag at *
  generalize value u0 u1 u2 u3 = v at *
  by_cases hz : u0 ||| u1 ||| u2 ||| u3 = 0
  · have : v = 0 := zero.mp hz
    simp only [hz, this, ↓reduceIte, Nat.lt_irrefl, false_and]
    rcases SecpCt.bit_cases flag bit with rfl | rfl <;> rfl
  · have pos : 0 < v := Nat.pos_of_ne_zero (fun e => hz (zero.mpr e))
    simp only [hz, pos, true_and, ↓reduceIte]
    by_cases lt : v < N
    · simp only [lt, ↓reduceIte] at below ⊢
      rcases SecpCt.bit_cases flag bit with rfl | rfl
      · exact absurd below (by decide)
      · rfl
    · simp only [lt, ↓reduceIte] at below ⊢
      rcases SecpCt.bit_cases flag bit with rfl | rfl
      · rfl
      · exact absurd below (by decide)

/-- **`publicRaw` under secret types is what it was**: the coordinates of `(Sc.ofBytes secret) · G` by the plain
ladder, and `Sc.isKey`. Reading the bytes into a secret cell, testing and reducing there, the secret ladder and
the reveal at its end add nothing and lose nothing. -/
theorem publicRaw_def (secret : ByteArray) :
    publicRaw secret =
      (let (x, y, _) := (Point.mulGenerator (Sc.ofBytes secret)).affine
       (x.bytes, y.bytes, Sc.isKey secret)) := by
  simp only [publicRaw, SecretSc.mulAffine_eq, SecretSc.load_reduce, SecretSc.load_isKey]
  rfl

theorem Fe.isOdd_bit (a : Fe) : a.isOdd = 0 ∨ a.isOdd = 1 := by
  have spec := Fe.isOdd_spec a
  rcases Nat.mod_two_eq_zero_or_one a.toNat with h | h
  · exact Or.inl (UInt64.toNat_inj.mp (by rw [spec, h]; rfl))
  · exact Or.inr (UInt64.toNat_inj.mp (by rw [spec, h]; rfl))

/-- A cell's words copied into a cell of their own and reduced there: the words, reduced. -/
theorem SecretSc.reduce_copy (raw out : SecretSc) :
    (SecretSc.reduceInPlace (SecretSc.chooseInPlace 1 raw out)).toSc = Sc.reduceOnce raw.a0 raw.a1 raw.a2 raw.a3 0 := by
  have copy := SecretSc.chooseInPlace_toSc (Or.inr rfl) raw out
  rw [Sc.choose_one] at copy
  rw [SecretSc.reduceInPlace_toSc]
  generalize SecretSc.chooseInPlace 1 raw out = x at copy ⊢
  cases x
  cases raw
  simp only [SecretSc.toSc, Sc.mk.injEq] at copy
  obtain ⟨rfl, rfl, rfl, rfl⟩ := copy
  rfl

/-- **`signRawKeyed` under secret types is what it was**: BIP 340's default signing step by step on plain
scalars, with the plain ladder and the plain hash. Keeping the key and the number the signature is made with
in secret cells, hashing on a cell and multiplying in three steps add nothing and lose nothing. Every theorem
about signing is stated on the right-hand side. -/
theorem signRawKeyed_def (secret message aux : ByteArray) :
    signRawKeyed secret message aux =
      (let d0 := Sc.ofBytes secret
       let (px, py, _) := (Point.mulGenerator d0).affine
       let d := Sc.negIf py.isOdd d0
       let pxBytes := px.bytes
       let t := xor32 d.bytes (Secp.Sha256.tagged "BIP0340/aux" aux)
       let k0 := Sc.ofBytes (Secp.Sha256.tagged "BIP0340/nonce" (t ++ pxBytes ++ message))
       let (rx, ry, _) := (Point.mulGenerator k0).affine
       let k := Sc.negIf ry.isOdd k0
       let rxBytes := rx.bytes
       let e := Sc.ofBytes (Secp.Sha256.tagged "BIP0340/challenge" (rxBytes ++ pxBytes ++ message))
       (rxBytes ++ (Sc.add k (Sc.mul e d)).bytes, pxBytes, Sc.isKey secret &&& (k0.isZero ^^^ 1))) := by
  simp only [signRawKeyed, signCellKeyed, SecretSc.mulAffine_eq, SecretSc.reduce_copy, SecretSc.load_isKey,
    SecretSc.negIfInPlace_toSc (Fe.isOdd_bit _), SecretSc.nonce_toSc _ _ _ _ (tagged_size32 _ _) (Fe.bytes_size32 _),
    SecretSc.isZero_eq, SecretSc.addInPlace_toSc, SecretSc.mul_steps, SecretSc.reveal_eq, SecretSc.ofSc_toSc]
  rfl

/-- The public key's two coordinates as `publicRaw` returns them are those of `d · G`, written as winnow
writes numbers, for `d` the number the secret's bytes spell (taken modulo N, which changes nothing for a
key). -/
theorem publicRaw_spec (secret : ByteArray) (h : secret.size = 32) {x y : F}
    (point : Spec.smul (Secp.fromBE secret % N) Spec.G = .pt x y) :
    publicRaw secret = (Secp.toBE32 x.val, Secp.toBE32 y.val, Sc.isKey secret) := by
  have rep := mulGenerator_rep (Sc.ofBytes secret)
  rw [Sc.ofBytes_spec secret h, point] at rep
  obtain ⟨hx, hy, _, vx, vy⟩ := affine_point rep
  simp only [publicRaw_def, Fe.bytes_spec, Fe.toNat_of_toF vx hx, Fe.toNat_of_toF vy hy]

end SecpCt
