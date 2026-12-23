import SecpCt.SecretShaProofs
import SecpCt.SecretProofs
import SecpCt.SecretNonce
import SecpCt.Schnorr

/-! # The secret number of a signature, hashed on a cell, is BIP 340's (`SecpCt.NonceProofs`)

`SecretSc.nonce_toSc`: what `SecretSc.nonce` (`SecpCt/SecretNonce.lean`) leaves in its cell is
`Sc.ofBytes (Sha256.tagged "BIP0340/nonce" (xor32 d.bytes aux ‖ px ‖ message))`, the line of BIP 340 it stands
for, for every key, every 32 bytes of each of the other two and every message.

The reference hashes bytes: it pads the whole message, cuts it into blocks and compresses each. The cell
never sees the message as a whole, and never holds the key as bytes. So the proof goes by way of four facts
about the reference, and three about the cell.

About `Secp.Sha256`:
  - what padding appends depends only on the length (`pad_eq`: `pad m = m ++ padTail m.size`). `pad` is a
    `while` loop, which a proof cannot compute through; this is proved by unfolding the loop one turn at a
    time (`while_eq`, by `Lean.Loop.forIn_eq_of_monadTail`) and induction on the zero bytes still to come;
  - a hash is a chain of compressions, one for each 64 bytes of the padded message (`hash_eq_chain`);
  - compressing a block reads only its 64 bytes (`compress_congr`), so the first blocks of a message can be
    taken off (`hash_two_blocks`);
  - the bytes of a scalar are its four words, and a word of two byte strings exclusive-or'd is the
    exclusive-or of their words (`Sc.bytes_word0`…, `wordAt_xor`).

About the cell:
  - the block with the key in it, compressed on the cell, is that block compressed (`compress_keyBlock`);
  - blocks that are not secret, taken in one after another, are the reference's chain (`absorb_chain`);
  - the chaining value read off as a scalar is `Sc.ofBytes` of the digest (`digestInPlace_toSc`).

Four small facts about bytes in words (`be32_xor`, `be32_hi`, `be32_lo`, `be64_words`) are proved one bit at
a time: each side is a word, the words are compared at each of their 32 or 64 positions, and at a given
position both come to the same bit of the same byte. Where a size or a byte of a concrete array is needed
(`Sc.bytes_size32`, the bytes of `Sc.bytes`), the kernel computes it (`kernel_rfl`). -/

namespace SecpCt

/-! ## Bytes and words -/

set_option maxRecDepth 100000 in
theorem be32_xor (a0 a1 a2 a3 b0 b1 b2 b3 : UInt8) :
    (a0 ^^^ b0).toUInt32 <<< 24 ||| (a1 ^^^ b1).toUInt32 <<< 16 ||| (a2 ^^^ b2).toUInt32 <<< 8 ||| (a3 ^^^ b3).toUInt32 =
    (a0.toUInt32 <<< 24 ||| a1.toUInt32 <<< 16 ||| a2.toUInt32 <<< 8 ||| a3.toUInt32) ^^^
    (b0.toUInt32 <<< 24 ||| b1.toUInt32 <<< 16 ||| b2.toUInt32 <<< 8 ||| b3.toUInt32) := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [-UInt64.toUInt32_toUInt8, -UInt64.toUInt64_toUInt8, -UInt32.toUInt32_toUInt8, -UInt32.toUInt64_toUInt8]

set_option maxRecDepth 100000 in
theorem be32_hi (x : UInt64) :
    (x >>> 56).toUInt8.toUInt32 <<< 24 ||| (x >>> 48).toUInt8.toUInt32 <<< 16 ||| (x >>> 40).toUInt8.toUInt32 <<< 8 |||
      (x >>> 32).toUInt8.toUInt32 = (x >>> 32).toUInt32 := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [-UInt64.toUInt32_toUInt8, -UInt64.toUInt64_toUInt8, -UInt32.toUInt32_toUInt8, -UInt32.toUInt64_toUInt8]

set_option maxRecDepth 100000 in
theorem be32_lo (x : UInt64) :
    (x >>> 24).toUInt8.toUInt32 <<< 24 ||| (x >>> 16).toUInt8.toUInt32 <<< 16 ||| (x >>> 8).toUInt8.toUInt32 <<< 8 |||
      x.toUInt8.toUInt32 = x.toUInt32 := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [-UInt64.toUInt32_toUInt8, -UInt64.toUInt64_toUInt8, -UInt32.toUInt32_toUInt8, -UInt32.toUInt64_toUInt8]

set_option maxRecDepth 100000 in
theorem be64_words (a b : UInt32) :
    (a >>> 24).toUInt8.toUInt64 <<< 56 ||| (a >>> 16).toUInt8.toUInt64 <<< 48 ||| (a >>> 8).toUInt8.toUInt64 <<< 40 |||
      a.toUInt8.toUInt64 <<< 32 ||| (b >>> 24).toUInt8.toUInt64 <<< 24 ||| (b >>> 16).toUInt8.toUInt64 <<< 16 |||
      (b >>> 8).toUInt8.toUInt64 <<< 8 ||| b.toUInt8.toUInt64 = a.toUInt64 <<< 32 ||| b.toUInt64 := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [-UInt64.toUInt32_toUInt8, -UInt64.toUInt64_toUInt8, -UInt32.toUInt32_toUInt8, -UInt32.toUInt64_toUInt8]

set_option maxRecDepth 100000 in
theorem be64_bytes (x : UInt64) :
    (x >>> 56).toUInt8.toUInt64 <<< 56 ||| (x >>> 48).toUInt8.toUInt64 <<< 48 ||| (x >>> 40).toUInt8.toUInt64 <<< 40 |||
      (x >>> 32).toUInt8.toUInt64 <<< 32 ||| (x >>> 24).toUInt8.toUInt64 <<< 24 ||| (x >>> 16).toUInt8.toUInt64 <<< 16 |||
      (x >>> 8).toUInt8.toUInt64 <<< 8 ||| x.toUInt8.toUInt64 = x := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [-UInt64.toUInt32_toUInt8, -UInt64.toUInt64_toUInt8, -UInt32.toUInt32_toUInt8, -UInt32.toUInt64_toUInt8]

namespace Sha256
open Secp.Sha256 (State compress pad H0 tagged)

/-! ## What padding appends -/

theorem while_eq (z : Nat) : ∀ (b : ByteArray), (∀ j, j < z → (b.size + j) % 64 ≠ 56) → (b.size + z) % 64 = 56 →
    (forIn (m := Id) Lean.Loop.mk b fun (_ : Unit) (b : ByteArray) =>
      if (b.size % 64 != 56) = true then pure (ForInStep.yield (b.push 0)) else pure (ForInStep.done b))
      = pure (pushZeros z b) := by
  induction z with
  | zero =>
    intro b _ h
    show Lean.Loop.forIn _ _ _ = _
    rw [Lean.Loop.forIn_eq_of_monadTail]
    have : (b.size % 64 != 56) = false := by simp at h; simp [h]
    simp [this, pushZeros]
  | succ z ih =>
    intro b hne h
    show Lean.Loop.forIn _ _ _ = _
    rw [Lean.Loop.forIn_eq_of_monadTail]
    have h0 := hne 0 (by omega)
    have : (b.size % 64 != 56) = true := by simp at h0; simp [h0]
    simp only [this, ↓reduceIte, pure_bind, pushZeros]
    apply ih
    · intro j hj; have := hne (j + 1) (by omega); rw [ByteArray.size_push]; rw [show b.size + 1 + j = b.size + (j + 1) by omega]; exact this
    · rw [ByteArray.size_push, show b.size + 1 + z = b.size + (z + 1) by omega]; exact h

theorem push_append (a b : ByteArray) (x : UInt8) : (a ++ b).push x = a ++ b.push x := by
  rw [← ByteArray.append_toByteArray_singleton, ← ByteArray.append_toByteArray_singleton, ByteArray.append_assoc]

theorem pushZeros_append (n : Nat) : ∀ (a b : ByteArray), pushZeros n (a ++ b) = a ++ pushZeros n b := by
  induction n with
  | zero => intro a b; rfl
  | succ n ih => intro a b; simp only [pushZeros]; rw [push_append, ih]

theorem pushZeros_size (n : Nat) : ∀ (b : ByteArray), (pushZeros n b).size = b.size + n := by
  induction n with
  | zero => intro b; rfl
  | succ n ih => intro b; simp only [pushZeros]; rw [ih, ByteArray.size_push]; omega

theorem pad_eq (m : ByteArray) : pad m = m ++ padTail m.size := by
  unfold pad
  simp only [Id.run]
  rw [while_eq ((119 - m.size % 64) % 64)]
  · have e : m.push 128 = m ++ ByteArray.empty.push 128 := by
      rw [← ByteArray.append_toByteArray_singleton, ← ByteArray.append_toByteArray_singleton, ByteArray.empty_append]
    simp [List.range', padTail, e, pushZeros_append, push_append]
    rfl
  · intro j hj; rw [ByteArray.size_push]; omega
  · rw [ByteArray.size_push]; omega

theorem padTail_size (len : Nat) : (padTail len).size = (119 - len % 64) % 64 + 9 := by
  simp [padTail, pushZeros_size, ByteArray.size_push]
  omega

/-! ## A hash as a chain of blocks -/

/-- The chaining value after `n` blocks of `p` from `off` on. -/
def chain (h : State) (p : ByteArray) (off : Nat) : Nat → State
  | 0 => h
  | n + 1 => chain (compress h p off) p (off + 64) n

theorem foldl_chain (p : ByteArray) (n : Nat) : ∀ (h : State) (s : Nat),
    List.foldl (fun b a => compress b p (64 * a)) h (List.range' s n) = chain h p (64 * s) n := by
  induction n with
  | zero => intro h s; rfl
  | succ n ih => intro h s; rw [List.range'_succ, List.foldl_cons, ih]; rfl

theorem hash_eq_chain (msg : ByteArray) :
    Secp.Sha256.hash msg = (chain H0 (pad msg) 0 ((pad msg).size / 64)).toBytes := by
  unfold Secp.Sha256.hash
  simp only [Id.run]
  simp
  rw [foldl_chain]
  rfl

theorem wordAt_congr {p q : ByteArray} {off off' : Nat} (hp : off + 64 ≤ p.size) (hq : off' + 64 ≤ q.size)
    (same : ∀ j (hj : j < 64), p[off + j]'(by omega) = q[off' + j]'(by omega)) (t : Nat) (ht : t < 16) :
    wordAt p off t hp ht = wordAt q off' t hq ht := by
  unfold wordAt
  have a : p[off + 4 * t]'(by omega) = q[off' + 4 * t]'(by omega) := same (4 * t) (by omega)
  have b : p[off + 4 * t + 1]'(by omega) = q[off' + 4 * t + 1]'(by omega) := same (4 * t + 1) (by omega)
  have c : p[off + 4 * t + 2]'(by omega) = q[off' + 4 * t + 2]'(by omega) := same (4 * t + 2) (by omega)
  have d : p[off + 4 * t + 3]'(by omega) = q[off' + 4 * t + 3]'(by omega) := same (4 * t + 3) (by omega)
  rw [a, b, c, d]

theorem compress_congr {p q : ByteArray} {off off' : Nat} (h : State) (hp : off + 64 ≤ p.size) (hq : off' + 64 ≤ q.size)
    (same : ∀ j (hj : j < 64), p[off + j]'(by omega) = q[off' + j]'(by omega)) :
    compress h p off = compress h q off' := by
  rw [compress_eq_words h p off hp, compress_eq_words h q off' hq]
  simp only [wordAt_congr hp hq same]

theorem compress_append_left (h : State) (a b : ByteArray) (off : Nat) (ha : off + 64 ≤ a.size) :
    compress h (a ++ b) off = compress h a off := by
  apply compress_congr h (by rw [ByteArray.size_append]; omega) ha
  intro j hj
  exact ByteArray.getElem_append_left (by omega)

theorem compress_append_right (h : State) (a b : ByteArray) (off : Nat) (hb : off + 64 ≤ b.size) :
    compress h (a ++ b) (a.size + off) = compress h b off := by
  apply compress_congr h (by rw [ByteArray.size_append]; omega) hb
  intro j hj
  rw [ByteArray.getElem_append_right (by omega)]
  congr 1
  omega

theorem chain_append_right (a b : ByteArray) (n : Nat) : ∀ (h : State) (off : Nat), off + 64 * n ≤ b.size →
    chain h (a ++ b) (a.size + off) n = chain h b off n := by
  induction n with
  | zero => intro h off _; rfl
  | succ n ih =>
    intro h off le
    simp only [chain]
    rw [compress_append_right h a b off (by omega), Nat.add_assoc, ih _ _ (by omega)]

/-- A message that begins with two whole blocks: its hash is the chain over the rest and the padding, from
the chaining value after those two. -/
theorem hash_two_blocks (b0 b1 m : ByteArray) (h0 : b0.size = 64) (h1 : b1.size = 64) :
    Secp.Sha256.hash (b0 ++ b1 ++ m) =
      (chain (compress (compress H0 b0 0) b1 0) (m ++ padTail (128 + m.size)) 0
        ((m ++ padTail (128 + m.size)).size / 64)).toBytes := by
  have size : (b0 ++ b1 ++ m).size = 128 + m.size := by simp only [ByteArray.size_append, h0, h1]
  have tsize : (m ++ padTail (128 + m.size)).size % 64 = 0 := by
    rw [ByteArray.size_append, padTail_size]; omega
  rw [hash_eq_chain, pad_eq, size, ByteArray.append_assoc (a := b0 ++ b1)]
  generalize m ++ padTail (128 + m.size) = rest at tsize ⊢
  have count : (b0 ++ b1 ++ rest).size / 64 = rest.size / 64 + 2 := by
    simp only [ByteArray.size_append, h0, h1]; omega
  rw [count]
  simp only [chain]
  have first : compress H0 (b0 ++ b1 ++ rest) 0 = compress H0 b0 0 := by
    rw [compress_append_left _ _ _ _ (by rw [ByteArray.size_append]; omega), compress_append_left _ _ _ _ (by omega)]
  have second : ∀ h, compress h (b0 ++ b1 ++ rest) (0 + 64) = compress h b1 0 := by
    intro h
    rw [compress_append_left _ _ _ _ (by rw [ByteArray.size_append]; omega)]
    have := compress_append_right h b0 b1 0 (by omega)
    rw [h0] at this
    exact this
  rw [first, second]
  have := chain_append_right (b0 ++ b1) rest (rest.size / 64) (compress (compress H0 b0 0) b1 0) 0 (by omega)
  rw [ByteArray.size_append, h0, h1] at this
  exact congrArg State.toBytes this

end Sha256

/-! ## The block that holds the key, and the digest as a scalar -/

theorem Sc.bytes_size32 (d : Sc) : d.bytes.size = 32 := by cases d; kernel_rfl

theorem Fe.bytes_size32 (a : Fe) : a.bytes.size = 32 := by cases a; kernel_rfl

/-- A key written out as bytes and read back into a cell is the cell it was. -/
theorem SecretSc.load_bytes (d : SecretSc) : SecretSc.load d.toSc.bytes = d := by
  cases d with | mk a0 a1 a2 a3 =>
    have w0 : wordAt (Sc.bytes ⟨a0, a1, a2, a3⟩) 24 = a0 := by refine Eq.trans ?_ (be64_bytes a0); kernel_rfl
    have w1 : wordAt (Sc.bytes ⟨a0, a1, a2, a3⟩) 16 = a1 := by refine Eq.trans ?_ (be64_bytes a1); kernel_rfl
    have w2 : wordAt (Sc.bytes ⟨a0, a1, a2, a3⟩) 8 = a2 := by refine Eq.trans ?_ (be64_bytes a2); kernel_rfl
    have w3 : wordAt (Sc.bytes ⟨a0, a1, a2, a3⟩) 0 = a3 := by refine Eq.trans ?_ (be64_bytes a3); kernel_rfl
    show (⟨wordAt (Sc.bytes ⟨a0, a1, a2, a3⟩) 24, wordAt (Sc.bytes ⟨a0, a1, a2, a3⟩) 16,
      wordAt (Sc.bytes ⟨a0, a1, a2, a3⟩) 8, wordAt (Sc.bytes ⟨a0, a1, a2, a3⟩) 0⟩ : SecretSc) = _
    rw [w0, w1, w2, w3]

theorem xor32_size (a b : ByteArray) (ha : a.size = 32) (hb : b.size = 32) : (xor32 a b).size = 32 := by
  simp only [xor32, ha, hb, and_self, ↓reduceDIte]
  exact Array.size_ofFn

theorem xor32_getElem (a b : ByteArray) (ha : a.size = 32) (hb : b.size = 32) (j : Nat) (hj : j < 32) :
    (xor32 a b)[j]'(by rw [xor32_size a b ha hb]; exact hj) = a[j]'(by omega) ^^^ b[j]'(by omega) := by
  simp only [xor32, ha, hb, and_self, ↓reduceDIte, ByteArray.getElem_eq_getElem_data, Array.getElem_ofFn]

/-- The four bytes at `j`, most significant first, as a word. -/
def be32At (b : ByteArray) (j : Nat) (h : j + 4 ≤ b.size) : UInt32 :=
  (b[j]'(by omega)).toUInt32 <<< 24 ||| (b[j + 1]'(by omega)).toUInt32 <<< 16 |||
  (b[j + 2]'(by omega)).toUInt32 <<< 8 ||| (b[j + 3]'(by omega)).toUInt32

/-- A word of the first half of a block whose first 32 bytes are `D` exclusive-or `A`, byte by byte: the word
of `D` there, exclusive-or the word of the block that has `A` in their place. -/
theorem wordAt_xor (X D A px : ByteArray) (hX : X.size = 32) (hD : D.size = 32) (hA : A.size = 32)
    (bytes : ∀ j (hj : j < 32), X[j]'(by omega) = D[j]'(by omega) ^^^ A[j]'(by omega))
    (t : Nat) (ht : t < 8) (hB : 0 + 64 ≤ (X ++ px).size) (hC : 0 + 64 ≤ (A ++ px).size) :
    Sha256.wordAt (X ++ px) 0 t hB (by omega) =
      be32At D (4 * t) (by omega) ^^^ Sha256.wordAt (A ++ px) 0 t hC (by omega) := by
  unfold Sha256.wordAt be32At
  have x0 : (X ++ px)[0 + 4 * t]'(by omega) = D[4 * t]'(by omega) ^^^ A[4 * t]'(by omega) := by
    rw [ByteArray.getElem_append_left (by omega)]; simp only [Nat.zero_add]; exact bytes _ (by omega)
  have x1 : (X ++ px)[0 + 4 * t + 1]'(by omega) = D[4 * t + 1]'(by omega) ^^^ A[4 * t + 1]'(by omega) := by
    rw [ByteArray.getElem_append_left (by omega)]; simp only [Nat.zero_add]; exact bytes _ (by omega)
  have x2 : (X ++ px)[0 + 4 * t + 2]'(by omega) = D[4 * t + 2]'(by omega) ^^^ A[4 * t + 2]'(by omega) := by
    rw [ByteArray.getElem_append_left (by omega)]; simp only [Nat.zero_add]; exact bytes _ (by omega)
  have x3 : (X ++ px)[0 + 4 * t + 3]'(by omega) = D[4 * t + 3]'(by omega) ^^^ A[4 * t + 3]'(by omega) := by
    rw [ByteArray.getElem_append_left (by omega)]; simp only [Nat.zero_add]; exact bytes _ (by omega)
  have a0 : (A ++ px)[0 + 4 * t]'(by omega) = A[4 * t]'(by omega) := by
    rw [ByteArray.getElem_append_left (by omega)]; simp only [Nat.zero_add]
  have a1 : (A ++ px)[0 + 4 * t + 1]'(by omega) = A[4 * t + 1]'(by omega) := by
    rw [ByteArray.getElem_append_left (by omega)]; simp only [Nat.zero_add]
  have a2 : (A ++ px)[0 + 4 * t + 2]'(by omega) = A[4 * t + 2]'(by omega) := by
    rw [ByteArray.getElem_append_left (by omega)]; simp only [Nat.zero_add]
  have a3 : (A ++ px)[0 + 4 * t + 3]'(by omega) = A[4 * t + 3]'(by omega) := by
    rw [ByteArray.getElem_append_left (by omega)]; simp only [Nat.zero_add]
  rw [x0, x1, x2, x3, a0, a1, a2, a3, be32_xor]

theorem Sc.bytes_word0 (d : Sc) : be32At d.bytes 0 (by rw [Sc.bytes_size32]; decide) = (d.a3 >>> 32).toUInt32 := by
  cases d with | mk a0 a1 a2 a3 =>
    refine Eq.trans ?_ (be32_hi a3)
    kernel_rfl

theorem Sc.bytes_word1 (d : Sc) : be32At d.bytes 4 (by rw [Sc.bytes_size32]; decide) = d.a3.toUInt32 := by
  cases d with | mk a0 a1 a2 a3 =>
    refine Eq.trans ?_ (be32_lo a3)
    kernel_rfl

theorem Sc.bytes_word2 (d : Sc) : be32At d.bytes 8 (by rw [Sc.bytes_size32]; decide) = (d.a2 >>> 32).toUInt32 := by
  cases d with | mk a0 a1 a2 a3 =>
    refine Eq.trans ?_ (be32_hi a2)
    kernel_rfl

theorem Sc.bytes_word3 (d : Sc) : be32At d.bytes 12 (by rw [Sc.bytes_size32]; decide) = d.a2.toUInt32 := by
  cases d with | mk a0 a1 a2 a3 =>
    refine Eq.trans ?_ (be32_lo a2)
    kernel_rfl

theorem Sc.bytes_word4 (d : Sc) : be32At d.bytes 16 (by rw [Sc.bytes_size32]; decide) = (d.a1 >>> 32).toUInt32 := by
  cases d with | mk a0 a1 a2 a3 =>
    refine Eq.trans ?_ (be32_hi a1)
    kernel_rfl

theorem Sc.bytes_word5 (d : Sc) : be32At d.bytes 20 (by rw [Sc.bytes_size32]; decide) = d.a1.toUInt32 := by
  cases d with | mk a0 a1 a2 a3 =>
    refine Eq.trans ?_ (be32_lo a1)
    kernel_rfl

theorem Sc.bytes_word6 (d : Sc) : be32At d.bytes 24 (by rw [Sc.bytes_size32]; decide) = (d.a0 >>> 32).toUInt32 := by
  cases d with | mk a0 a1 a2 a3 =>
    refine Eq.trans ?_ (be32_hi a0)
    kernel_rfl

theorem Sc.bytes_word7 (d : Sc) : be32At d.bytes 28 (by rw [Sc.bytes_size32]; decide) = d.a0.toUInt32 := by
  cases d with | mk a0 a1 a2 a3 =>
    refine Eq.trans ?_ (be32_lo a0)
    kernel_rfl

theorem wordAt_congr4 {p q : ByteArray} {off off' t : Nat} (hp : off + 64 ≤ p.size) (hq : off' + 64 ≤ q.size)
    (ht : t < 16) (same : ∀ k (hk : k < 4), p[off + 4 * t + k]'(by omega) = q[off' + 4 * t + k]'(by omega)) :
    Sha256.wordAt p off t hp ht = Sha256.wordAt q off' t hq ht := by
  unfold Sha256.wordAt
  have a : p[off + 4 * t]'(by omega) = q[off' + 4 * t]'(by omega) := same 0 (by omega)
  rw [a, same 1 (by omega), same 2 (by omega), same 3 (by omega)]

/-- A word of the second half of a block is the same whatever the first half, of the same length, holds. -/
theorem wordAt_second (x y px : ByteArray) (hs : x.size = y.size) (t : Nat) (ht : t < 16) (ge : x.size ≤ 4 * t)
    (hp : 0 + 64 ≤ (x ++ px).size) (hq : 0 + 64 ≤ (y ++ px).size) :
    Sha256.wordAt (x ++ px) 0 t hp ht = Sha256.wordAt (y ++ px) 0 t hq ht := by
  apply wordAt_congr4 hp hq ht
  intro k hk
  rw [ByteArray.getElem_append_right (by omega), ByteArray.getElem_append_right (by omega)]
  congr 1
  omega

/-! ## The same on a cell -/

namespace SecretSha256
open Secp.Sha256 (State)

theorem ofState_chain (st : State) : (ofState st).chain = st := rfl

set_option maxRecDepth 1000000 in
theorem compress_setBlock (p : ByteArray) (off : Nat) (s : SecretSha256) (h : off + 64 ≤ p.size) :
    (compress (setBlock (Sha256.blockAt p off) s)).chain = Secp.Sha256.compress s.chain p off := by
  rw [compress_chain, Sha256.compress_eq_words s.chain p off h]
  simp only [Sha256.blockAt, dite_eq_left h]
  rfl

theorem absorb_succ (p : ByteArray) (n off : Nat) (s : SecretSha256) :
    absorb p off (n + 1) s = absorb p (off + 64) n (compress (setBlock (Sha256.blockAt p off) s)) := by
  rw [absorb]

theorem absorb_chain (p : ByteArray) (n : Nat) : ∀ (off : Nat) (s : SecretSha256), off + 64 * n ≤ p.size →
    (absorb p off n s).chain = Sha256.chain s.chain p off n := by
  induction n with
  | zero => intro off s _; rfl
  | succ n ih =>
    intro off s le
    rw [absorb_succ, Sha256.chain, ih _ _ (by omega), compress_setBlock p off s (by omega)]

set_option maxRecDepth 1000000 in
/-- **The block with the key in it, compressed on the cell, is that block compressed.** -/
theorem compress_keyBlock (d : SecretSc) (A px : ByteArray) (hA : A.size = 32) (hpx : px.size = 32)
    (s : SecretSha256) :
    (compress (keyBlock d (Sha256.blockAt (A ++ px) 0) s)).chain =
      Secp.Sha256.compress s.chain (xor32 d.toSc.bytes A ++ px) 0 := by
  have hC : 0 + 64 ≤ (A ++ px).size := by rw [ByteArray.size_append]; omega
  have hX := xor32_size d.toSc.bytes A (Sc.bytes_size32 _) hA
  have hB : 0 + 64 ≤ (xor32 d.toSc.bytes A ++ px).size := by rw [ByteArray.size_append]; omega
  have hD := Sc.bytes_size32 d.toSc
  have word : ∀ t (ht : t < 8), Sha256.wordAt (xor32 d.toSc.bytes A ++ px) 0 t hB (by omega) =
      be32At d.toSc.bytes (4 * t) (by omega) ^^^ Sha256.wordAt (A ++ px) 0 t hC (by omega) :=
    fun t ht => wordAt_xor _ _ A px hX hD hA (xor32_getElem _ _ hD hA) t ht hB hC
  have k0 := word 0 (by decide)
  have k1 := word 1 (by decide)
  have k2 := word 2 (by decide)
  have k3 := word 3 (by decide)
  have k4 := word 4 (by decide)
  have k5 := word 5 (by decide)
  have k6 := word 6 (by decide)
  have k7 := word 7 (by decide)
  rw [Sc.bytes_word0, Sc.bytes_word1, Sc.bytes_word2, Sc.bytes_word3, Sc.bytes_word4, Sc.bytes_word5, Sc.bytes_word6, Sc.bytes_word7] at *
  have k8 := wordAt_second (xor32 d.toSc.bytes A) A px (by omega) 8 (by decide) (by omega) hB hC
  have k9 := wordAt_second (xor32 d.toSc.bytes A) A px (by omega) 9 (by decide) (by omega) hB hC
  have k10 := wordAt_second (xor32 d.toSc.bytes A) A px (by omega) 10 (by decide) (by omega) hB hC
  have k11 := wordAt_second (xor32 d.toSc.bytes A) A px (by omega) 11 (by decide) (by omega) hB hC
  have k12 := wordAt_second (xor32 d.toSc.bytes A) A px (by omega) 12 (by decide) (by omega) hB hC
  have k13 := wordAt_second (xor32 d.toSc.bytes A) A px (by omega) 13 (by decide) (by omega) hB hC
  have k14 := wordAt_second (xor32 d.toSc.bytes A) A px (by omega) 14 (by decide) (by omega) hB hC
  have k15 := wordAt_second (xor32 d.toSc.bytes A) A px (by omega) 15 (by decide) (by omega) hB hC
  rw [compress_chain, Sha256.compress_eq_words s.chain _ 0 hB]
  simp only [Sha256.blockAt, dite_eq_left hC]
  clear word
  generalize xor32 d.toSc.bytes A = X at *
  rw [k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15]
  rfl

theorem toBytes_size (st : State) : st.toBytes.size = 32 := by cases st; kernel_rfl

/-- **The digest as a scalar.** -/
theorem digestInPlace_toSc (s : SecretSha256) (out : SecretSc) :
    (digestInPlace s out).toSc = Sc.ofBytes s.chain.toBytes := by
  have chosen := Sc.choose_one (Sc.reduceOnce (s.h6.toUInt64 <<< 32 ||| s.h7.toUInt64)
    (s.h4.toUInt64 <<< 32 ||| s.h5.toUInt64) (s.h2.toUInt64 <<< 32 ||| s.h3.toUInt64)
    (s.h0.toUInt64 <<< 32 ||| s.h1.toUInt64) 0) out.toSc
  have w0 : SecpCt.wordAt s.chain.toBytes 24 = s.h6.toUInt64 <<< 32 ||| s.h7.toUInt64 := by
    cases s; refine Eq.trans ?_ (be64_words _ _); kernel_rfl
  have w1 : SecpCt.wordAt s.chain.toBytes 16 = s.h4.toUInt64 <<< 32 ||| s.h5.toUInt64 := by
    cases s; refine Eq.trans ?_ (be64_words _ _); kernel_rfl
  have w2 : SecpCt.wordAt s.chain.toBytes 8 = s.h2.toUInt64 <<< 32 ||| s.h3.toUInt64 := by
    cases s; refine Eq.trans ?_ (be64_words _ _); kernel_rfl
  have w3 : SecpCt.wordAt s.chain.toBytes 0 = s.h0.toUInt64 <<< 32 ||| s.h1.toUInt64 := by
    cases s; refine Eq.trans ?_ (be64_words _ _); kernel_rfl
  rw [Sc.ofBytes, w0, w1, w2, w3]
  simp only [digestInPlace, SecretSc.toSc, sSelect_eq_select _ _ _ (Or.inr rfl)]
  exact chosen

end SecretSha256

theorem hash_size32 (m : ByteArray) : (Secp.Sha256.hash m).size = 32 := by
  rw [Sha256.hash_eq_chain]; exact SecretSha256.toBytes_size _

theorem tagged_size32 (tag : String) (m : ByteArray) : (Secp.Sha256.tagged tag m).size = 32 := hash_size32 _

/-- **Tagged nonce derivation on a secret cell is the reference's tagged hash.** -/
theorem SecretSc.taggedNonce_toSc (tag : String) (d : SecretSc) (A second32 m : ByteArray)
    (hA : A.size = 32) (h2 : second32.size = 32) :
    (SecretSc.taggedNonce tag d A second32 m).toSc =
      Sc.ofBytes (Secp.Sha256.tagged tag (xor32 d.toSc.bytes A ++ second32 ++ m)) := by
  have tsize := hash_size32 tag.toUTF8
  simp only [SecretSc.taggedNonce, Secp.Sha256.tagged]
  generalize Secp.Sha256.hash tag.toUTF8 = t at tsize ⊢
  have hX := xor32_size d.toSc.bytes A (Sc.bytes_size32 _) hA
  rw [SecretSha256.digestInPlace_toSc, SecretSha256.absorb_chain _ _ _ _ (by omega),
    SecretSha256.compress_keyBlock d A second32 hA h2, SecretSha256.ofState_chain,
    show t ++ t ++ (xor32 d.toSc.bytes A ++ second32 ++ m) = (t ++ t) ++ (xor32 d.toSc.bytes A ++ second32) ++ m by
      simp only [ByteArray.append_assoc],
    Sha256.hash_two_blocks (t ++ t) (xor32 d.toSc.bytes A ++ second32) m (by rw [ByteArray.size_append]; omega)
      (by rw [ByteArray.size_append]; omega)]

/-- **The secret number of a signature, hashed on the cell, is BIP 340's.** -/
theorem SecretSc.nonce_toSc (d : SecretSc) (A px m : ByteArray) (hA : A.size = 32) (hpx : px.size = 32) :
    (SecretSc.nonce d A px m).toSc =
      Sc.ofBytes (Secp.Sha256.tagged "BIP0340/nonce" (xor32 d.toSc.bytes A ++ px ++ m)) :=
  SecretSc.taggedNonce_toSc "BIP0340/nonce" d A px m hA hpx

/-- **The secret nonce of an ECDSA signature, hashed on the cell, is the reference's.** -/
theorem SecretSc.ecdsaNonce_toSc (d : SecretSc) (A digest : ByteArray) (hA : A.size = 32) (hdig : digest.size = 32) :
    (SecretSc.ecdsaNonce d A digest).toSc =
      Sc.ofBytes (Secp.Sha256.tagged "winnow/ecdsa/nonce" (xor32 d.toSc.bytes A ++ digest)) := by
  have h := SecretSc.taggedNonce_toSc "winnow/ecdsa/nonce" d A digest ByteArray.empty hA hdig
  rw [ByteArray.append_empty] at h
  exact h

end SecpCt
