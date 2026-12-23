import Lean
import SecpCt.SecretSha

/-! # SHA-256 on a secret cell is SHA-256 (`SecpCt.SecretShaProofs`)

Two steps. The standard's compression, as `Secp.Sha256.compress` writes it over a vector and three loops, is
the same function of a block's sixteen words as the rounds and schedules of `SecpCt/Sha256Words.lean` put
together (`compress_eq_words`). And `SecretSha256.compress` leaves exactly that in its cell
(`SecretSha256.compress_chain`).

Both are true by computation: each side unfolds to the same additions, rotations and bitwise operations of the
same words, in the same order. The unfolding is long (sixty-four rounds, a schedule of sixty-four words), and
the elaborator's own check of it does not finish. The kernel's does, in under a second, so `kernel_rfl` hands
`Eq.refl` to the kernel without asking the elaborator first. Nothing is assumed: a wrong constant or a wrong
rotation in either side is refused (tried: the kernel then reports a timeout or too deep a recursion). -/

namespace SecpCt

open Lean Elab Tactic in
/-- Closes `a = b` with `Eq.refl a` and leaves it to the kernel to check that `a` and `b` are the same. -/
elab "kernel_rfl" : tactic => do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let some (_, a, _) := t.eq? | throwError "kernel_rfl: the goal is not an equation"
  g.assign (← Meta.mkEqRefl a)

namespace Sha256
open Secp.Sha256 (State compress)

/-- `Secp.Sha256.compress` as a function of the block's sixteen words: four groups of rounds, the schedule
moved on between them, and the working words added in at the end. -/
def compressWords (s : State) (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : UInt32) : State :=
  let (a, b, c, d, e, f, g, h) := rounds0 s.h0 s.h1 s.h2 s.h3 s.h4 s.h5 s.h6 s.h7 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15
  let (w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15) := schedule w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15
  let (a, b, c, d, e, f, g, h) := rounds1 a b c d e f g h w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15
  let (w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15) := schedule w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15
  let (a, b, c, d, e, f, g, h) := rounds2 a b c d e f g h w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15
  let (w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15) := schedule w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15
  let (a, b, c, d, e, f, g, h) := rounds3 a b c d e f g h w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15
  ⟨s.h0 + a, s.h1 + b, s.h2 + c, s.h3 + d, s.h4 + e, s.h5 + f, s.h6 + g, s.h7 + h⟩

set_option maxRecDepth 1000000 in
/-- **The rounds and schedules of `Sha256Words` are the standard's compression.** -/
theorem compress_eq_words (s : State) (blk : ByteArray) (off : Nat) (h : off + 64 ≤ blk.size) :
    compress s blk off =
      compressWords s (wordAt blk off 0 h (by decide)) (wordAt blk off 1 h (by decide)) (wordAt blk off 2 h (by decide)) (wordAt blk off 3 h (by decide)) (wordAt blk off 4 h (by decide)) (wordAt blk off 5 h (by decide)) (wordAt blk off 6 h (by decide)) (wordAt blk off 7 h (by decide)) (wordAt blk off 8 h (by decide)) (wordAt blk off 9 h (by decide)) (wordAt blk off 10 h (by decide)) (wordAt blk off 11 h (by decide)) (wordAt blk off 12 h (by decide)) (wordAt blk off 13 h (by decide)) (wordAt blk off 14 h (by decide)) (wordAt blk off 15 h (by decide)) := by
  rw [compress]
  simp only [h, ↓reduceDIte]
  kernel_rfl

end Sha256

namespace SecretSha256

/-- The chaining value in a cell. -/
noncomputable def chain (s : SecretSha256) : Secp.Sha256.State :=
  ⟨s.h0, s.h1, s.h2, s.h3, s.h4, s.h5, s.h6, s.h7⟩

set_option maxRecDepth 1000000 in
/-- **A block compressed on the cell is the block compressed.** The chaining value `compress` leaves is
`compressWords` of the chaining value it found and the sixteen words in the cell's schedule. -/
theorem compress_chain (s : SecretSha256) :
    (compress s).chain = Sha256.compressWords s.chain s.w0 s.w1 s.w2 s.w3 s.w4 s.w5 s.w6 s.w7 s.w8 s.w9 s.w10 s.w11 s.w12 s.w13 s.w14 s.w15 := by
  cases s
  kernel_rfl

end SecretSha256

end SecpCt
