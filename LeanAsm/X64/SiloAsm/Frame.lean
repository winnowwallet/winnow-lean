/-
  SiloAsm.Frame

  What the field functions of Silo's image do to memory besides their arithmetic, as shapes of memory and what
  can be read back from them: the six registers a function saves below its return address, and the four words
  it stores into a field element's object. These are the lemmas symbolic execution is given, so that a load
  comes out as the value that was stored and not as a term about every write before it.

  A Lean object of a field element is 40 bytes: an 8-byte header (the reference count is its first four
  bytes), then the four words.
-/

import SiloAsm.Machine
import SecpCt.Field

namespace SiloAsm

open Lprog

/-- The memory after `push rbp, r15, r14, r13, r12, rbx` (or any six values) below `top`. -/
abbrev pushed6 (m : Bytes) (top v1 v2 v3 v4 v5 v6 : BitVec 64) : Bytes :=
  (((((m.write .b8 (top + 18446744073709551608#64) v1).write .b8 (top + 18446744073709551600#64) v2).write .b8
    (top + 18446744073709551592#64) v3).write .b8 (top + 18446744073709551584#64) v4).write .b8
    (top + 18446744073709551576#64) v5).write .b8 (top + 18446744073709551568#64) v6

/-- The memory after four words are stored into the object at `p`. -/
abbrev stored4 (m : Bytes) (p r0 r1 r2 r3 : BitVec 64) : Bytes :=
  (((m.write .b8 (p + 8#64) r0).write .b8 (p + 16#64) r1).write .b8 (p + 24#64) r2).write .b8 (p + 32#64) r3

/-- The four words of the field element `x` are in the object at `p`. -/
def HoldsFe (m : Bytes) (p : BitVec 64) (x : SecpCt.Fe) : Prop :=
  m.read .b8 (p + 8#64) = x.a0.toBitVec ∧ m.read .b8 (p + 16#64) = x.a1.toBitVec ∧
  m.read .b8 (p + 24#64) = x.a2.toBitVec ∧ m.read .b8 (p + 32#64) = x.a3.toBitVec

/-- The 40-byte object at `p` is apart from the 56 bytes of stack a function with six saved registers uses
    on the path where it calls nothing: the 48 bytes below `top` and the return address at `top`. -/
def Apart (top p : BitVec 64) : Prop :=
  40#64 ≤ (top - 48#64) - p ∧ 56#64 ≤ p - (top - 48#64)

/-- A byte that is neither among the 48 below `top` nor among the 32 from `p + 8`. -/
def Untouched (top p x : BitVec 64) : Prop :=
  48#64 ≤ x - (top - 48#64) ∧ 32#64 ≤ x - (p + 8#64)

section
variable (m : Bytes) (top p x v1 v2 v3 v4 v5 v6 r0 r1 r2 r3 : BitVec 64)

/-- Eight bytes outside the saved registers are as they were. -/
theorem read8_pushed6 (h : 48#64 ≤ x - (top - 48#64) ∧ 8#64 ≤ (top - 48#64) - x) :
    (pushed6 m top v1 v2 v3 v4 v5 v6).read .b8 x = m.read .b8 x := by
  obtain ⟨h1, h2⟩ := h
  repeat rw [read8_write8_sep _ _ _ _ (by constructor <;> bv_decide)]

/-- Four bytes outside the saved registers are as they were. -/
theorem read4_pushed6 (h : 48#64 ≤ x - (top - 48#64) ∧ 4#64 ≤ (top - 48#64) - x) :
    (pushed6 m top v1 v2 v3 v4 v5 v6).read .b4 x = m.read .b4 x := by
  obtain ⟨h1, h2⟩ := h
  repeat rw [read4_write8_sep _ _ _ _ (by constructor <;> bv_decide)]

/-- Each saved register is read back from its slot. -/
theorem read8_pushed6_1 : (pushed6 m top v1 v2 v3 v4 v5 v6).read .b8 (top + 18446744073709551608#64) = v1 := by
  repeat (first | rw [read8_write8_same] | rw [read8_write8_sep _ _ _ _ (by constructor <;> bv_decide)])
theorem read8_pushed6_2 : (pushed6 m top v1 v2 v3 v4 v5 v6).read .b8 (top + 18446744073709551600#64) = v2 := by
  repeat (first | rw [read8_write8_same] | rw [read8_write8_sep _ _ _ _ (by constructor <;> bv_decide)])
theorem read8_pushed6_3 : (pushed6 m top v1 v2 v3 v4 v5 v6).read .b8 (top + 18446744073709551592#64) = v3 := by
  repeat (first | rw [read8_write8_same] | rw [read8_write8_sep _ _ _ _ (by constructor <;> bv_decide)])
theorem read8_pushed6_4 : (pushed6 m top v1 v2 v3 v4 v5 v6).read .b8 (top + 18446744073709551584#64) = v4 := by
  repeat (first | rw [read8_write8_same] | rw [read8_write8_sep _ _ _ _ (by constructor <;> bv_decide)])
theorem read8_pushed6_5 : (pushed6 m top v1 v2 v3 v4 v5 v6).read .b8 (top + 18446744073709551576#64) = v5 := by
  repeat (first | rw [read8_write8_same] | rw [read8_write8_sep _ _ _ _ (by constructor <;> bv_decide)])
theorem read8_pushed6_6 : (pushed6 m top v1 v2 v3 v4 v5 v6).read .b8 (top + 18446744073709551568#64) = v6 := by
  repeat (first | rw [read8_write8_same] | rw [read8_write8_sep _ _ _ _ (by constructor <;> bv_decide)])

/-- Eight bytes outside the four words are as they were. -/
theorem read8_stored4 (h : 32#64 ≤ x - (p + 8#64) ∧ 8#64 ≤ (p + 8#64) - x) :
    (stored4 m p r0 r1 r2 r3).read .b8 x = m.read .b8 x := by
  obtain ⟨h1, h2⟩ := h
  repeat rw [read8_write8_sep _ _ _ _ (by constructor <;> bv_decide)]

/-- Each stored word is read back. -/
theorem read8_stored4_0 : (stored4 m p r0 r1 r2 r3).read .b8 (p + 8#64) = r0 := by
  repeat (first | rw [read8_write8_same] | rw [read8_write8_sep _ _ _ _ (by constructor <;> bv_decide)])
theorem read8_stored4_1 : (stored4 m p r0 r1 r2 r3).read .b8 (p + 16#64) = r1 := by
  repeat (first | rw [read8_write8_same] | rw [read8_write8_sep _ _ _ _ (by constructor <;> bv_decide)])
theorem read8_stored4_2 : (stored4 m p r0 r1 r2 r3).read .b8 (p + 24#64) = r2 := by
  repeat (first | rw [read8_write8_same] | rw [read8_write8_sep _ _ _ _ (by constructor <;> bv_decide)])
theorem read8_stored4_3 : (stored4 m p r0 r1 r2 r3).read .b8 (p + 32#64) = r3 := by
  repeat (first | rw [read8_write8_same] | rw [read8_write8_sep _ _ _ _ (by constructor <;> bv_decide)])

/-- Every byte the pushes and the stores do not name is as it was. -/
theorem stored4_pushed6_apply (h : Untouched top p x) :
    stored4 (pushed6 m top v1 v2 v3 v4 v5 v6) p r0 r1 r2 r3 x = m x := by
  obtain ⟨h1, h2⟩ := h
  unfold stored4 pushed6
  repeat rw [write8_apply_sep _ _ _ _ (by bv_decide)]

end

/-! ## The path that calls nothing

A field function of two arguments, as Lean compiles it, takes `a` borrowed in `rdi` and `b` owned in `rsi`.
If `b`'s reference count is one, it writes its result into `b`'s object and returns that object. If not, it
calls Lean's runtime for a new object. What follows is the first path, stated once for every such function. -/

open Lprog.X86

/-- **Where the path starts.** The return address is at the top of the stack; `a`'s object is at `rdi` and
    `b`'s at `rsi`, each holding its four words; `b`'s reference count is one; and both objects are apart
    from the stack the function uses. -/
def InPlacePre (a b : SecpCt.Fe) (pa pb ret top : BitVec 64) (regs : Reg → BitVec 64) (m : Bytes) : Prop :=
  regs .rsp = top ∧ m.read .b8 top = ret ∧ regs .rdi = pa ∧ regs .rsi = pb ∧
  m.read .b4 pb = 1 ∧ HoldsFe m pa a ∧ HoldsFe m pb b ∧ Apart top pa ∧ Apart top pb

/-- **Where it ends.** `rax` is `b`'s object, which holds the result `r`; the six registers the function
    saved are as they were; and every byte of memory, outside the 48 below the return address and the four
    words written, is as it was (so `b`'s header, and with it the reference count, and all of `a`). -/
def InPlacePost (r : SecpCt.Fe) (pb top : BitVec 64) (regs : Reg → BitVec 64) (m : Bytes)
    (r' : Reg → BitVec 64) (m' : Bytes) : Prop :=
  r' .rax = pb ∧ HoldsFe m' pb r ∧
  (r' .rbx = regs .rbx ∧ r' .rbp = regs .rbp ∧ r' .r12 = regs .r12 ∧ r' .r13 = regs .r13 ∧
    r' .r14 = regs .r14 ∧ r' .r15 = regs .r15) ∧
  ∀ x, Untouched top pb x → m' x = m x

/-- What the function's loads read, from where the path starts: the entry registers; each word of `a` and
    of `b`, and `b`'s reference count, through the six pushes; and each saved register and the return
    address, through the four words stored. In the form symbolic execution rewrites with. -/
theorem InPlacePre.reads {a b : SecpCt.Fe} {pa pb ret top : BitVec 64} {regs : Reg → BitVec 64} {m : Bytes}
    (h : InPlacePre a b pa pb ret top regs m) :
    regs .rsp = top ∧ regs .rdi = pa ∧ regs .rsi = pb ∧
    (∀ v1 v2 v3 v4 v5 v6, (pushed6 m top v1 v2 v3 v4 v5 v6).read .b8 (pa + 8#64) = a.a0.toBitVec) ∧
    (∀ v1 v2 v3 v4 v5 v6, (pushed6 m top v1 v2 v3 v4 v5 v6).read .b8 (pa + 16#64) = a.a1.toBitVec) ∧
    (∀ v1 v2 v3 v4 v5 v6, (pushed6 m top v1 v2 v3 v4 v5 v6).read .b8 (pa + 24#64) = a.a2.toBitVec) ∧
    (∀ v1 v2 v3 v4 v5 v6, (pushed6 m top v1 v2 v3 v4 v5 v6).read .b8 (pa + 32#64) = a.a3.toBitVec) ∧
    (∀ v1 v2 v3 v4 v5 v6, (pushed6 m top v1 v2 v3 v4 v5 v6).read .b8 (pb + 8#64) = b.a0.toBitVec) ∧
    (∀ v1 v2 v3 v4 v5 v6, (pushed6 m top v1 v2 v3 v4 v5 v6).read .b8 (pb + 16#64) = b.a1.toBitVec) ∧
    (∀ v1 v2 v3 v4 v5 v6, (pushed6 m top v1 v2 v3 v4 v5 v6).read .b8 (pb + 24#64) = b.a2.toBitVec) ∧
    (∀ v1 v2 v3 v4 v5 v6, (pushed6 m top v1 v2 v3 v4 v5 v6).read .b8 (pb + 32#64) = b.a3.toBitVec) ∧
    (∀ v1 v2 v3 v4 v5 v6, (pushed6 m top v1 v2 v3 v4 v5 v6).read .b4 pb = 1) ∧
    (∀ v1 v2 v3 v4 v5 v6 r0 r1 r2 r3, (stored4 (pushed6 m top v1 v2 v3 v4 v5 v6) pb r0 r1 r2 r3).read .b8
      (top + 18446744073709551608#64) = v1) ∧
    (∀ v1 v2 v3 v4 v5 v6 r0 r1 r2 r3, (stored4 (pushed6 m top v1 v2 v3 v4 v5 v6) pb r0 r1 r2 r3).read .b8
      (top + 18446744073709551600#64) = v2) ∧
    (∀ v1 v2 v3 v4 v5 v6 r0 r1 r2 r3, (stored4 (pushed6 m top v1 v2 v3 v4 v5 v6) pb r0 r1 r2 r3).read .b8
      (top + 18446744073709551592#64) = v3) ∧
    (∀ v1 v2 v3 v4 v5 v6 r0 r1 r2 r3, (stored4 (pushed6 m top v1 v2 v3 v4 v5 v6) pb r0 r1 r2 r3).read .b8
      (top + 18446744073709551584#64) = v4) ∧
    (∀ v1 v2 v3 v4 v5 v6 r0 r1 r2 r3, (stored4 (pushed6 m top v1 v2 v3 v4 v5 v6) pb r0 r1 r2 r3).read .b8
      (top + 18446744073709551576#64) = v5) ∧
    (∀ v1 v2 v3 v4 v5 v6 r0 r1 r2 r3, (stored4 (pushed6 m top v1 v2 v3 v4 v5 v6) pb r0 r1 r2 r3).read .b8
      (top + 18446744073709551568#64) = v6) ∧
    (∀ v1 v2 v3 v4 v5 v6 r0 r1 r2 r3, (stored4 (pushed6 m top v1 v2 v3 v4 v5 v6) pb r0 r1 r2 r3).read .b8
      top = ret) := by
  obtain ⟨hsp, hret, hdi, hsi, hrc, ⟨ha0, ha1, ha2, ha3⟩, ⟨hb0, hb1, hb2, hb3⟩, ⟨hsa1, hsa2⟩, ⟨hsb1, hsb2⟩⟩ := h
  refine ⟨hsp, hdi, hsi, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun _ _ _ _ _ _ => (read8_pushed6 _ _ _ _ _ _ _ _ _ (by constructor <;> bv_decide)).trans ha0
  · exact fun _ _ _ _ _ _ => (read8_pushed6 _ _ _ _ _ _ _ _ _ (by constructor <;> bv_decide)).trans ha1
  · exact fun _ _ _ _ _ _ => (read8_pushed6 _ _ _ _ _ _ _ _ _ (by constructor <;> bv_decide)).trans ha2
  · exact fun _ _ _ _ _ _ => (read8_pushed6 _ _ _ _ _ _ _ _ _ (by constructor <;> bv_decide)).trans ha3
  · exact fun _ _ _ _ _ _ => (read8_pushed6 _ _ _ _ _ _ _ _ _ (by constructor <;> bv_decide)).trans hb0
  · exact fun _ _ _ _ _ _ => (read8_pushed6 _ _ _ _ _ _ _ _ _ (by constructor <;> bv_decide)).trans hb1
  · exact fun _ _ _ _ _ _ => (read8_pushed6 _ _ _ _ _ _ _ _ _ (by constructor <;> bv_decide)).trans hb2
  · exact fun _ _ _ _ _ _ => (read8_pushed6 _ _ _ _ _ _ _ _ _ (by constructor <;> bv_decide)).trans hb3
  · exact fun _ _ _ _ _ _ => (read4_pushed6 _ _ _ _ _ _ _ _ _ (by constructor <;> bv_decide)).trans hrc
  · exact fun _ _ _ _ _ _ _ _ _ _ =>
      (read8_stored4 _ _ _ _ _ _ _ (by constructor <;> bv_decide)).trans (read8_pushed6_1 ..)
  · exact fun _ _ _ _ _ _ _ _ _ _ =>
      (read8_stored4 _ _ _ _ _ _ _ (by constructor <;> bv_decide)).trans (read8_pushed6_2 ..)
  · exact fun _ _ _ _ _ _ _ _ _ _ =>
      (read8_stored4 _ _ _ _ _ _ _ (by constructor <;> bv_decide)).trans (read8_pushed6_3 ..)
  · exact fun _ _ _ _ _ _ _ _ _ _ =>
      (read8_stored4 _ _ _ _ _ _ _ (by constructor <;> bv_decide)).trans (read8_pushed6_4 ..)
  · exact fun _ _ _ _ _ _ _ _ _ _ =>
      (read8_stored4 _ _ _ _ _ _ _ (by constructor <;> bv_decide)).trans (read8_pushed6_5 ..)
  · exact fun _ _ _ _ _ _ _ _ _ _ =>
      (read8_stored4 _ _ _ _ _ _ _ (by constructor <;> bv_decide)).trans (read8_pushed6_6 ..)
  · exact fun _ _ _ _ _ _ _ _ _ _ =>
      ((read8_stored4 _ _ _ _ _ _ _ (by constructor <;> bv_decide)).trans
        (read8_pushed6 _ _ _ _ _ _ _ _ _ (by constructor <;> bv_decide))).trans hret

end SiloAsm
