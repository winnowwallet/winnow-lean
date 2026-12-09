/-
  SiloAsm.FeSubMatch

  The field subtraction of Silo's attested image against the Lean it was compiled from.

  `SiloAsm.FeSub` is `lp_winnow_SecpCt_Fe_sub` as machine-checked's x86-64 lift reads it from the image's
  bytes (337 bytes at 0x1014b60), and `FeSub.f0_eq` is the kernel's check that the term is that lift's.
  `SecpCt.Fe.sub` is winnow's source at the commit Silo pins.

  The compiled function writes the difference into `b`'s object if `b`'s reference count is one, and otherwise
  calls into Lean's runtime for a new object. This theorem is about the first path, which calls nothing
  (`SiloAsm.Frame`).
-/

import SiloAsm.Frame
import SiloAsm.FeSub

namespace SiloAsm

open Lprog Lprog.X86

set_option maxHeartbeats 4000000 in
/-- **Field subtraction, as the image has it, is `SecpCt.Fe.sub`** when `b` has one reference: from
    `InPlacePre`, the function returns to its caller in `InPlacePost` of `SecpCt.Fe.sub a b`. -/
theorem fesub_unique (a b : SecpCt.Fe) (pa pb : BitVec 64) :
    x86Isa.Contract FeSub.program.lift ctx 0
      (fun ret top regs m => InPlacePre a b pa pb ret top regs m)
      (fun _ top regs m r' m' => InPlacePost (SecpCt.Fe.sub a b) pb top regs m r' m') := by
  intro G N Q ret top rest regs m hpre hk
  obtain ⟨hsp, hdi, hsi, ka0, ka1, ka2, ka3, kb0, kb1, kb2, kb3, krc, kp1, kp2, kp3, kp4, kp5, kp6, kra⟩ :=
    hpre.reads
  clear hpre
  lsym FeSub.f0_eq with [hsp, hdi, hsi, ka0, ka1, ka2, ka3, kb0, kb1, kb2, kb3, krc, kp1, kp2, kp3, kp4, kp5,
    kp6, kra]
  apply hk
  unfold InPlacePost HoldsFe
  refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [lsym_simp]
  -- the four words stored are the four words of the difference
  · rw [read8_stored4_0]
    simp only [SecpCt.Fe.sub, SecpCt.sbb, SecpCt.borrowOf, SecpCt.mask, SecpCt.Fe.c]
    bv_decide
  · rw [read8_stored4_1]
    simp only [SecpCt.Fe.sub, SecpCt.sbb, SecpCt.borrowOf, SecpCt.mask, SecpCt.Fe.c]
    bv_decide
  · rw [read8_stored4_2]
    simp only [SecpCt.Fe.sub, SecpCt.sbb, SecpCt.borrowOf, SecpCt.mask, SecpCt.Fe.c]
    bv_decide
  · rw [read8_stored4_3]
    simp only [SecpCt.Fe.sub, SecpCt.sbb, SecpCt.borrowOf, SecpCt.mask, SecpCt.Fe.c]
    bv_decide
  -- the saved registers are back, and the rest of memory is as it was
  all_goals first
    | (simp [lsym_simp]; done)
    | (intro x hx; exact stored4_pushed6_apply _ _ _ _ _ _ _ _ _ _ _ _ _ _ hx)

end SiloAsm

#print axioms SiloAsm.fesub_unique
