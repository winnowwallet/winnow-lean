/-
  SiloAsm.SecrecyProofs

  Kernel-checked secrecy (constant-time) and stack-residue results over the lifted x86-64 code
  of Silo's attested image (`FeAdd`, `FeSub`, and control `FeSame`) and integer variant
  (`FeChooseInt`).

  Every theorem here is checked by evaluation in Lean's kernel (`decide +kernel`), composing
  with each module's `f0_eq` lift certificate.
-/

import SiloAsm.Secrecy
import SiloAsm.FeAdd
import SiloAsm.FeSub
import SiloAsm.FeSame
import SiloAsm.FeChooseInt

namespace SiloAsm.SecrecyProofs

open SiloAsm.Secrecy

/-- Two secret `Fe` pointers in `rdi` and `rsi` (headers at `0..7` public, limbs at `8..39` secret).
    Both functions call the Lean allocator, which this file does not lift, so the specification
    sets `trustUnresolvedCalls`: the theorems below assume those calls are runtime helpers that do
    not branch on secret payloads and return a heap object pointer. -/
def feBinarySpec : FnSecretSpec :=
  { rdi := .objPtr ObjShape.fe, rsi := .objPtr ObjShape.fe, trustUnresolvedCalls := true }

/-- Secret 64-bit mask in `rdi`, and two secret `Fe` pointers in `rsi` and `rdx`. As with
    `feBinarySpec`, unresolved calls (the allocator) are trusted. -/
def feChooseSpec : FnSecretSpec :=
  { rdi := .secVal, rsi := .objPtr ObjShape.fe, rdx := .objPtr ObjShape.fe,
    trustUnresolvedCalls := true }

/-- `Fe.add` in Silo's attested image has zero secret-dependent branches, targets, addresses or
    variable-time operations across both its in-place and shared-`b` paths. -/
theorem feadd_timing_clean :
    (checkFundef FeAdd.f0 feBinarySpec).isTimingClean = true := by
  decide +kernel

/-- On the shared-`b` path, `Fe.add` spills two secret words (`a.a2`, `a.a3`) at stack offsets
    `-64` and `-56` across `lean_alloc_small_object_core` / `lean_dec_ref_cold`, leaving them
    unwiped at `ret`. -/
theorem feadd_stack_residue :
    (checkFundef FeAdd.f0 feBinarySpec).liveSecretSlotsAtCall = [-64, -56] ∧
    (checkFundef FeAdd.f0 feBinarySpec).unwipedSecretSlotsAtRet = [-64, -56] := by
  decide +kernel

/-- `Fe.sub` in Silo's attested image has zero secret-dependent branches, targets, addresses or
    variable-time operations across both paths. -/
theorem fesub_timing_clean :
    (checkFundef FeSub.f0 feBinarySpec).isTimingClean = true := by
  decide +kernel

/-- On the shared-`b` path, `Fe.sub` likewise spills two secret words at `-64` and `-56`. -/
theorem fesub_stack_residue :
    (checkFundef FeSub.f0 feBinarySpec).liveSecretSlotsAtCall = [-64, -56] ∧
    (checkFundef FeSub.f0 feBinarySpec).unwipedSecretSlotsAtRet = [-64, -56] := by
  decide +kernel

/-- `Fe.choose` (compiled without SSE) has zero secret-dependent branches, targets, addresses or
    variable-time operations, and spills three secret words (`-72, -64, -56`) across the allocator
    call on the shared-`b` path. -/
theorem fechoose_int_timing_and_residue :
    (checkFundef FeChooseInt.f0 feChooseSpec).isTimingClean = true ∧
    (checkFundef FeChooseInt.f0 feChooseSpec).liveSecretSlotsAtCall = [-72, -64, -56] ∧
    (checkFundef FeChooseInt.f0 feChooseSpec).unwipedSecretSlotsAtRet = [-72, -64, -56] := by
  decide +kernel

/-- Control: `Fe.same` in Silo's attested image (documented for public inputs only) is flagged for
    all three of its early-exit `jne` branches on field words. -/
theorem fesame_control_flagged :
    (checkFundef FeSame.f0 feBinarySpec).leaks =
      [.secretBranch 8 14, .secretBranch 23 13, .secretBranch 36 13] := by
  decide +kernel

/-- End-to-end composition with `FeAdd.f0_eq`: the lifted x86-64 ELF code of `Fe.add` in Silo's
    attested image satisfies `isTimingClean = true` with stack residue `[-64, -56]`. -/
theorem feadd_lift_secrecy :
    ∃ fd, FeAdd.program.lift[0]? = some fd ∧
      (checkFundef fd feBinarySpec).isTimingClean = true ∧
      (checkFundef fd feBinarySpec).liveSecretSlotsAtCall = [-64, -56] ∧
      (checkFundef fd feBinarySpec).unwipedSecretSlotsAtRet = [-64, -56] :=
  ⟨FeAdd.f0, FeAdd.f0_eq, feadd_timing_clean, feadd_stack_residue.1, feadd_stack_residue.2⟩

/-- End-to-end composition with `FeSub.f0_eq`: the lifted x86-64 ELF code of `Fe.sub` in Silo's
    attested image satisfies `isTimingClean = true` with stack residue `[-64, -56]`. -/
theorem fesub_lift_secrecy :
    ∃ fd, FeSub.program.lift[0]? = some fd ∧
      (checkFundef fd feBinarySpec).isTimingClean = true ∧
      (checkFundef fd feBinarySpec).liveSecretSlotsAtCall = [-64, -56] ∧
      (checkFundef fd feBinarySpec).unwipedSecretSlotsAtRet = [-64, -56] :=
  ⟨FeSub.f0, FeSub.f0_eq, fesub_timing_clean, fesub_stack_residue.1, fesub_stack_residue.2⟩

/-- End-to-end composition with `FeChooseInt.f0_eq`: the lifted x86-64 ELF code of integer
    `Fe.choose` satisfies `isTimingClean = true` with stack residue `[-72, -64, -56]`. -/
theorem fechoose_int_lift_secrecy :
    ∃ fd, FeChooseInt.program.lift[0]? = some fd ∧
      (checkFundef fd feChooseSpec).isTimingClean = true ∧
      (checkFundef fd feChooseSpec).liveSecretSlotsAtCall = [-72, -64, -56] ∧
      (checkFundef fd feChooseSpec).unwipedSecretSlotsAtRet = [-72, -64, -56] :=
  ⟨FeChooseInt.f0, FeChooseInt.f0_eq,
    fechoose_int_timing_and_residue.1,
    fechoose_int_timing_and_residue.2.1,
    fechoose_int_timing_and_residue.2.2⟩

/-- End-to-end composition with `FeSame.f0_eq`: the lifted x86-64 ELF code of control `Fe.same`
    in Silo's attested image reports all three `secretBranch` leaks. -/
theorem fesame_lift_control_flagged :
    ∃ fd, FeSame.program.lift[0]? = some fd ∧
      (checkFundef fd feBinarySpec).leaks =
        [.secretBranch 8 14, .secretBranch 23 13, .secretBranch 36 13] :=
  ⟨FeSame.f0, FeSame.f0_eq, fesame_control_flagged⟩

end SiloAsm.SecrecyProofs

#print axioms SiloAsm.SecrecyProofs.feadd_timing_clean
#print axioms SiloAsm.SecrecyProofs.feadd_stack_residue
#print axioms SiloAsm.SecrecyProofs.fesub_timing_clean
#print axioms SiloAsm.SecrecyProofs.fesub_stack_residue
#print axioms SiloAsm.SecrecyProofs.fechoose_int_timing_and_residue
#print axioms SiloAsm.SecrecyProofs.fesame_control_flagged
#print axioms SiloAsm.SecrecyProofs.feadd_lift_secrecy
#print axioms SiloAsm.SecrecyProofs.fesub_lift_secrecy
#print axioms SiloAsm.SecrecyProofs.fechoose_int_lift_secrecy
#print axioms SiloAsm.SecrecyProofs.fesame_lift_control_flagged
