/-
  SiloAsm.HardenedProofs

  Kernel-verified evaluation of `libsecp256k1` + `@*` uniqueness adaptations compiled to `-O3` x86-64 ELF:
    1. `HardenedFeCtEq`     : 0-byte asm value-barrier constant-time compare (`isTimingClean = true`,
                              0 stack spills, and `(liftedFeCtEq a b == 1) = SecpCt.Fe.same a b`).
    2. `HardenedFeAdd`      : alloc-before-load + `zero_call_used_regs("used")` `Fe.add`
                              (`isTimingClean = true`, `liveSecretSlotsAtCall = []`,
                              `unwipedSecretSlotsAtRet = []`, and `liftedFeAddZeroSpill a b = SecpCt.Fe.add a b`).
    3. `HardenedFeWipe` vs `HardenedFeWipeDse`: `memzero_explicit` memory barrier preserves 32-byte
                              zeroization stores at `-O3`, whereas plain `memset` before `free` is eliminated by DSE.
-/

import SiloAsm.Secrecy
import SiloAsm.HardenedFeCtEq
import SiloAsm.HardenedFeAdd
import SiloAsm.HardenedFeWipe
import SiloAsm.HardenedFeWipeDse
import SiloAsm.RoundTripX64Gen
import Std.Tactic.BVDecide

namespace SiloAsm.HardenedProofs

open Lprog Lprog.X86 SiloAsm.Secrecy

/-- Two secret `Fe` pointers. Unresolved calls are not trusted. -/
def feBinarySpec : FnSecretSpec :=
  { rdi := .objPtr ObjShape.fe, rsi := .objPtr ObjShape.fe }

/-- The same, assuming every unresolved call is a Lean runtime helper that does not branch on
    secret payloads and returns a heap object pointer. `Fe.add` calls the allocator, which is not
    lifted here, so its theorem needs this. -/
def feBinarySpecTrusting : FnSecretSpec :=
  { feBinarySpec with trustUnresolvedCalls := true }

/-- Count immediate-zero 64-bit memory stores (`Op.store .b8 _ (Expr.imm 0#64)`) in a lifted `Lfundef`. -/
def countZeroStores (fd : Lfundef (Op Reg) Reg) : Nat :=
  fd.body.foldl (fun acc ins =>
    match ins with
    | .Lopn (.store _ _ (.imm 0#64)) => acc + 1
    | _ => acc) 0

/-- 1. Hardened constant-time `Fe.ctEq` is reported free of secret branches/addresses, with zero
       secret stack spills. It makes no calls, so nothing is trusted. -/
theorem hardened_fecteq_clean_and_zero_spill :
    ∃ fd, HardenedFeCtEq.program.lift[0]? = some fd ∧
      (checkFundef fd feBinarySpec).isTimingClean = true ∧
      (checkFundef fd feBinarySpec).liveSecretSlotsAtCall = [] ∧
      (checkFundef fd feBinarySpec).unwipedSecretSlotsAtRet = [] := by
  refine ⟨HardenedFeCtEq.f0, HardenedFeCtEq.f0_eq, ?_, ?_, ?_⟩ <;> decide +kernel

/-- 2. Hardened `Fe.add` (alloc-before-load + barrier + `zero_call_used_regs`) is reported
       timing-clean, trusting its two unresolved calls, AND eliminates the `[-64, -56]` x86-64
       shared-path stack spills completely (`[]`). -/
theorem hardened_feadd_clean_and_zero_spill :
    ∃ fd, HardenedFeAdd.program.lift[0]? = some fd ∧
      (checkFundef fd feBinarySpecTrusting).isTimingClean = true ∧
      (checkFundef fd feBinarySpecTrusting).liveSecretSlotsAtCall = [] ∧
      (checkFundef fd feBinarySpecTrusting).unwipedSecretSlotsAtRet = [] := by
  refine ⟨HardenedFeAdd.f0, HardenedFeAdd.f0_eq, ?_, ?_, ?_⟩ <;> decide +kernel

/-- 3a. With `memzero_explicit`'s inline-asm memory barrier, `-O3` retains the 32-byte payload wipe stores
        before calling `lean_free_small_object` (`countZeroStores > 0`). -/
theorem hardened_fewipe_retains_stores :
    ∃ fd, HardenedFeWipe.program.lift[0]? = some fd ∧
      decide (countZeroStores fd ≥ 4) = true := by
  refine ⟨HardenedFeWipe.f0, HardenedFeWipe.f0_eq, ?_⟩
  decide +kernel

/-- 3b. Negative control: without the memory barrier, Clang `-O3` Dead Store Elimination deletes the
        entire 32-byte `memset` before `free` (`countZeroStores fd == 0`). -/
theorem naive_fewipe_dse_eliminated :
    ∃ fd, HardenedFeWipeDse.program.lift[0]? = some fd ∧
      countZeroStores fd = 0 := by
  refine ⟨HardenedFeWipeDse.f0, HardenedFeWipeDse.f0_eq, ?_⟩
  decide +kernel

def liftedFeCtEq (a b : SecpCt.Fe) : Bool :=
  let v0 : UInt64 := a.a0
  let v1 : UInt64 := a.a1
  let v2 : UInt64 := a.a2
  let v3 : UInt64 := a.a3
  let v4 : UInt64 := b.a0
  let v5 : UInt64 := b.a1
  let v6 : UInt64 := b.a2
  let v7 : UInt64 := b.a3
  let v8 : UInt64 := (v4 ^^^ v0)
  let v9 : UInt64 := (v5 ^^^ v1)
  let v10 : UInt64 := (v6 ^^^ v2)
  let v11 : UInt64 := (v7 ^^^ v3)
  let v12 : UInt64 := (v9 ||| v8)
  let v13 : UInt64 := (v11 ||| v10)
  let v14 : UInt64 := (v13 ||| v12)
  let v15 : UInt64 := (v14 &&& v14)
  let v16 : UInt64 := (rtUlt64 v15 (0x1 : UInt64))
  (v16 &&& (0x1 : UInt64)) != (0x0 : UInt64)

def liftedFeAddZeroSpill (a b : SecpCt.Fe) : SecpCt.Fe :=
  let v0 : UInt64 := a.a0
  let v1 : UInt64 := a.a1
  let v2 : UInt64 := a.a2
  let v3 : UInt64 := a.a3
  let v4 : UInt64 := b.a0
  let v5 : UInt64 := b.a1
  let v6 : UInt64 := b.a2
  let v7 : UInt64 := b.a3
  let v8 : UInt64 := (v4 + v0)
  let v9 : UInt64 := (v4 &&& v0)
  let v10 : UInt64 := (v4 ||| v0)
  let v11 : UInt64 := (~~~v8)
  let v12 : UInt64 := (v11 &&& v10)
  let v13 : UInt64 := (v12 ||| v9)
  let v14 : UInt64 := (v13 >>> (0x3f : UInt64))
  let v15 : UInt64 := (v14 + v5)
  let v16 : UInt64 := (v15 + v1)
  let v17 : UInt64 := (v5 &&& v1)
  let v18 : UInt64 := (v5 ||| v1)
  let v19 : UInt64 := (~~~v16)
  let v20 : UInt64 := (v19 &&& v18)
  let v21 : UInt64 := (v20 ||| v17)
  let v22 : UInt64 := (v21 >>> (0x3f : UInt64))
  let v23 : UInt64 := (v22 + v6)
  let v24 : UInt64 := (v23 + v2)
  let v25 : UInt64 := (v6 &&& v2)
  let v26 : UInt64 := (v6 ||| v2)
  let v27 : UInt64 := (~~~v24)
  let v28 : UInt64 := (v27 &&& v26)
  let v29 : UInt64 := (v28 ||| v25)
  let v30 : UInt64 := (v29 >>> (0x3f : UInt64))
  let v31 : UInt64 := (v30 + v7)
  let v32 : UInt64 := (v31 + v3)
  let v33 : UInt64 := (v7 &&& v3)
  let v34 : UInt64 := (v7 ||| v3)
  let v35 : UInt64 := (~~~v32)
  let v36 : UInt64 := (v35 &&& v34)
  let v37 : UInt64 := (v36 ||| v33)
  let v38 : UInt64 := (v37 >>> (0x3f : UInt64))
  let v39 : UInt64 := ((0x0 : UInt64) - v38)
  let v40 : UInt64 := (v39 &&& (0x1000003d1 : UInt64))
  let v41 : UInt64 := (v40 + v8)
  let v42 : UInt64 := (~~~v41)
  let v43 : UInt64 := (v42 &&& v8)
  let v44 : UInt64 := (v43 >>> (0x3f : UInt64))
  let v45 : UInt64 := (v44 + v16)
  let v46 : UInt64 := (~~~v45)
  let v47 : UInt64 := (v46 &&& v16)
  let v48 : UInt64 := (v47 >>> (0x3f : UInt64))
  let v49 : UInt64 := (v48 + v24)
  let v50 : UInt64 := (~~~v49)
  let v51 : UInt64 := (v50 &&& v24)
  let v52 : UInt64 := (v51 >>> (0x3f : UInt64))
  let v53 : UInt64 := (v52 + v32)
  let v54 : UInt64 := ((0x1000003d1 : UInt64) + v41)
  let v55 : UInt64 := ((0xfffffffefffffc2e : UInt64) - v41)
  let v56 : UInt64 := (v55 &&& v41)
  let v57 : UInt64 := (v56 >>> (0x3f : UInt64))
  let v58 : UInt64 := (v57 + v45)
  let v59 : UInt64 := (~~~v58)
  let v60 : UInt64 := (v59 &&& v45)
  let v61 : UInt64 := (v60 >>> (0x3f : UInt64))
  let v62 : UInt64 := (v61 + v49)
  let v63 : UInt64 := (~~~v62)
  let v64 : UInt64 := (v63 &&& v49)
  let v65 : UInt64 := (v64 >>> (0x3f : UInt64))
  let v66 : UInt64 := (v65 + v53)
  let v67 : UInt64 := (~~~v66)
  let v68 : UInt64 := (v67 &&& v53)
  let v69 : UInt64 := (v68 >>> (0x3f : UInt64))
  let v70 : UInt64 := ((0x0 : UInt64) - v69)
  let v71 : UInt64 := (v54 &&& v70)
  let v72 : UInt64 := (v69 - (0x1 : UInt64))
  let v73 : UInt64 := (v41 &&& v72)
  let v74 : UInt64 := (v73 ||| v71)
  let v75 : UInt64 := (v58 &&& v70)
  let v76 : UInt64 := (v45 &&& v72)
  let v77 : UInt64 := (v76 ||| v75)
  let v78 : UInt64 := (v62 &&& v70)
  let v79 : UInt64 := (v49 &&& v72)
  let v80 : UInt64 := (v79 ||| v78)
  let v81 : UInt64 := (v70 &&& v66)
  let v82 : UInt64 := (v72 &&& v53)
  let v83 : UInt64 := (v82 ||| v81)
  SecpCt.Fe.mk v74 v77 v80 v83

private theorem fe_ext {x y : SecpCt.Fe}
    (h0 : x.a0 = y.a0) (h1 : x.a1 = y.a1) (h2 : x.a2 = y.a2) (h3 : x.a3 = y.a3) : x = y := by
  cases x; cases y; simp_all

set_option maxHeartbeats 1600000 in
theorem lifted_fecteq_iff_same (a b : SecpCt.Fe) :
    liftedFeCtEq a b = SecpCt.Fe.same a b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  simp only [liftedFeCtEq, SecpCt.Fe.same, rtUlt64, bne]
  bv_decide

set_option maxHeartbeats 1600000 in
theorem lifted_feadd_zerospill_eq (a b : SecpCt.Fe) :
    liftedFeAddZeroSpill a b = SecpCt.Fe.add a b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  apply fe_ext <;>
  · simp only [liftedFeAddZeroSpill, SecpCt.Fe.add, SecpCt.Fe.canon, SecpCt.Fe.c,
      SecpCt.adc, SecpCt.carryOf, SecpCt.mask, SecpCt.select]
    bv_decide

end SiloAsm.HardenedProofs

#print axioms SiloAsm.HardenedProofs.hardened_fecteq_clean_and_zero_spill
#print axioms SiloAsm.HardenedProofs.hardened_feadd_clean_and_zero_spill
#print axioms SiloAsm.HardenedProofs.hardened_fewipe_retains_stores
#print axioms SiloAsm.HardenedProofs.naive_fewipe_dse_eliminated
