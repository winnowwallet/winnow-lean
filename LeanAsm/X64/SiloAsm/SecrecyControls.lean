/-
  SiloAsm.SecrecyControls

  Negative controls for `SiloAsm.Secrecy`: small `Lprog` functions that each branch on a limb
  of a secret field element, reached by a different route, or do something the analysis cannot
  follow. The checker must report every one of
  them as not clean. The first is the plain case; the other five are the routes by which an
  earlier version of the checker lost track of the secret and reported "clean" (winnow-lean#159).

  If a change to the checker makes any of these theorems fail, the checker has started to accept
  a program that leaks.
-/

import SiloAsm.Secrecy
import Lean.Elab.Command
import Lean.Util.CollectAxioms

namespace SiloAsm.SecrecyControls

open Lprog Lprog.X86 SiloAsm.Secrecy

/-- `rdi` points to a field element; everything else is public. -/
def spec : FnSecretSpec := { rdi := .objPtr ObjShape.fe }

/-- The same, also assuming unresolved calls are well-behaved runtime helpers. -/
def specTrusting : FnSecretSpec := { spec with trustUnresolvedCalls := true }

def mk (name : String) (body : Lcmd (Op Reg) Reg) : Lfundef (Op Reg) Reg :=
  { name := name, addr := 0, body := body }

/-- Load the limb at `[rdi+8]` and branch on it. -/
def direct : Lfundef (Op Reg) Reg := mk "direct"
  [ .Lopn (.load .rax .b8 false (.bin .add (.reg .rdi) (.imm 8))),
    .Lcond (.reg .rax) 1, .Llabel .internal 1, .Lret ]

/-- The same limb read as `[rdi + (rcx*8 + 8)]` with a public index `rcx`. -/
def indexedLoad : Lfundef (Op Reg) Reg := mk "indexedLoad"
  [ .Lopn (.load .rax .b8 false
      (.bin .add (.reg .rdi) (.bin .add (.bin .mul (.reg .rcx) (.imm 8)) (.imm 8)))),
    .Lcond (.reg .rax) 1, .Llabel .internal 1, .Lret ]

/-- Spill the limb to `[rsp-8]`, overwrite one byte of the slot with a public value, reload all
    eight bytes and branch. -/
def narrowStore : Lfundef (Op Reg) Reg := mk "narrowStore"
  [ .Lopn (.load .rax .b8 false (.bin .add (.reg .rdi) (.imm 8))),
    .Lopn (.store .b8 (.bin .add (.reg .rsp) (.imm (-8))) (.reg .rax)),
    .Lopn (.store .b1 (.bin .add (.reg .rsp) (.imm (-8))) (.imm 0)),
    .Lopn (.load .rdx .b8 false (.bin .add (.reg .rsp) (.imm (-8)))),
    .Lcond (.reg .rdx) 1, .Llabel .internal 1, .Lret ]

/-- As `narrowStore`, but the public byte is written into the middle of the slot and the reload
    starts there, so it overlaps the secret slot without sharing its offset. -/
def overlappingStore : Lfundef (Op Reg) Reg := mk "overlappingStore"
  [ .Lopn (.load .rax .b8 false (.bin .add (.reg .rdi) (.imm 8))),
    .Lopn (.store .b8 (.bin .add (.reg .rsp) (.imm (-16))) (.reg .rax)),
    .Lopn (.store .b1 (.bin .add (.reg .rsp) (.imm (-12))) (.imm 0)),
    .Lopn (.load .rdx .b8 false (.bin .add (.reg .rsp) (.imm (-12)))),
    .Lcond (.reg .rdx) 1, .Llabel .internal 1, .Lret ]

/-- Call a function the analysis cannot see, passing the secret pointer, and branch on what it
    returns. -/
def callReturn : Lfundef (Op Reg) Reg := mk "callReturn"
  [ .Lcall 0 (.direct 7), .Lcond (.reg .rax) 1, .Llabel .internal 1, .Lret ]

/-- Copy the pointer through a subtraction of a public register, read a limb through the copy
    and branch. -/
def pointerArithmetic : Lfundef (Op Reg) Reg := mk "pointerArithmetic"
  [ .Lopn (.set .rbx (.bin .sub (.reg .rdi) (.reg .rcx))),
    .Lopn (.load .rax .b8 false (.bin .add (.reg .rbx) (.imm 8))),
    .Lcond (.reg .rax) 1, .Llabel .internal 1, .Lret ]

/-- Store the limb through an untracked pointer `rsi`, reload it and branch. -/
def untrackedStore : Lfundef (Op Reg) Reg := mk "untrackedStore"
  [ .Lopn (.load .rax .b8 false (.bin .add (.reg .rdi) (.imm 8))),
    .Lopn (.store .b8 (.reg .rsi) (.reg .rax)),
    .Lopn (.load .rdx .b8 false (.reg .rsi)),
    .Lcond (.reg .rdx) 1, .Llabel .internal 1, .Lret ]

/-- Store the limb into the object's own header and branch on the header. -/
def headerStore : Lfundef (Op Reg) Reg := mk "headerStore"
  [ .Lopn (.load .rax .b8 false (.bin .add (.reg .rdi) (.imm 8))),
    .Lopn (.store .b8 (.reg .rdi) (.reg .rax)),
    .Lopn (.load .rdx .b8 false (.reg .rdi)),
    .Lcond (.reg .rdx) 1, .Llabel .internal 1, .Lret ]

theorem direct_flagged :
    (checkFundef direct spec).leaks = [.secretBranch 1 1] := by decide +kernel

theorem indexedLoad_flagged :
    (checkFundef indexedLoad spec).leaks = [.secretBranch 1 1] := by decide +kernel

theorem narrowStore_flagged :
    (checkFundef narrowStore spec).leaks = [.secretBranch 4 1] := by decide +kernel

theorem overlappingStore_flagged :
    (checkFundef overlappingStore spec).leaks = [.secretBranch 4 1] := by decide +kernel

theorem callReturn_flagged :
    (checkFundef callReturn spec).leaks = [.secretBranch 1 1] ∧
    (checkFundef callReturn spec).unknowns = [.unresolvedCall 0] := by decide +kernel

theorem pointerArithmetic_flagged :
    (checkFundef pointerArithmetic spec).leaks = [.secretBranch 2 1] := by decide +kernel

theorem untrackedStore_flagged :
    (checkFundef untrackedStore spec).leaks = [.secretBranch 3 1] ∧
    (checkFundef untrackedStore spec).unknowns = [.untrackedSecretStore 1] := by decide +kernel

theorem headerStore_not_clean :
    (checkFundef headerStore spec).unknowns = [.headerSecretStore 1] := by decide +kernel

/-- None of them is clean. -/
theorem all_controls_not_clean :
    [direct, indexedLoad, narrowStore, overlappingStore, callReturn, pointerArithmetic,
      untrackedStore, headerStore].all
        (fun fd => !(checkFundef fd spec).isTimingClean) = true := by decide +kernel

/-- A call to a function the analysis cannot see, whose result is not used. Nothing leaks that
    the analysis can name; it must still not be called clean. -/
def bareCall : Lfundef (Op Reg) Reg := mk "bareCall"
  [ .Lcall 0 (.direct 7), .Lret ]

theorem bareCall_unknown_only :
    (checkFundef bareCall spec).leaks = [] ∧
    (checkFundef bareCall spec).unknowns = [.unresolvedCall 0] ∧
    (checkFundef bareCall spec).isTimingClean = false := by decide +kernel

/-! ## Through the entry point the audit tool uses

`secrecy-audit` calls `checkProgFn`, which follows direct calls. Each control is put behind a
caller that does nothing but call it: whatever is wrong with the callee, leak or unknown, must
make the caller not clean. An earlier version passed a callee's leaks up and dropped its
unknowns, so `headerStore` behind a call was reported clean. -/

/-- Passes `rdi` on to function 1 and returns. -/
def caller : Lfundef (Op Reg) Reg := mk "caller" [ .Lcall 0 (.direct 1), .Lret ]

def behindACall (fd : Lfundef (Op Reg) Reg) : Lprog (Op Reg) Reg := [caller, fd]

theorem controls_not_clean_behind_a_call :
    [direct, indexedLoad, narrowStore, overlappingStore, callReturn, pointerArithmetic,
      untrackedStore, headerStore, bareCall].all
        (fun fd => !(checkProgFn (behindACall fd) 0 spec 8).isTimingClean) = true := by
  decide +kernel

theorem headerStore_unknown_reaches_caller :
    (checkProgFn (behindACall headerStore) 0 spec 8).unknowns = [.headerSecretStore 1] := by
  decide +kernel

/-- When the call depth runs out, the call is unresolved, and that is reported. -/
theorem depth_exhausted_is_not_clean :
    (checkProgFn (behindACall direct) 0 spec 0).isTimingClean = false := by decide +kernel

/-- `trustUnresolvedCalls` is an assumption, and this is what it costs: with it set, `callReturn`
    is reported clean although it leaks. Set it only for call sites that have been read. -/
theorem callReturn_clean_when_trusting :
    (checkFundef callReturn specTrusting).isTimingClean = true := by decide +kernel

/-! The controls stand only while these theorems exist and rest on nothing unproved. Removing
one breaks this list; proving one by `sorry` or an axiom fails it. -/
open Lean Elab Command in
run_cmd do
  for n in [``direct_flagged, ``indexedLoad_flagged, ``narrowStore_flagged,
      ``overlappingStore_flagged, ``callReturn_flagged, ``pointerArithmetic_flagged,
      ``untrackedStore_flagged, ``headerStore_not_clean, ``all_controls_not_clean,
      ``bareCall_unknown_only, ``controls_not_clean_behind_a_call,
      ``headerStore_unknown_reaches_caller, ``depth_exhausted_is_not_clean,
      ``callReturn_clean_when_trusting] do
    for a in ← liftCoreM (collectAxioms n) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "{n} depends on {a}"

end SiloAsm.SecrecyControls
