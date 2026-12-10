/-
  SiloAsm.SecrecyControls

  Negative controls for `SiloAsm.Secrecy`: six small `Lprog` functions that each branch on a limb
  of a secret field element, reached by a different route. The checker must report every one of
  them as not clean. The first is the plain case; the other five are the routes by which an
  earlier version of the checker lost track of the secret and reported "clean" (winnow-lean#159).

  If a change to the checker makes any of these theorems fail, the checker has started to accept
  a program that leaks.
-/

import SiloAsm.Secrecy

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

/-- None of the eight is clean. -/
theorem all_controls_not_clean :
    [direct, indexedLoad, narrowStore, overlappingStore, callReturn, pointerArithmetic,
      untrackedStore, headerStore].all
        (fun fd => !(checkFundef fd spec).isTimingClean) = true := by decide +kernel

/-- `trustUnresolvedCalls` is an assumption, and this is what it costs: with it set, `callReturn`
    is reported clean although it leaks. Set it only for call sites that have been read. -/
theorem callReturn_clean_when_trusting :
    (checkFundef callReturn specTrusting).isTimingClean = true := by decide +kernel

end SiloAsm.SecrecyControls
