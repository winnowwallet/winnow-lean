/-
  SiloAsm.HardenedFeWipeDse.Code

  Written by `decompile --to lean`. Do not edit: the theorems below check it.
-/

import Tools.ToLean

namespace SiloAsm.HardenedFeWipeDse

open Lprog Lprog.X86 Tools.Program Tools.ToLean

-- data for the kernel, not code to run: the code generator does not take terms this large
noncomputable section

def c0 : List Nat :=
    [80, 232, 175, 255, 255, 255, 184, 1, 0, 0, 0, 89, 195]
def t0 : List Nat := []

def code : List (String × Nat × List Nat × List Nat) := [
  ("lean_secpct_wipe_fe_naive_dse", 16842832, c0, t0)]

def entry : Nat := 16842832

def memory : List Nat :=
    [16842832, 124130464724150352, 16842840, 839011794944]

-- the input is the ELF's: `code_eq_elf`, `entry_eq_elf`, `memory_eq_elf`, checked when this module
-- is built; and `program`, the program the input makes by the builder of the ELF's instruction
-- set, as `decompile` lifts it
check_elf_input code entry memory "../roundtrip/hardened/hardened_fewipe_dse.elf"

end

end SiloAsm.HardenedFeWipeDse
