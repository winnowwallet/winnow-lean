/-
  SiloAsm.HardenedFeWipe.Code

  Written by `decompile --to lean`. Do not edit: the theorems below check it.
-/

import Tools.ToLean

namespace SiloAsm.HardenedFeWipe

open Lprog Lprog.X86 Tools.Program Tools.ToLean

-- data for the kernel, not code to run: the code generator does not take terms this large
noncomputable section

def c0 : List Nat :=
    [80, 72, 141, 71, 8, 72, 199, 71, 32, 0, 0, 0, 0, 72, 199, 71, 24, 0, 0, 0, 0, 72, 199, 71, 16, 0, 0, 0, 0, 72, 199, 71, 8, 0, 0, 0, 0, 232, 203, 255, 255, 255, 184, 1, 0, 0, 0, 89, 195]
def t0 : List Nat := []

def code : List (String × Nat × List Nat × List Nat) := [
  ("lean_secpct_wipe_fe", 16842768, c0, t0)]

def entry : Nat := 16842768

def memory : List Nat :=
    [16842768, 5172181897455683664, 16842776, 5172181861895503904, 16842784, 5172181861895503896, 16842792, 5172181861895503888, 16842800, 18432080986641530888, 16842808, 6413125869404487679, 16842816, 195]

-- the input is the ELF's: `code_eq_elf`, `entry_eq_elf`, `memory_eq_elf`, checked when this module
-- is built; and `program`, the program the input makes by the builder of the ELF's instruction
-- set, as `decompile` lifts it
check_elf_input code entry memory "../roundtrip/hardened/hardened_fewipe.elf"

end

end SiloAsm.HardenedFeWipe
