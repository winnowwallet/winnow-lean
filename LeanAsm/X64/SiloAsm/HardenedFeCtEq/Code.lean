/-
  SiloAsm.HardenedFeCtEq.Code

  Written by `decompile --to lean`. Do not edit: the theorems below check it.
-/

import Tools.ToLean

namespace SiloAsm.HardenedFeCtEq

open Lprog Lprog.X86 Tools.Program Tools.ToLean

-- data for the kernel, not code to run: the code generator does not take terms this large
noncomputable section

def c0 : List Nat :=
    [72, 139, 70, 8, 72, 139, 78, 16, 72, 139, 86, 24, 72, 139, 118, 32, 72, 51, 71, 8, 72, 51, 79, 16, 72, 51, 87, 24, 72, 51, 119, 32, 72, 9, 193, 72, 9, 214, 72, 9, 206, 49, 192, 72, 133, 246, 15, 148, 192, 49, 201, 49, 255, 49, 210, 49, 246, 195]
def t0 : List Nat := []

def code : List (String × Nat × List Nat × List Nat) := [
  ("l_Hardened_feCtEq", 16842976, c0, t0)]

def entry : Nat := 16842976

def memory : List Nat :=
    [16842976, 1175029694283025224, 16842984, 2339210198227782472, 16842992, 1175214412236534600, 16843000, 2339394916181291848, 16843008, 669019880028178760, 16843016, 10669017094575632846, 16843024, 3589986825089397184, 16843032, 50166]

-- the input is the ELF's: `code_eq_elf`, `entry_eq_elf`, `memory_eq_elf`, checked when this module
-- is built; and `program`, the program the input makes by the builder of the ELF's instruction
-- set, as `decompile` lifts it
check_elf_input code entry memory "../roundtrip/hardened/hardened_fecteq.elf"

end

end SiloAsm.HardenedFeCtEq
