/-
  SiloAsm.FeSame.Code

  Written by `decompile --to lean`. Do not edit: the theorems below check it.
-/

import Tools.ToLean

namespace SiloAsm.FeSame

open Lprog Lprog.X86 Tools.Program Tools.ToLean

-- data for the kernel, not code to run: the code generator does not take terms this large
noncomputable section

def c0 : List Nat :=
    [72, 139, 71, 8, 72, 59, 70, 8, 117, 34, 72, 139, 79, 16, 49, 192, 72, 59, 78, 16, 117, 21, 72, 139, 78, 24, 72, 57, 79, 24, 117, 11, 72, 139, 70, 32, 72, 57, 71, 32, 15, 148, 192, 195, 49, 192, 195]
def t0 : List Nat := []

def code : List (String × Nat × List Nat × List Nat) := [
  ("lp_winnow_SecpCt_Fe_same", 16867088, c0, t0)]

def entry : Nat := 16867088

def memory : List Nat :=
    [16867088, 596229181235759944, 16867096, 13848868262966207093, 16867104, 10036295362124069704, 16867112, 825592835234863182, 16867120, 2325890714502073160, 16867128, 55098940428686351]

-- the input is the ELF's: `code_eq_elf`, `entry_eq_elf`, `memory_eq_elf`, checked when this module
-- is built; and `program`, the program the input makes by the builder of the ELF's instruction
-- set, as `decompile` lifts it
check_elf_input code entry memory "../obj/silo-x64/fesame.elf"

end

end SiloAsm.FeSame
