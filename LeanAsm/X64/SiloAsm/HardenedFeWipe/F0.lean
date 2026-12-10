/-
  SiloAsm.HardenedFeWipe.F0

  Written by `decompile --to lean`. Do not edit: the theorems below check it.
-/

import SiloAsm.HardenedFeWipe.Code

namespace SiloAsm.HardenedFeWipe

open Lprog Lprog.X86 Tools.Program Tools.ToLean

-- data for the kernel, not code to run: the code generator does not take terms this large
noncomputable section

def f0_0 : Lcmd (Op Reg) Reg :=
  [LinstrR.Llabel (LabelKind.internal) 0, LinstrR.Lopn (Op.set (Reg.t0) (Expr.reg (Reg.rax))), LinstrR.Lopn
  (Op.set
    (Reg.rsp)
    (Expr.bin (BinOp.sub) (Expr.reg (Reg.rsp)) (Expr.imm 0x0000000000000008#64))), LinstrR.Lopn
  (Op.store (Width.b8) (Expr.reg (Reg.rsp)) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 1, LinstrR.Lopn
  (Op.set
    (Reg.rax)
    (Expr.bin (BinOp.add) (Expr.reg (Reg.rdi)) (Expr.imm 0x0000000000000008#64))), LinstrR.Llabel (LabelKind.internal) 2, LinstrR.Lopn
  (Op.store
    (Width.b8)
    (Expr.bin (BinOp.add) (Expr.reg (Reg.rdi)) (Expr.imm 0x0000000000000020#64))
    (Expr.imm 0x0000000000000000#64)), LinstrR.Llabel (LabelKind.internal) 3, LinstrR.Lopn
  (Op.store
    (Width.b8)
    (Expr.bin (BinOp.add) (Expr.reg (Reg.rdi)) (Expr.imm 0x0000000000000018#64))
    (Expr.imm 0x0000000000000000#64)), LinstrR.Llabel (LabelKind.internal) 4, LinstrR.Lopn
  (Op.store
    (Width.b8)
    (Expr.bin (BinOp.add) (Expr.reg (Reg.rdi)) (Expr.imm 0x0000000000000010#64))
    (Expr.imm 0x0000000000000000#64)), LinstrR.Llabel (LabelKind.internal) 5, LinstrR.Lopn
  (Op.store
    (Width.b8)
    (Expr.bin (BinOp.add) (Expr.reg (Reg.rdi)) (Expr.imm 0x0000000000000008#64))
    (Expr.imm 0x0000000000000000#64)), LinstrR.Llabel (LabelKind.internal) 6, LinstrR.Labort, LinstrR.Llabel (LabelKind.internal) 7, LinstrR.Lopn (Op.set (Reg.rax) (Expr.imm 0x0000000000000001#64)), LinstrR.Llabel (LabelKind.internal) 8, LinstrR.Lopn (Op.load (Reg.t0) (Width.b8) false (Expr.reg (Reg.rsp))), LinstrR.Lopn
  (Op.set
    (Reg.rsp)
    (Expr.bin (BinOp.add) (Expr.reg (Reg.rsp)) (Expr.imm 0x0000000000000008#64))), LinstrR.Lopn (Op.set (Reg.rcx) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 9, LinstrR.Lopn (Op.load (Reg.ra) (Width.b8) false (Expr.reg (Reg.rsp))), LinstrR.Lret, LinstrR.Labort]

/-- The function "lean_secpct_wipe_fe", lifted. -/
def f0 : Lfundef (Op Reg) Reg :=
  { name := "lean_secpct_wipe_fe", addr := 16842768, depth := 0,
    body := List.flatten [f0_0] }

theorem f0_head : program.lift[0]?.map (fun g => (g.name, g.addr, g.depth)) =
    some (f0.name, f0.addr, f0.depth) := by
  decide +kernel

theorem f0_parts : program.lift[0]?.map (fun g => chunks chunk g.body) =
    some [f0_0] := by
  decide +kernel

/-- **`f0` is the lift of the ELF's code.** -/
theorem f0_eq : program.lift[0]? = some f0 :=
  getElem?_eq_of_chunks f0_head f0_parts rfl

end

end SiloAsm.HardenedFeWipe
