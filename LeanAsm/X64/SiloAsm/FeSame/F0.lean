/-
  SiloAsm.FeSame.F0

  Written by `decompile --to lean`. Do not edit: the theorems below check it.
-/

import SiloAsm.FeSame.Code

namespace SiloAsm.FeSame

open Lprog Lprog.X86 Tools.Program Tools.ToLean

-- data for the kernel, not code to run: the code generator does not take terms this large
noncomputable section

def f0_0 : Lcmd (Op Reg) Reg :=
  [LinstrR.Llabel (LabelKind.internal) 0, LinstrR.Lopn
  (Op.load
    (Reg.t5)
    (Width.b8)
    false
    (Expr.bin (BinOp.add) (Expr.reg (Reg.rdi)) (Expr.imm 0x0000000000000008#64))), LinstrR.Lopn (Op.set (Reg.rax) (Expr.reg (Reg.t5))), LinstrR.Llabel (LabelKind.internal) 1, LinstrR.Lopn
  (Op.load
    (Reg.t5)
    (Width.b8)
    false
    (Expr.bin (BinOp.add) (Expr.reg (Reg.rsi)) (Expr.imm 0x0000000000000008#64))), LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.sub) (Expr.reg (Reg.rax)) (Expr.reg (Reg.t5)))), LinstrR.Lopn
  (Op.set
    (Reg.zf)
    (Expr.bin (BinOp.ult) (Expr.reg (Reg.t0)) (Expr.imm 0x0000000000000001#64))), LinstrR.Llabel (LabelKind.internal) 2, LinstrR.Lcond (LOperand.cmp "eq" (LOperand.reg (Reg.zf)) (LOperand.imm 0)) 14, LinstrR.Llabel (LabelKind.internal) 3, LinstrR.Lopn
  (Op.load
    (Reg.t5)
    (Width.b8)
    false
    (Expr.bin (BinOp.add) (Expr.reg (Reg.rdi)) (Expr.imm 0x0000000000000010#64))), LinstrR.Lopn (Op.set (Reg.rcx) (Expr.reg (Reg.t5))), LinstrR.Llabel (LabelKind.internal) 4, LinstrR.Lopn (Op.set (Reg.rax) (Expr.imm 0x0000000000000000#64)), LinstrR.Llabel (LabelKind.internal) 5, LinstrR.Lopn
  (Op.load
    (Reg.t5)
    (Width.b8)
    false
    (Expr.bin (BinOp.add) (Expr.reg (Reg.rsi)) (Expr.imm 0x0000000000000010#64))), LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.sub) (Expr.reg (Reg.rcx)) (Expr.reg (Reg.t5)))), LinstrR.Lopn
  (Op.set
    (Reg.cf)
    (Expr.bin (BinOp.ult) (Expr.reg (Reg.rcx)) (Expr.reg (Reg.t5)))), LinstrR.Lopn
  (Op.set
    (Reg.ovf)
    (Expr.bin
      (BinOp.and)
      (Expr.bin
        (BinOp.lshr)
        (Expr.bin
          (BinOp.and)
          (Expr.bin (BinOp.xor) (Expr.reg (Reg.rcx)) (Expr.reg (Reg.t5)))
          (Expr.bin (BinOp.xor) (Expr.reg (Reg.rcx)) (Expr.reg (Reg.t0))))
        (Expr.imm 0x000000000000003f#64))
      (Expr.imm 0x0000000000000001#64))), LinstrR.Lopn
  (Op.set
    (Reg.zf)
    (Expr.bin (BinOp.ult) (Expr.reg (Reg.t0)) (Expr.imm 0x0000000000000001#64))), LinstrR.Lopn
  (Op.set
    (Reg.sf)
    (Expr.bin
      (BinOp.and)
      (Expr.bin (BinOp.lshr) (Expr.reg (Reg.t0)) (Expr.imm 0x000000000000003f#64))
      (Expr.imm 0x0000000000000001#64))), LinstrR.Lopn (Op.set (Reg.pf) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 6, LinstrR.Lcond (LOperand.cmp "eq" (LOperand.reg (Reg.zf)) (LOperand.imm 0)) 13, LinstrR.Llabel (LabelKind.internal) 7, LinstrR.Lopn
  (Op.load
    (Reg.t5)
    (Width.b8)
    false
    (Expr.bin (BinOp.add) (Expr.reg (Reg.rsi)) (Expr.imm 0x0000000000000018#64))), LinstrR.Lopn (Op.set (Reg.rcx) (Expr.reg (Reg.t5))), LinstrR.Llabel (LabelKind.internal) 8, LinstrR.Lopn
  (Op.load
    (Reg.t4)
    (Width.b8)
    false
    (Expr.bin (BinOp.add) (Expr.reg (Reg.rdi)) (Expr.imm 0x0000000000000018#64))), LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.sub) (Expr.reg (Reg.t4)) (Expr.reg (Reg.rcx)))), LinstrR.Lopn
  (Op.set
    (Reg.cf)
    (Expr.bin (BinOp.ult) (Expr.reg (Reg.t4)) (Expr.reg (Reg.rcx)))), LinstrR.Lopn
  (Op.set
    (Reg.ovf)
    (Expr.bin
      (BinOp.and)
      (Expr.bin
        (BinOp.lshr)
        (Expr.bin
          (BinOp.and)
          (Expr.bin (BinOp.xor) (Expr.reg (Reg.t4)) (Expr.reg (Reg.rcx)))
          (Expr.bin (BinOp.xor) (Expr.reg (Reg.t4)) (Expr.reg (Reg.t0))))
        (Expr.imm 0x000000000000003f#64))
      (Expr.imm 0x0000000000000001#64))), LinstrR.Lopn
  (Op.set
    (Reg.zf)
    (Expr.bin (BinOp.ult) (Expr.reg (Reg.t0)) (Expr.imm 0x0000000000000001#64))), LinstrR.Lopn
  (Op.set
    (Reg.sf)
    (Expr.bin
      (BinOp.and)
      (Expr.bin (BinOp.lshr) (Expr.reg (Reg.t0)) (Expr.imm 0x000000000000003f#64))
      (Expr.imm 0x0000000000000001#64))), LinstrR.Lopn (Op.set (Reg.pf) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 9, LinstrR.Lcond (LOperand.cmp "eq" (LOperand.reg (Reg.zf)) (LOperand.imm 0)) 13, LinstrR.Llabel (LabelKind.internal) 10, LinstrR.Lopn
  (Op.load
    (Reg.t5)
    (Width.b8)
    false
    (Expr.bin (BinOp.add) (Expr.reg (Reg.rsi)) (Expr.imm 0x0000000000000020#64))), LinstrR.Lopn (Op.set (Reg.rax) (Expr.reg (Reg.t5))), LinstrR.Llabel (LabelKind.internal) 11, LinstrR.Lopn
  (Op.load
    (Reg.t4)
    (Width.b8)
    false
    (Expr.bin (BinOp.add) (Expr.reg (Reg.rdi)) (Expr.imm 0x0000000000000020#64))), LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.sub) (Expr.reg (Reg.t4)) (Expr.reg (Reg.rax)))), LinstrR.Lopn
  (Op.set
    (Reg.cf)
    (Expr.bin (BinOp.ult) (Expr.reg (Reg.t4)) (Expr.reg (Reg.rax)))), LinstrR.Lopn
  (Op.set
    (Reg.ovf)
    (Expr.bin
      (BinOp.and)
      (Expr.bin
        (BinOp.lshr)
        (Expr.bin
          (BinOp.and)
          (Expr.bin (BinOp.xor) (Expr.reg (Reg.t4)) (Expr.reg (Reg.rax)))
          (Expr.bin (BinOp.xor) (Expr.reg (Reg.t4)) (Expr.reg (Reg.t0))))
        (Expr.imm 0x000000000000003f#64))
      (Expr.imm 0x0000000000000001#64))), LinstrR.Lopn
  (Op.set
    (Reg.zf)
    (Expr.bin (BinOp.ult) (Expr.reg (Reg.t0)) (Expr.imm 0x0000000000000001#64))), LinstrR.Lopn
  (Op.set
    (Reg.sf)
    (Expr.bin
      (BinOp.and)
      (Expr.bin (BinOp.lshr) (Expr.reg (Reg.t0)) (Expr.imm 0x000000000000003f#64))
      (Expr.imm 0x0000000000000001#64))), LinstrR.Lopn (Op.set (Reg.pf) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 12, LinstrR.Lopn
  (Op.set
    (Reg.rax)
    (Expr.bin
      (BinOp.or)
      (Expr.bin
        (BinOp.and)
        (Expr.reg (Reg.rax))
        (Expr.un (UnOp.not) (Expr.imm 0x00000000000000ff#64)))
      (Expr.reg (Reg.zf)))), LinstrR.Llabel (LabelKind.internal) 13, LinstrR.Lopn (Op.load (Reg.ra) (Width.b8) false (Expr.reg (Reg.rsp))), LinstrR.Lret, LinstrR.Llabel (LabelKind.internal) 14, LinstrR.Lopn (Op.set (Reg.t0) (Expr.imm 0x0000000000000000#64)), LinstrR.Lopn (Op.set (Reg.cf) (Expr.imm 0x0000000000000000#64)), LinstrR.Lopn (Op.set (Reg.ovf) (Expr.imm 0x0000000000000000#64)), LinstrR.Lopn (Op.set (Reg.zf) (Expr.imm 0x0000000000000001#64)), LinstrR.Lopn (Op.set (Reg.sf) (Expr.imm 0x0000000000000000#64)), LinstrR.Lopn (Op.set (Reg.pf) (Expr.imm 0x0000000000000000#64)), LinstrR.Lopn (Op.set (Reg.rax) (Expr.imm 0x0000000000000000#64)), LinstrR.Llabel (LabelKind.internal) 15, LinstrR.Lopn (Op.load (Reg.ra) (Width.b8) false (Expr.reg (Reg.rsp))), LinstrR.Lret, LinstrR.Labort]

/-- The function "lp_winnow_SecpCt_Fe_same", lifted. -/
def f0 : Lfundef (Op Reg) Reg :=
  { name := "lp_winnow_SecpCt_Fe_same", addr := 16867088, depth := 0,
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

end SiloAsm.FeSame
