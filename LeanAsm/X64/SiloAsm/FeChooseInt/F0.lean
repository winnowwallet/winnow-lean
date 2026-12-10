/-
  SiloAsm.FeChooseInt.F0

  Written by `decompile --to lean`. Do not edit: the theorems below check it.
-/

import SiloAsm.FeChooseInt.Code

namespace SiloAsm.FeChooseInt

open Lprog Lprog.X86 Tools.Program Tools.ToLean

-- data for the kernel, not code to run: the code generator does not take terms this large
noncomputable section

def f0_0 : Lcmd (Op Reg) Reg :=
  [LinstrR.Llabel (LabelKind.internal) 0, LinstrR.Lopn (Op.set (Reg.t0) (Expr.reg (Reg.rbp))), LinstrR.Lopn
  (Op.set
    (Reg.rsp)
    (Expr.bin (BinOp.sub) (Expr.reg (Reg.rsp)) (Expr.imm 0x0000000000000008#64))), LinstrR.Lopn
  (Op.store (Width.b8) (Expr.reg (Reg.rsp)) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 1, LinstrR.Lopn (Op.set (Reg.t0) (Expr.reg (Reg.r15))), LinstrR.Lopn
  (Op.set
    (Reg.rsp)
    (Expr.bin (BinOp.sub) (Expr.reg (Reg.rsp)) (Expr.imm 0x0000000000000008#64))), LinstrR.Lopn
  (Op.store (Width.b8) (Expr.reg (Reg.rsp)) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 2, LinstrR.Lopn (Op.set (Reg.t0) (Expr.reg (Reg.r14))), LinstrR.Lopn
  (Op.set
    (Reg.rsp)
    (Expr.bin (BinOp.sub) (Expr.reg (Reg.rsp)) (Expr.imm 0x0000000000000008#64))), LinstrR.Lopn
  (Op.store (Width.b8) (Expr.reg (Reg.rsp)) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 3, LinstrR.Lopn (Op.set (Reg.t0) (Expr.reg (Reg.r13))), LinstrR.Lopn
  (Op.set
    (Reg.rsp)
    (Expr.bin (BinOp.sub) (Expr.reg (Reg.rsp)) (Expr.imm 0x0000000000000008#64))), LinstrR.Lopn
  (Op.store (Width.b8) (Expr.reg (Reg.rsp)) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 4, LinstrR.Lopn (Op.set (Reg.t0) (Expr.reg (Reg.r12))), LinstrR.Lopn
  (Op.set
    (Reg.rsp)
    (Expr.bin (BinOp.sub) (Expr.reg (Reg.rsp)) (Expr.imm 0x0000000000000008#64))), LinstrR.Lopn
  (Op.store (Width.b8) (Expr.reg (Reg.rsp)) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 5, LinstrR.Lopn (Op.set (Reg.t0) (Expr.reg (Reg.rbx))), LinstrR.Lopn
  (Op.set
    (Reg.rsp)
    (Expr.bin (BinOp.sub) (Expr.reg (Reg.rsp)) (Expr.imm 0x0000000000000008#64))), LinstrR.Lopn
  (Op.store (Width.b8) (Expr.reg (Reg.rsp)) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 6, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.sub) (Expr.reg (Reg.rsp)) (Expr.imm 0x0000000000000018#64))), LinstrR.Lopn (Op.set (Reg.rsp) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 7, LinstrR.Lopn (Op.set (Reg.rax) (Expr.reg (Reg.rdx))), LinstrR.Llabel (LabelKind.internal) 8, LinstrR.Lopn (Op.set (Reg.rbx) (Expr.reg (Reg.rdi))), LinstrR.Llabel (LabelKind.internal) 9, LinstrR.Lopn
  (Op.load
    (Reg.t5)
    (Width.b8)
    false
    (Expr.bin (BinOp.add) (Expr.reg (Reg.rsi)) (Expr.imm 0x0000000000000008#64))), LinstrR.Lopn (Op.set (Reg.r13) (Expr.reg (Reg.t5))), LinstrR.Llabel (LabelKind.internal) 10, LinstrR.Lopn
  (Op.load
    (Reg.t5)
    (Width.b8)
    false
    (Expr.bin (BinOp.add) (Expr.reg (Reg.rsi)) (Expr.imm 0x0000000000000010#64))), LinstrR.Lopn (Op.set (Reg.r12) (Expr.reg (Reg.t5))), LinstrR.Llabel (LabelKind.internal) 11, LinstrR.Lopn
  (Op.load
    (Reg.t5)
    (Width.b8)
    false
    (Expr.bin (BinOp.add) (Expr.reg (Reg.rsi)) (Expr.imm 0x0000000000000018#64))), LinstrR.Lopn (Op.set (Reg.r15) (Expr.reg (Reg.t5))), LinstrR.Llabel (LabelKind.internal) 12, LinstrR.Lopn
  (Op.load
    (Reg.t5)
    (Width.b8)
    false
    (Expr.bin (BinOp.add) (Expr.reg (Reg.rsi)) (Expr.imm 0x0000000000000020#64))), LinstrR.Lopn (Op.set (Reg.r14) (Expr.reg (Reg.t5))), LinstrR.Llabel (LabelKind.internal) 13, LinstrR.Lopn
  (Op.load
    (Reg.t5)
    (Width.b8)
    false
    (Expr.bin (BinOp.add) (Expr.reg (Reg.rdx)) (Expr.imm 0x0000000000000008#64))), LinstrR.Lopn (Op.set (Reg.rdx) (Expr.reg (Reg.t5))), LinstrR.Llabel (LabelKind.internal) 14, LinstrR.Lopn
  (Op.load
    (Reg.t5)
    (Width.b8)
    false
    (Expr.bin (BinOp.add) (Expr.reg (Reg.rax)) (Expr.imm 0x0000000000000010#64))), LinstrR.Lopn (Op.set (Reg.rsi) (Expr.reg (Reg.t5))), LinstrR.Llabel (LabelKind.internal) 15, LinstrR.Lopn
  (Op.load
    (Reg.t5)
    (Width.b8)
    false
    (Expr.bin (BinOp.add) (Expr.reg (Reg.rax)) (Expr.imm 0x0000000000000018#64))), LinstrR.Lopn (Op.set (Reg.rdi) (Expr.reg (Reg.t5))), LinstrR.Llabel (LabelKind.internal) 16, LinstrR.Lopn
  (Op.load
    (Reg.t5)
    (Width.b8)
    false
    (Expr.bin (BinOp.add) (Expr.reg (Reg.rax)) (Expr.imm 0x0000000000000020#64))), LinstrR.Lopn (Op.set (Reg.rbp) (Expr.reg (Reg.t5))), LinstrR.Llabel (LabelKind.internal) 17, LinstrR.Lopn (Op.load (Reg.t5) (Width.b4) false (Expr.reg (Reg.rax))), LinstrR.Lopn (Op.set (Reg.rcx) (Expr.reg (Reg.t5))), LinstrR.Llabel (LabelKind.internal) 18, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.un
      (UnOp.zext (Width.b4))
      (Expr.bin
        (BinOp.sub)
        (Expr.un (UnOp.zext (Width.b4)) (Expr.reg (Reg.rcx)))
        (Expr.imm 0x0000000000000001#64)))), LinstrR.Lopn
  (Op.set
    (Reg.ovf)
    (Expr.bin
      (BinOp.and)
      (Expr.bin
        (BinOp.lshr)
        (Expr.bin
          (BinOp.and)
          (Expr.bin
            (BinOp.xor)
            (Expr.un (UnOp.zext (Width.b4)) (Expr.reg (Reg.rcx)))
            (Expr.imm 0x0000000000000001#64))
          (Expr.bin
            (BinOp.xor)
            (Expr.un (UnOp.zext (Width.b4)) (Expr.reg (Reg.rcx)))
            (Expr.reg (Reg.t0))))
        (Expr.imm 0x000000000000001f#64))
      (Expr.imm 0x0000000000000001#64))), LinstrR.Lopn
  (Op.set
    (Reg.zf)
    (Expr.bin (BinOp.ult) (Expr.reg (Reg.t0)) (Expr.imm 0x0000000000000001#64))), LinstrR.Lopn
  (Op.set
    (Reg.sf)
    (Expr.bin
      (BinOp.and)
      (Expr.bin (BinOp.lshr) (Expr.reg (Reg.t0)) (Expr.imm 0x000000000000001f#64))
      (Expr.imm 0x0000000000000001#64))), LinstrR.Llabel (LabelKind.internal) 19, LinstrR.Lcond (LOperand.cmp "ne" (LOperand.reg (Reg.zf)) (LOperand.imm 0)) 34, LinstrR.Llabel (LabelKind.internal) 20, LinstrR.Lopn
  (Op.store
    (Width.b8)
    (Expr.bin (BinOp.add) (Expr.reg (Reg.rsp)) (Expr.imm 0x0000000000000010#64))
    (Expr.reg (Reg.rdx))), LinstrR.Llabel (LabelKind.internal) 21, LinstrR.Lopn
  (Op.store
    (Width.b8)
    (Expr.bin (BinOp.add) (Expr.reg (Reg.rsp)) (Expr.imm 0x0000000000000008#64))
    (Expr.reg (Reg.rsi))), LinstrR.Llabel (LabelKind.internal) 22, LinstrR.Lopn
  (Op.store (Width.b8) (Expr.reg (Reg.rsp)) (Expr.reg (Reg.rdi))), LinstrR.Llabel (LabelKind.internal) 23, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin
      (BinOp.or)
      (Expr.reg (Reg.zf))
      (Expr.bin (BinOp.xor) (Expr.reg (Reg.sf)) (Expr.reg (Reg.ovf))))), LinstrR.Lcond (LOperand.cmp "ne" (LOperand.reg (Reg.t0)) (LOperand.imm 0)) 60, LinstrR.Llabel (LabelKind.internal) 24, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.un
      (UnOp.zext (Width.b4))
      (Expr.bin
        (BinOp.sub)
        (Expr.un (UnOp.zext (Width.b4)) (Expr.reg (Reg.rcx)))
        (Expr.imm 0x0000000000000001#64)))), LinstrR.Lopn (Op.set (Reg.rcx) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 25, LinstrR.Lopn
  (Op.store
    (Width.b4)
    (Expr.reg (Reg.rax))
    (Expr.un (UnOp.zext (Width.b4)) (Expr.reg (Reg.rcx)))), LinstrR.Llabel (LabelKind.internal) 26, LinstrR.Lopn (Op.set (Reg.rdi) (Expr.imm 0x0000000000000028#64)), LinstrR.Llabel (LabelKind.internal) 27, LinstrR.Labort, LinstrR.Llabel (LabelKind.internal) 28, LinstrR.Lopn
  (Op.store (Width.b4) (Expr.reg (Reg.rax)) (Expr.imm 0x0000000000000001#64)), LinstrR.Llabel (LabelKind.internal) 29, LinstrR.Lopn
  (Op.load
    (Reg.t5)
    (Width.b2)
    false
    (Expr.bin (BinOp.add) (Expr.reg (Reg.rax)) (Expr.imm 0x0000000000000004#64))), LinstrR.Lopn (Op.set (Reg.rcx) (Expr.reg (Reg.t5))), LinstrR.Llabel (LabelKind.internal) 30, LinstrR.Lopn
  (Op.store
    (Width.b4)
    (Expr.bin (BinOp.add) (Expr.reg (Reg.rax)) (Expr.imm 0x0000000000000004#64))
    (Expr.un (UnOp.zext (Width.b4)) (Expr.reg (Reg.rcx)))), LinstrR.Llabel (LabelKind.internal) 31, LinstrR.Lopn
  (Op.load
    (Reg.t5)
    (Width.b8)
    false
    (Expr.bin (BinOp.add) (Expr.reg (Reg.rsp)) (Expr.imm 0x0000000000000010#64))), LinstrR.Lopn (Op.set (Reg.rdx) (Expr.reg (Reg.t5))), LinstrR.Llabel (LabelKind.internal) 32, LinstrR.Lopn
  (Op.load
    (Reg.t5)
    (Width.b8)
    false
    (Expr.bin (BinOp.add) (Expr.reg (Reg.rsp)) (Expr.imm 0x0000000000000008#64))), LinstrR.Lopn (Op.set (Reg.rsi) (Expr.reg (Reg.t5))), LinstrR.Llabel (LabelKind.internal) 33, LinstrR.Lopn (Op.load (Reg.t5) (Width.b8) false (Expr.reg (Reg.rsp))), LinstrR.Lopn (Op.set (Reg.rdi) (Expr.reg (Reg.t5))), LinstrR.Llabel (LabelKind.internal) 34, LinstrR.Lopn (Op.set (Reg.rcx) (Expr.reg (Reg.rbx))), LinstrR.Llabel (LabelKind.internal) 35, LinstrR.Lopn
  (Op.set (Reg.t0) (Expr.un (UnOp.not) (Expr.reg (Reg.rcx)))), LinstrR.Lopn (Op.set (Reg.rcx) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 36, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.and) (Expr.reg (Reg.rbp)) (Expr.reg (Reg.rcx)))), LinstrR.Lopn (Op.set (Reg.rbp) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 37, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.and) (Expr.reg (Reg.r14)) (Expr.reg (Reg.rbx)))), LinstrR.Lopn (Op.set (Reg.r14) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 38, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.or) (Expr.reg (Reg.r14)) (Expr.reg (Reg.rbp)))), LinstrR.Lopn (Op.set (Reg.r14) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 39, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.and) (Expr.reg (Reg.rdi)) (Expr.reg (Reg.rcx)))), LinstrR.Lopn (Op.set (Reg.rdi) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 40, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.and) (Expr.reg (Reg.r15)) (Expr.reg (Reg.rbx)))), LinstrR.Lopn (Op.set (Reg.r15) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 41, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.or) (Expr.reg (Reg.r15)) (Expr.reg (Reg.rdi)))), LinstrR.Lopn (Op.set (Reg.r15) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 42, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.and) (Expr.reg (Reg.rsi)) (Expr.reg (Reg.rcx)))), LinstrR.Lopn (Op.set (Reg.rsi) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 43, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.and) (Expr.reg (Reg.r12)) (Expr.reg (Reg.rbx)))), LinstrR.Lopn (Op.set (Reg.r12) (Expr.reg (Reg.t0)))]

def f0_1 : Lcmd (Op Reg) Reg :=
  [LinstrR.Llabel (LabelKind.internal) 44, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.or) (Expr.reg (Reg.r12)) (Expr.reg (Reg.rsi)))), LinstrR.Lopn (Op.set (Reg.r12) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 45, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.and) (Expr.reg (Reg.rdx)) (Expr.reg (Reg.rcx)))), LinstrR.Lopn (Op.set (Reg.rdx) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 46, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.and) (Expr.reg (Reg.r13)) (Expr.reg (Reg.rbx)))), LinstrR.Lopn (Op.set (Reg.r13) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 47, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.or) (Expr.reg (Reg.r13)) (Expr.reg (Reg.rdx)))), LinstrR.Lopn (Op.set (Reg.r13) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 48, LinstrR.Lopn
  (Op.store
    (Width.b8)
    (Expr.bin (BinOp.add) (Expr.reg (Reg.rax)) (Expr.imm 0x0000000000000008#64))
    (Expr.reg (Reg.r13))), LinstrR.Llabel (LabelKind.internal) 49, LinstrR.Lopn
  (Op.store
    (Width.b8)
    (Expr.bin (BinOp.add) (Expr.reg (Reg.rax)) (Expr.imm 0x0000000000000010#64))
    (Expr.reg (Reg.r12))), LinstrR.Llabel (LabelKind.internal) 50, LinstrR.Lopn
  (Op.store
    (Width.b8)
    (Expr.bin (BinOp.add) (Expr.reg (Reg.rax)) (Expr.imm 0x0000000000000018#64))
    (Expr.reg (Reg.r15))), LinstrR.Llabel (LabelKind.internal) 51, LinstrR.Lopn
  (Op.store
    (Width.b8)
    (Expr.bin (BinOp.add) (Expr.reg (Reg.rax)) (Expr.imm 0x0000000000000020#64))
    (Expr.reg (Reg.r14))), LinstrR.Llabel (LabelKind.internal) 52, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.add) (Expr.reg (Reg.rsp)) (Expr.imm 0x0000000000000018#64))), LinstrR.Lopn
  (Op.set
    (Reg.cf)
    (Expr.bin (BinOp.ult) (Expr.reg (Reg.t0)) (Expr.reg (Reg.rsp)))), LinstrR.Lopn
  (Op.set
    (Reg.ovf)
    (Expr.bin
      (BinOp.and)
      (Expr.bin
        (BinOp.lshr)
        (Expr.bin
          (BinOp.and)
          (Expr.bin (BinOp.xor) (Expr.reg (Reg.rsp)) (Expr.reg (Reg.t0)))
          (Expr.bin (BinOp.xor) (Expr.imm 0x0000000000000018#64) (Expr.reg (Reg.t0))))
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
      (Expr.imm 0x0000000000000001#64))), LinstrR.Lopn (Op.set (Reg.pf) (Expr.reg (Reg.t0))), LinstrR.Lopn (Op.set (Reg.rsp) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 53, LinstrR.Lopn (Op.load (Reg.t0) (Width.b8) false (Expr.reg (Reg.rsp))), LinstrR.Lopn
  (Op.set
    (Reg.rsp)
    (Expr.bin (BinOp.add) (Expr.reg (Reg.rsp)) (Expr.imm 0x0000000000000008#64))), LinstrR.Lopn (Op.set (Reg.rbx) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 54, LinstrR.Lopn (Op.load (Reg.t0) (Width.b8) false (Expr.reg (Reg.rsp))), LinstrR.Lopn
  (Op.set
    (Reg.rsp)
    (Expr.bin (BinOp.add) (Expr.reg (Reg.rsp)) (Expr.imm 0x0000000000000008#64))), LinstrR.Lopn (Op.set (Reg.r12) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 55, LinstrR.Lopn (Op.load (Reg.t0) (Width.b8) false (Expr.reg (Reg.rsp))), LinstrR.Lopn
  (Op.set
    (Reg.rsp)
    (Expr.bin (BinOp.add) (Expr.reg (Reg.rsp)) (Expr.imm 0x0000000000000008#64))), LinstrR.Lopn (Op.set (Reg.r13) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 56, LinstrR.Lopn (Op.load (Reg.t0) (Width.b8) false (Expr.reg (Reg.rsp))), LinstrR.Lopn
  (Op.set
    (Reg.rsp)
    (Expr.bin (BinOp.add) (Expr.reg (Reg.rsp)) (Expr.imm 0x0000000000000008#64))), LinstrR.Lopn (Op.set (Reg.r14) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 57, LinstrR.Lopn (Op.load (Reg.t0) (Width.b8) false (Expr.reg (Reg.rsp))), LinstrR.Lopn
  (Op.set
    (Reg.rsp)
    (Expr.bin (BinOp.add) (Expr.reg (Reg.rsp)) (Expr.imm 0x0000000000000008#64))), LinstrR.Lopn (Op.set (Reg.r15) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 58, LinstrR.Lopn (Op.load (Reg.t0) (Width.b8) false (Expr.reg (Reg.rsp))), LinstrR.Lopn
  (Op.set
    (Reg.rsp)
    (Expr.bin (BinOp.add) (Expr.reg (Reg.rsp)) (Expr.imm 0x0000000000000008#64))), LinstrR.Lopn (Op.set (Reg.rbp) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 59, LinstrR.Lopn (Op.load (Reg.ra) (Width.b8) false (Expr.reg (Reg.rsp))), LinstrR.Lret, LinstrR.Llabel (LabelKind.internal) 60, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin
      (BinOp.and)
      (Expr.un (UnOp.zext (Width.b4)) (Expr.reg (Reg.rcx)))
      (Expr.un (UnOp.zext (Width.b4)) (Expr.reg (Reg.rcx))))), LinstrR.Lopn
  (Op.set
    (Reg.zf)
    (Expr.bin (BinOp.ult) (Expr.reg (Reg.t0)) (Expr.imm 0x0000000000000001#64))), LinstrR.Llabel (LabelKind.internal) 61, LinstrR.Lcond (LOperand.cmp "ne" (LOperand.reg (Reg.zf)) (LOperand.imm 0)) 26, LinstrR.Llabel (LabelKind.internal) 62, LinstrR.Lopn (Op.set (Reg.rdi) (Expr.reg (Reg.rax))), LinstrR.Llabel (LabelKind.internal) 63, LinstrR.Labort, LinstrR.Llabel (LabelKind.internal) 64, LinstrR.Lgoto 26, LinstrR.Labort]

/-- The function "lp_winnow_SecpCt_Fe_choose", lifted. -/
def f0 : Lfundef (Op Reg) Reg :=
  { name := "lp_winnow_SecpCt_Fe_choose", addr := 16862480, depth := 0,
    body := List.flatten [f0_0, f0_1] }

theorem f0_head : program.lift[0]?.map (fun g => (g.name, g.addr, g.depth)) =
    some (f0.name, f0.addr, f0.depth) := by
  decide +kernel

theorem f0_parts : program.lift[0]?.map (fun g => chunks chunk g.body) =
    some [f0_0, f0_1] := by
  decide +kernel

/-- **`f0` is the lift of the ELF's code.** -/
theorem f0_eq : program.lift[0]? = some f0 :=
  getElem?_eq_of_chunks f0_head f0_parts rfl

end

end SiloAsm.FeChooseInt
