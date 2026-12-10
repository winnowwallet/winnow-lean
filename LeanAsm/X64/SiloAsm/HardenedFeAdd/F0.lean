/-
  SiloAsm.HardenedFeAdd.F0

  Written by `decompile --to lean`. Do not edit: the theorems below check it.
-/

import SiloAsm.HardenedFeAdd.Code

namespace SiloAsm.HardenedFeAdd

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
  (Op.store (Width.b8) (Expr.reg (Reg.rsp)) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 3, LinstrR.Lopn (Op.set (Reg.t0) (Expr.reg (Reg.rbx))), LinstrR.Lopn
  (Op.set
    (Reg.rsp)
    (Expr.bin (BinOp.sub) (Expr.reg (Reg.rsp)) (Expr.imm 0x0000000000000008#64))), LinstrR.Lopn
  (Op.store (Width.b8) (Expr.reg (Reg.rsp)) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 4, LinstrR.Lopn (Op.set (Reg.t0) (Expr.reg (Reg.rax))), LinstrR.Lopn
  (Op.set
    (Reg.rsp)
    (Expr.bin (BinOp.sub) (Expr.reg (Reg.rsp)) (Expr.imm 0x0000000000000008#64))), LinstrR.Lopn
  (Op.store (Width.b8) (Expr.reg (Reg.rsp)) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 5, LinstrR.Lopn (Op.set (Reg.rbx) (Expr.reg (Reg.rsi))), LinstrR.Llabel (LabelKind.internal) 6, LinstrR.Lopn (Op.set (Reg.r14) (Expr.reg (Reg.rdi))), LinstrR.Llabel (LabelKind.internal) 7, LinstrR.Lopn (Op.load (Reg.t5) (Width.b4) false (Expr.reg (Reg.rsi))), LinstrR.Lopn (Op.set (Reg.rbp) (Expr.reg (Reg.t5))), LinstrR.Llabel (LabelKind.internal) 8, LinstrR.Lopn (Op.set (Reg.rax) (Expr.reg (Reg.rsi))), LinstrR.Llabel (LabelKind.internal) 9, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.un
      (UnOp.zext (Width.b4))
      (Expr.bin
        (BinOp.sub)
        (Expr.un (UnOp.zext (Width.b4)) (Expr.reg (Reg.rbp)))
        (Expr.imm 0x0000000000000001#64)))), LinstrR.Lopn
  (Op.set
    (Reg.zf)
    (Expr.bin (BinOp.ult) (Expr.reg (Reg.t0)) (Expr.imm 0x0000000000000001#64))), LinstrR.Llabel (LabelKind.internal) 10, LinstrR.Lcond (LOperand.cmp "ne" (LOperand.reg (Reg.zf)) (LOperand.imm 0)) 16, LinstrR.Llabel (LabelKind.internal) 11, LinstrR.Lopn (Op.set (Reg.rdi) (Expr.imm 0x0000000000000028#64)), LinstrR.Llabel (LabelKind.internal) 12, LinstrR.Labort, LinstrR.Llabel (LabelKind.internal) 13, LinstrR.Lopn
  (Op.store (Width.b4) (Expr.reg (Reg.rax)) (Expr.imm 0x0000000000000001#64)), LinstrR.Llabel (LabelKind.internal) 14, LinstrR.Lopn
  (Op.load
    (Reg.t5)
    (Width.b2)
    false
    (Expr.bin (BinOp.add) (Expr.reg (Reg.rax)) (Expr.imm 0x0000000000000004#64))), LinstrR.Lopn (Op.set (Reg.rcx) (Expr.reg (Reg.t5))), LinstrR.Llabel (LabelKind.internal) 15, LinstrR.Lopn
  (Op.store
    (Width.b4)
    (Expr.bin (BinOp.add) (Expr.reg (Reg.rax)) (Expr.imm 0x0000000000000004#64))
    (Expr.un (UnOp.zext (Width.b4)) (Expr.reg (Reg.rcx)))), LinstrR.Llabel (LabelKind.internal) 16, LinstrR.Lopn
  (Op.load
    (Reg.t5)
    (Width.b8)
    false
    (Expr.bin (BinOp.add) (Expr.reg (Reg.r14)) (Expr.imm 0x0000000000000008#64))), LinstrR.Lopn (Op.set (Reg.rdi) (Expr.reg (Reg.t5))), LinstrR.Llabel (LabelKind.internal) 17, LinstrR.Lopn
  (Op.load
    (Reg.t5)
    (Width.b8)
    false
    (Expr.bin (BinOp.add) (Expr.reg (Reg.r14)) (Expr.imm 0x0000000000000010#64))), LinstrR.Lopn (Op.set (Reg.r9) (Expr.reg (Reg.t5))), LinstrR.Llabel (LabelKind.internal) 18, LinstrR.Lopn
  (Op.load
    (Reg.t5)
    (Width.b8)
    false
    (Expr.bin (BinOp.add) (Expr.reg (Reg.r14)) (Expr.imm 0x0000000000000018#64))), LinstrR.Lopn (Op.set (Reg.r8) (Expr.reg (Reg.t5))), LinstrR.Llabel (LabelKind.internal) 19, LinstrR.Lopn
  (Op.load
    (Reg.t5)
    (Width.b8)
    false
    (Expr.bin (BinOp.add) (Expr.reg (Reg.r14)) (Expr.imm 0x0000000000000020#64))), LinstrR.Lopn (Op.set (Reg.rcx) (Expr.reg (Reg.t5))), LinstrR.Llabel (LabelKind.internal) 20, LinstrR.Lopn
  (Op.load
    (Reg.t5)
    (Width.b8)
    false
    (Expr.bin (BinOp.add) (Expr.reg (Reg.rbx)) (Expr.imm 0x0000000000000008#64))), LinstrR.Lopn (Op.set (Reg.r10) (Expr.reg (Reg.t5))), LinstrR.Llabel (LabelKind.internal) 21, LinstrR.Lopn
  (Op.load
    (Reg.t5)
    (Width.b8)
    false
    (Expr.bin (BinOp.add) (Expr.reg (Reg.rbx)) (Expr.imm 0x0000000000000010#64))), LinstrR.Lopn (Op.set (Reg.r14) (Expr.reg (Reg.t5))), LinstrR.Llabel (LabelKind.internal) 22, LinstrR.Lopn
  (Op.load
    (Reg.t5)
    (Width.b8)
    false
    (Expr.bin (BinOp.add) (Expr.reg (Reg.rbx)) (Expr.imm 0x0000000000000018#64))), LinstrR.Lopn (Op.set (Reg.r11) (Expr.reg (Reg.t5))), LinstrR.Llabel (LabelKind.internal) 23, LinstrR.Lopn
  (Op.load
    (Reg.t5)
    (Width.b8)
    false
    (Expr.bin (BinOp.add) (Expr.reg (Reg.rbx)) (Expr.imm 0x0000000000000020#64))), LinstrR.Lopn (Op.set (Reg.rdx) (Expr.reg (Reg.t5))), LinstrR.Llabel (LabelKind.internal) 24, LinstrR.Lopn
  (Op.set
    (Reg.rsi)
    (Expr.bin (BinOp.add) (Expr.reg (Reg.r10)) (Expr.reg (Reg.rdi)))), LinstrR.Llabel (LabelKind.internal) 25, LinstrR.Lopn (Op.set (Reg.r15) (Expr.reg (Reg.r10))), LinstrR.Llabel (LabelKind.internal) 26, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.and) (Expr.reg (Reg.r15)) (Expr.reg (Reg.rdi)))), LinstrR.Lopn (Op.set (Reg.r15) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 27, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.or) (Expr.reg (Reg.r10)) (Expr.reg (Reg.rdi)))), LinstrR.Lopn (Op.set (Reg.r10) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 28, LinstrR.Lopn (Op.set (Reg.rdi) (Expr.reg (Reg.rsi))), LinstrR.Llabel (LabelKind.internal) 29, LinstrR.Lopn
  (Op.set (Reg.t0) (Expr.un (UnOp.not) (Expr.reg (Reg.rdi)))), LinstrR.Lopn (Op.set (Reg.rdi) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 30, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.and) (Expr.reg (Reg.rdi)) (Expr.reg (Reg.r10)))), LinstrR.Lopn (Op.set (Reg.rdi) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 31, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.or) (Expr.reg (Reg.rdi)) (Expr.reg (Reg.r15)))), LinstrR.Lopn (Op.set (Reg.rdi) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 32, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.lshr) (Expr.reg (Reg.rdi)) (Expr.imm 0x000000000000003f#64))), LinstrR.Lopn (Op.set (Reg.rdi) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 33, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.add) (Expr.reg (Reg.rdi)) (Expr.reg (Reg.r14)))), LinstrR.Lopn (Op.set (Reg.rdi) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 34, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.add) (Expr.reg (Reg.rdi)) (Expr.reg (Reg.r9)))), LinstrR.Lopn (Op.set (Reg.rdi) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 35, LinstrR.Lopn (Op.set (Reg.r10) (Expr.reg (Reg.r14))), LinstrR.Llabel (LabelKind.internal) 36, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.and) (Expr.reg (Reg.r10)) (Expr.reg (Reg.r9)))), LinstrR.Lopn (Op.set (Reg.r10) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 37, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.or) (Expr.reg (Reg.r14)) (Expr.reg (Reg.r9)))), LinstrR.Lopn (Op.set (Reg.r14) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 38, LinstrR.Lopn (Op.set (Reg.r9) (Expr.reg (Reg.rdi))), LinstrR.Llabel (LabelKind.internal) 39, LinstrR.Lopn
  (Op.set (Reg.t0) (Expr.un (UnOp.not) (Expr.reg (Reg.r9)))), LinstrR.Lopn (Op.set (Reg.r9) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 40, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.and) (Expr.reg (Reg.r9)) (Expr.reg (Reg.r14)))), LinstrR.Lopn (Op.set (Reg.r9) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 41, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.or) (Expr.reg (Reg.r9)) (Expr.reg (Reg.r10)))), LinstrR.Lopn (Op.set (Reg.r9) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 42, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.lshr) (Expr.reg (Reg.r9)) (Expr.imm 0x000000000000003f#64))), LinstrR.Lopn (Op.set (Reg.r9) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 43, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.add) (Expr.reg (Reg.r9)) (Expr.reg (Reg.r11)))), LinstrR.Lopn (Op.set (Reg.r9) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 44, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.add) (Expr.reg (Reg.r9)) (Expr.reg (Reg.r8)))), LinstrR.Lopn (Op.set (Reg.r9) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 45]

def f0_1 : Lcmd (Op Reg) Reg :=
  [LinstrR.Lopn (Op.set (Reg.r14) (Expr.reg (Reg.r11))), LinstrR.Llabel (LabelKind.internal) 46, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.and) (Expr.reg (Reg.r14)) (Expr.reg (Reg.r8)))), LinstrR.Lopn (Op.set (Reg.r14) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 47, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.or) (Expr.reg (Reg.r11)) (Expr.reg (Reg.r8)))), LinstrR.Lopn (Op.set (Reg.r11) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 48, LinstrR.Lopn (Op.set (Reg.r10) (Expr.reg (Reg.r9))), LinstrR.Llabel (LabelKind.internal) 49, LinstrR.Lopn
  (Op.set (Reg.t0) (Expr.un (UnOp.not) (Expr.reg (Reg.r10)))), LinstrR.Lopn (Op.set (Reg.r10) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 50, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.and) (Expr.reg (Reg.r10)) (Expr.reg (Reg.r11)))), LinstrR.Lopn (Op.set (Reg.r10) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 51, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.or) (Expr.reg (Reg.r10)) (Expr.reg (Reg.r14)))), LinstrR.Lopn (Op.set (Reg.r10) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 52, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.lshr) (Expr.reg (Reg.r10)) (Expr.imm 0x000000000000003f#64))), LinstrR.Lopn (Op.set (Reg.r10) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 53, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.add) (Expr.reg (Reg.r10)) (Expr.reg (Reg.rdx)))), LinstrR.Lopn (Op.set (Reg.r10) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 54, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.add) (Expr.reg (Reg.r10)) (Expr.reg (Reg.rcx)))), LinstrR.Lopn (Op.set (Reg.r10) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 55, LinstrR.Lopn (Op.set (Reg.r8) (Expr.reg (Reg.rdx))), LinstrR.Llabel (LabelKind.internal) 56, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.and) (Expr.reg (Reg.r8)) (Expr.reg (Reg.rcx)))), LinstrR.Lopn (Op.set (Reg.r8) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 57, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.or) (Expr.reg (Reg.rdx)) (Expr.reg (Reg.rcx)))), LinstrR.Lopn (Op.set (Reg.rdx) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 58, LinstrR.Lopn (Op.set (Reg.rcx) (Expr.reg (Reg.r10))), LinstrR.Llabel (LabelKind.internal) 59, LinstrR.Lopn
  (Op.set (Reg.t0) (Expr.un (UnOp.not) (Expr.reg (Reg.rcx)))), LinstrR.Lopn (Op.set (Reg.rcx) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 60, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.and) (Expr.reg (Reg.rcx)) (Expr.reg (Reg.rdx)))), LinstrR.Lopn (Op.set (Reg.rcx) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 61, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.or) (Expr.reg (Reg.rcx)) (Expr.reg (Reg.r8)))), LinstrR.Lopn (Op.set (Reg.rcx) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 62, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.lshr) (Expr.reg (Reg.rcx)) (Expr.imm 0x000000000000003f#64))), LinstrR.Lopn (Op.set (Reg.rcx) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 63, LinstrR.Lopn
  (Op.set (Reg.t0) (Expr.un (UnOp.neg) (Expr.reg (Reg.rcx)))), LinstrR.Lopn (Op.set (Reg.rcx) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 64, LinstrR.Lopn (Op.set (Reg.r8) (Expr.imm 0x00000001000003d1#64)), LinstrR.Llabel (LabelKind.internal) 65, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.and) (Expr.reg (Reg.rcx)) (Expr.reg (Reg.r8)))), LinstrR.Lopn (Op.set (Reg.rcx) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 66, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.add) (Expr.reg (Reg.rcx)) (Expr.reg (Reg.rsi)))), LinstrR.Lopn (Op.set (Reg.rcx) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 67, LinstrR.Lopn (Op.set (Reg.rdx) (Expr.reg (Reg.rcx))), LinstrR.Llabel (LabelKind.internal) 68, LinstrR.Lopn
  (Op.set (Reg.t0) (Expr.un (UnOp.not) (Expr.reg (Reg.rdx)))), LinstrR.Lopn (Op.set (Reg.rdx) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 69, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.and) (Expr.reg (Reg.rdx)) (Expr.reg (Reg.rsi)))), LinstrR.Lopn (Op.set (Reg.rdx) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 70, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.lshr) (Expr.reg (Reg.rdx)) (Expr.imm 0x000000000000003f#64))), LinstrR.Lopn (Op.set (Reg.rdx) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 71, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.add) (Expr.reg (Reg.rdx)) (Expr.reg (Reg.rdi)))), LinstrR.Lopn (Op.set (Reg.rdx) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 72, LinstrR.Lopn (Op.set (Reg.rsi) (Expr.reg (Reg.rdx))), LinstrR.Llabel (LabelKind.internal) 73, LinstrR.Lopn
  (Op.set (Reg.t0) (Expr.un (UnOp.not) (Expr.reg (Reg.rsi)))), LinstrR.Lopn (Op.set (Reg.rsi) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 74, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.and) (Expr.reg (Reg.rsi)) (Expr.reg (Reg.rdi)))), LinstrR.Lopn (Op.set (Reg.rsi) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 75, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.lshr) (Expr.reg (Reg.rsi)) (Expr.imm 0x000000000000003f#64))), LinstrR.Lopn (Op.set (Reg.rsi) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 76, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.add) (Expr.reg (Reg.rsi)) (Expr.reg (Reg.r9)))), LinstrR.Lopn (Op.set (Reg.rsi) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 77, LinstrR.Lopn (Op.set (Reg.rdi) (Expr.reg (Reg.rsi))), LinstrR.Llabel (LabelKind.internal) 78, LinstrR.Lopn
  (Op.set (Reg.t0) (Expr.un (UnOp.not) (Expr.reg (Reg.rdi)))), LinstrR.Lopn (Op.set (Reg.rdi) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 79, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.and) (Expr.reg (Reg.rdi)) (Expr.reg (Reg.r9)))), LinstrR.Lopn (Op.set (Reg.rdi) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 80, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.lshr) (Expr.reg (Reg.rdi)) (Expr.imm 0x000000000000003f#64))), LinstrR.Lopn (Op.set (Reg.rdi) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 81, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.add) (Expr.reg (Reg.rdi)) (Expr.reg (Reg.r10)))), LinstrR.Lopn (Op.set (Reg.rdi) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 82, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.add) (Expr.reg (Reg.r8)) (Expr.reg (Reg.rcx)))), LinstrR.Lopn (Op.set (Reg.r8) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 83, LinstrR.Lopn (Op.set (Reg.r9) (Expr.imm 0xfffffffefffffc2e#64)), LinstrR.Llabel (LabelKind.internal) 84, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.sub) (Expr.reg (Reg.r9)) (Expr.reg (Reg.rcx)))), LinstrR.Lopn (Op.set (Reg.r9) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 85, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.and) (Expr.reg (Reg.r9)) (Expr.reg (Reg.rcx)))), LinstrR.Lopn (Op.set (Reg.r9) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 86, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.lshr) (Expr.reg (Reg.r9)) (Expr.imm 0x000000000000003f#64))), LinstrR.Lopn (Op.set (Reg.r9) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 87, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.add) (Expr.reg (Reg.r9)) (Expr.reg (Reg.rdx)))), LinstrR.Lopn (Op.set (Reg.r9) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 88, LinstrR.Lopn (Op.set (Reg.r10) (Expr.reg (Reg.r9))), LinstrR.Llabel (LabelKind.internal) 89, LinstrR.Lopn
  (Op.set (Reg.t0) (Expr.un (UnOp.not) (Expr.reg (Reg.r10)))), LinstrR.Lopn (Op.set (Reg.r10) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 90, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.and) (Expr.reg (Reg.r10)) (Expr.reg (Reg.rdx)))), LinstrR.Lopn (Op.set (Reg.r10) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 91]

def f0_2 : Lcmd (Op Reg) Reg :=
  [LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.lshr) (Expr.reg (Reg.r10)) (Expr.imm 0x000000000000003f#64))), LinstrR.Lopn (Op.set (Reg.r10) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 92, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.add) (Expr.reg (Reg.r10)) (Expr.reg (Reg.rsi)))), LinstrR.Lopn (Op.set (Reg.r10) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 93, LinstrR.Lopn (Op.set (Reg.r14) (Expr.reg (Reg.r10))), LinstrR.Llabel (LabelKind.internal) 94, LinstrR.Lopn
  (Op.set (Reg.t0) (Expr.un (UnOp.not) (Expr.reg (Reg.r14)))), LinstrR.Lopn (Op.set (Reg.r14) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 95, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.and) (Expr.reg (Reg.r14)) (Expr.reg (Reg.rsi)))), LinstrR.Lopn (Op.set (Reg.r14) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 96, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.lshr) (Expr.reg (Reg.r14)) (Expr.imm 0x000000000000003f#64))), LinstrR.Lopn (Op.set (Reg.r14) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 97, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.add) (Expr.reg (Reg.r14)) (Expr.reg (Reg.rdi)))), LinstrR.Lopn (Op.set (Reg.r14) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 98, LinstrR.Lopn (Op.set (Reg.r11) (Expr.reg (Reg.r14))), LinstrR.Llabel (LabelKind.internal) 99, LinstrR.Lopn
  (Op.set (Reg.t0) (Expr.un (UnOp.not) (Expr.reg (Reg.r11)))), LinstrR.Lopn (Op.set (Reg.r11) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 100, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.and) (Expr.reg (Reg.r11)) (Expr.reg (Reg.rdi)))), LinstrR.Lopn (Op.set (Reg.r11) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 101, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.lshr) (Expr.reg (Reg.r11)) (Expr.imm 0x000000000000003f#64))), LinstrR.Lopn (Op.set (Reg.r11) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 102, LinstrR.Lopn (Op.set (Reg.r15) (Expr.reg (Reg.r11))), LinstrR.Llabel (LabelKind.internal) 103, LinstrR.Lopn
  (Op.set (Reg.t0) (Expr.un (UnOp.neg) (Expr.reg (Reg.r15)))), LinstrR.Lopn (Op.set (Reg.r15) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 104, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.and) (Expr.reg (Reg.r8)) (Expr.reg (Reg.r15)))), LinstrR.Lopn (Op.set (Reg.r8) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 105, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.sub) (Expr.reg (Reg.r11)) (Expr.imm 0x0000000000000001#64))), LinstrR.Lopn (Op.set (Reg.r11) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 106, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.and) (Expr.reg (Reg.rcx)) (Expr.reg (Reg.r11)))), LinstrR.Lopn (Op.set (Reg.rcx) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 107, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.or) (Expr.reg (Reg.rcx)) (Expr.reg (Reg.r8)))), LinstrR.Lopn (Op.set (Reg.rcx) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 108, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.and) (Expr.reg (Reg.r9)) (Expr.reg (Reg.r15)))), LinstrR.Lopn (Op.set (Reg.r9) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 109, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.and) (Expr.reg (Reg.rdx)) (Expr.reg (Reg.r11)))), LinstrR.Lopn (Op.set (Reg.rdx) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 110, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.or) (Expr.reg (Reg.rdx)) (Expr.reg (Reg.r9)))), LinstrR.Lopn (Op.set (Reg.rdx) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 111, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.and) (Expr.reg (Reg.r10)) (Expr.reg (Reg.r15)))), LinstrR.Lopn (Op.set (Reg.r10) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 112, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.and) (Expr.reg (Reg.rsi)) (Expr.reg (Reg.r11)))), LinstrR.Lopn (Op.set (Reg.rsi) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 113, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.or) (Expr.reg (Reg.rsi)) (Expr.reg (Reg.r10)))), LinstrR.Lopn (Op.set (Reg.rsi) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 114, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.and) (Expr.reg (Reg.r15)) (Expr.reg (Reg.r14)))), LinstrR.Lopn (Op.set (Reg.r15) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 115, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.and) (Expr.reg (Reg.r11)) (Expr.reg (Reg.rdi)))), LinstrR.Lopn (Op.set (Reg.r11) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 116, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.or) (Expr.reg (Reg.r11)) (Expr.reg (Reg.r15)))), LinstrR.Lopn (Op.set (Reg.r11) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 117, LinstrR.Lopn
  (Op.store
    (Width.b8)
    (Expr.bin (BinOp.add) (Expr.reg (Reg.rax)) (Expr.imm 0x0000000000000008#64))
    (Expr.reg (Reg.rcx))), LinstrR.Llabel (LabelKind.internal) 118, LinstrR.Lopn
  (Op.store
    (Width.b8)
    (Expr.bin (BinOp.add) (Expr.reg (Reg.rax)) (Expr.imm 0x0000000000000010#64))
    (Expr.reg (Reg.rdx))), LinstrR.Llabel (LabelKind.internal) 119, LinstrR.Lopn
  (Op.store
    (Width.b8)
    (Expr.bin (BinOp.add) (Expr.reg (Reg.rax)) (Expr.imm 0x0000000000000018#64))
    (Expr.reg (Reg.rsi))), LinstrR.Llabel (LabelKind.internal) 120, LinstrR.Lopn
  (Op.store
    (Width.b8)
    (Expr.bin (BinOp.add) (Expr.reg (Reg.rax)) (Expr.imm 0x0000000000000020#64))
    (Expr.reg (Reg.r11))), LinstrR.Llabel (LabelKind.internal) 121, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.un
      (UnOp.zext (Width.b4))
      (Expr.bin
        (BinOp.sub)
        (Expr.un (UnOp.zext (Width.b4)) (Expr.reg (Reg.rbp)))
        (Expr.imm 0x0000000000000001#64)))), LinstrR.Lopn
  (Op.set
    (Reg.zf)
    (Expr.bin (BinOp.ult) (Expr.reg (Reg.t0)) (Expr.imm 0x0000000000000001#64))), LinstrR.Llabel (LabelKind.internal) 122, LinstrR.Lcond (LOperand.cmp "ne" (LOperand.reg (Reg.zf)) (LOperand.imm 0)) 127, LinstrR.Llabel (LabelKind.internal) 123, LinstrR.Lopn (Op.set (Reg.rdi) (Expr.reg (Reg.rbx))), LinstrR.Llabel (LabelKind.internal) 124, LinstrR.Lopn (Op.set (Reg.rbx) (Expr.reg (Reg.rax))), LinstrR.Llabel (LabelKind.internal) 125, LinstrR.Labort, LinstrR.Llabel (LabelKind.internal) 126, LinstrR.Lopn (Op.set (Reg.rax) (Expr.reg (Reg.rbx))), LinstrR.Llabel (LabelKind.internal) 127, LinstrR.Lopn
  (Op.set
    (Reg.t0)
    (Expr.bin (BinOp.add) (Expr.reg (Reg.rsp)) (Expr.imm 0x0000000000000008#64))), LinstrR.Lopn (Op.set (Reg.rsp) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 128, LinstrR.Lopn (Op.load (Reg.t0) (Width.b8) false (Expr.reg (Reg.rsp))), LinstrR.Lopn
  (Op.set
    (Reg.rsp)
    (Expr.bin (BinOp.add) (Expr.reg (Reg.rsp)) (Expr.imm 0x0000000000000008#64))), LinstrR.Lopn (Op.set (Reg.rbx) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 129, LinstrR.Lopn (Op.load (Reg.t0) (Width.b8) false (Expr.reg (Reg.rsp))), LinstrR.Lopn
  (Op.set
    (Reg.rsp)
    (Expr.bin (BinOp.add) (Expr.reg (Reg.rsp)) (Expr.imm 0x0000000000000008#64))), LinstrR.Lopn (Op.set (Reg.r14) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 130, LinstrR.Lopn (Op.load (Reg.t0) (Width.b8) false (Expr.reg (Reg.rsp))), LinstrR.Lopn
  (Op.set
    (Reg.rsp)
    (Expr.bin (BinOp.add) (Expr.reg (Reg.rsp)) (Expr.imm 0x0000000000000008#64))), LinstrR.Lopn (Op.set (Reg.r15) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 131, LinstrR.Lopn (Op.load (Reg.t0) (Width.b8) false (Expr.reg (Reg.rsp))), LinstrR.Lopn
  (Op.set
    (Reg.rsp)
    (Expr.bin (BinOp.add) (Expr.reg (Reg.rsp)) (Expr.imm 0x0000000000000008#64))), LinstrR.Lopn (Op.set (Reg.rbp) (Expr.reg (Reg.t0))), LinstrR.Llabel (LabelKind.internal) 132, LinstrR.Lopn (Op.set (Reg.rcx) (Expr.imm 0x0000000000000000#64)), LinstrR.Llabel (LabelKind.internal) 133, LinstrR.Lopn (Op.set (Reg.rdi) (Expr.imm 0x0000000000000000#64)), LinstrR.Llabel (LabelKind.internal) 134, LinstrR.Lopn (Op.set (Reg.rdx) (Expr.imm 0x0000000000000000#64)), LinstrR.Llabel (LabelKind.internal) 135, LinstrR.Lopn (Op.set (Reg.rsi) (Expr.imm 0x0000000000000000#64)), LinstrR.Llabel (LabelKind.internal) 136, LinstrR.Lopn (Op.set (Reg.r8) (Expr.imm 0x0000000000000000#64)), LinstrR.Llabel (LabelKind.internal) 137, LinstrR.Lopn (Op.set (Reg.r9) (Expr.imm 0x0000000000000000#64)), LinstrR.Llabel (LabelKind.internal) 138, LinstrR.Lopn (Op.set (Reg.r10) (Expr.imm 0x0000000000000000#64))]

def f0_3 : Lcmd (Op Reg) Reg :=
  [LinstrR.Llabel (LabelKind.internal) 139, LinstrR.Lopn (Op.set (Reg.t0) (Expr.imm 0x0000000000000000#64)), LinstrR.Lopn (Op.set (Reg.cf) (Expr.imm 0x0000000000000000#64)), LinstrR.Lopn (Op.set (Reg.ovf) (Expr.imm 0x0000000000000000#64)), LinstrR.Lopn (Op.set (Reg.zf) (Expr.imm 0x0000000000000001#64)), LinstrR.Lopn (Op.set (Reg.sf) (Expr.imm 0x0000000000000000#64)), LinstrR.Lopn (Op.set (Reg.pf) (Expr.imm 0x0000000000000000#64)), LinstrR.Lopn (Op.set (Reg.r11) (Expr.imm 0x0000000000000000#64)), LinstrR.Llabel (LabelKind.internal) 140, LinstrR.Lopn (Op.load (Reg.ra) (Width.b8) false (Expr.reg (Reg.rsp))), LinstrR.Lret, LinstrR.Labort]

/-- The function "l_Hardened_feAddHardened", lifted. -/
def f0 : Lfundef (Op Reg) Reg :=
  { name := "l_Hardened_feAddHardened", addr := 16843184, depth := 0,
    body := List.flatten [f0_0, f0_1, f0_2, f0_3] }

theorem f0_head : program.lift[0]?.map (fun g => (g.name, g.addr, g.depth)) =
    some (f0.name, f0.addr, f0.depth) := by
  decide +kernel

theorem f0_parts : program.lift[0]?.map (fun g => chunks chunk g.body) =
    some [f0_0, f0_1, f0_2, f0_3] := by
  decide +kernel

/-- **`f0` is the lift of the ELF's code.** -/
theorem f0_eq : program.lift[0]? = some f0 :=
  getElem?_eq_of_chunks f0_head f0_parts rfl

end

end SiloAsm.HardenedFeAdd
