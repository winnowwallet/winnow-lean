/-
  SiloAsm.Machine

  x86-64 as the lifted programs here run on it: machine-checked's shared operations over x86-64's registers
  (`ra` the link register and `rsp` the stack pointer, as its x86-64 lift has them), and a memory that is a
  byte at every address, little-endian, where no access faults.

  machine-checked has no x86-64 instance at Lprog backed by a machine yet; its own test uses a memory of
  doublewords. This one is of bytes, since compiled code reads a reference count of four bytes out of an
  object whose fields are eight. It is a definition of this project: part of what a theorem here says, and
  so part of what has to be read to trust one.
-/

import Lprog.Tactic
import Lprog.X86.Reg
import Std.Tactic.BVDecide

namespace SiloAsm

open Lprog Lprog.X86

/-- Memory: a byte at every address. -/
abbrev Bytes := BitVec 64 → BitVec 8

/-- The bytes at `a`, least significant first, as a number. -/
def Bytes.read (m : Bytes) (w : Width) (a : BitVec 64) : BitVec 64 :=
  match w with
  | .b1 => (m a).setWidth 64
  | .b2 => (m (a + 1) ++ m a).setWidth 64
  | .b4 => (m (a + 3) ++ m (a + 2) ++ m (a + 1) ++ m a).setWidth 64
  | .b8 => m (a + 7) ++ m (a + 6) ++ m (a + 5) ++ m (a + 4) ++ m (a + 3) ++ m (a + 2) ++ m (a + 1) ++ m a

/-- The low bytes of `v` written at `a`, least significant first. -/
def Bytes.write (m : Bytes) (w : Width) (a v : BitVec 64) : Bytes :=
  fun x => if x - a < BitVec.ofNat 64 w.bytes then (v >>> ((x - a) <<< 3)).setWidth 8 else m x

/-- The memory of an instruction set, from it. Nothing faults. -/
def byteMem : Mem Bytes where
  load w a m := some (m.read w a)
  store w a v m := some (m.write w a v)

/-- x86-64 over the shared operations, with that memory. -/
abbrev x86Isa : Isa := Isa.ofOps Reg .ra .rsp Bytes byteMem

/-- No external calls. -/
def ctx : Context x86Isa Unit := ⟨fun _ _ _ _ => False, fun _ _ _ => False⟩

attribute [lsym_simp] x86Isa byteMem

/-! ## Reading through a write

Two accesses do not overlap when each starts at least the other's length after it, counting around the
address space: `n ≤ b - a` and `k ≤ a - b` for `n` bytes at `a` and `k` at `b`. -/

theorem read8_write8_same (m : Bytes) (a v : BitVec 64) : (m.write .b8 a v).read .b8 a = v := by
  simp only [Bytes.read, Bytes.write, Width.bytes]
  bv_decide

theorem read8_write8_sep (m : Bytes) (a b v : BitVec 64) (h : 8#64 ≤ b - a ∧ 8#64 ≤ a - b) :
    (m.write .b8 a v).read .b8 b = m.read .b8 b := by
  obtain ⟨h1, h2⟩ := h
  simp only [Bytes.read, Bytes.write, Width.bytes]
  bv_decide

theorem read4_write8_sep (m : Bytes) (a b v : BitVec 64) (h : 8#64 ≤ b - a ∧ 4#64 ≤ a - b) :
    (m.write .b8 a v).read .b4 b = m.read .b4 b := by
  obtain ⟨h1, h2⟩ := h
  simp only [Bytes.read, Bytes.write, Width.bytes]
  bv_decide

/-- A byte outside a write is as it was. -/
theorem write8_apply_sep (m : Bytes) (a v x : BitVec 64) (h : 8#64 ≤ x - a) :
    (m.write .b8 a v) x = m x := by
  simp only [Bytes.write, Width.bytes]
  bv_decide

end SiloAsm
