/-
  SiloAsm.Secrecy

  A computable secrecy (constant-time) and stack-residue checker over lifted x86-64 `Lprog` terms.

  Given a per-function specification declaring which entry registers hold secret scalars or
  pointers to objects with secret payload fields (while Lean's 8-byte object headers / reference
  counts at offset 0..7 and array sizes/capacities at 8..23 remain public), the analyzer performs
  abstract interpretation to a fixed point over the function's control-flow graph:

  1. `secretBranch`: a secret-tainted value reaches the condition of an `Lcond`.
  2. `secretTarget`: a secret-tainted value reaches the target expression of an `Ligoto` or an
     indirect `Lcall` / `Ltail`.
  3. `secretAddr`: a secret-tainted value reaches the address of an `Op.load` or `Op.store`.
  4. `secretVarTime`: a secret-tainted value reaches an operand of `div`, `divu`, `rem` or `remu`.

  In addition, it tracks stack slots relative to the entry stack pointer `rsp` (`PtrBase.stack`),
  distinguishing spilled public pointers from spilled raw secret words (`.val true`), and reports:
  - `secretSpillStores`: stack stores that write secret scalar words;
  - `liveSecretSlotsAtCall`: stack offsets holding live secret words across a call;
  - `unwipedSecretSlotsAtRet`: stack offsets below return `rsp` still holding secret words at `Lret`.

  NOTE: This is an executable static checker checked by evaluation in Lean's kernel (`decide`),
  not yet accompanied by a formal non-interference soundness theorem over `Lprog.Sem`.

  Where the analysis does not know something it assumes the worse case, and where it cannot
  model an effect it says so in `FnReport.unknowns`, which makes the function not clean:

  - a load through a value that is not a tracked pointer yields a secret;
  - a load at a dynamic offset into an object with any secret payload yields a secret;
  - a store narrower than a stack slot can add taint to the slot but never remove it;
  - a secret stored where the analysis cannot follow it (an untracked address, an object header,
    or a part of an argument object that its declared shape calls public) is an `Unknown`;
  - a call the analysis cannot resolve is an `Unknown`, and its result is a secret, unless the
    specification sets `trustUnresolvedCalls`.

  What it still assumes: memory at constant addresses and stack slots it has not seen written
  hold public data; a store through an untracked pointer does not alias the stack frame; and
  secrets enter only through the six argument registers named in the specification.
-/

import Lprog.Op
import Lprog.X86.Reg

namespace SiloAsm.Secrecy

open Lprog Lprog.X86

/-- Secrecy layout of a Lean heap object.
    Offsets `< 8` are always the `lean_object` header (reference count, tag) and are public. -/
inductive ObjShape where
  /-- All bytes public. -/
  | pubObj
  /-- Bytes `< minSecOff` are public (`8` for `Fe`/`Sc`/boxed `UInt64`, `24` for `ByteArray`);
      bytes `≥ minSecOff` hold secret scalar data. -/
  | scalarSec (minSecOff : Nat)
  /-- Bytes `< minOff` are public (`8` for homogeneous constructors, `24` for `Array`);
      8-byte slots `≥ minOff` hold pointers to `child` objects. -/
  | ptrFields (minOff : Nat) (child : ObjShape)
  /-- Constructor with distinct pointer shapes at field 0 (`+8`) and fields `1..` (`≥ +16`),
      such as `Prod (Boxed UInt64) (Array UInt64)` or `Prod ByteArray (Boxed UInt64)`. -/
  | pair (f0 f1 : ObjShape)
  deriving DecidableEq, Repr, BEq, Inhabited

namespace ObjShape

/-- Finite-height lattice join of two object shapes (depth bounded by `fuel`). -/
def joinAux : Nat → ObjShape → ObjShape → ObjShape
  | 0, _, _ => .scalarSec 8
  | _, .pubObj, s => s
  | _, s, .pubObj => s
  | _, .scalarSec m1, .scalarSec m2 => .scalarSec (Nat.min m1 m2)
  | d + 1, .ptrFields m1 c1, .ptrFields m2 c2 => .ptrFields (Nat.min m1 m2) (joinAux d c1 c2)
  | d + 1, .pair a0 a1, .pair b0 b1 => .pair (joinAux d a0 b0) (joinAux d a1 b1)
  | d + 1, .pair a0 a1, .ptrFields m c =>
    if m ≤ 8 then .pair (joinAux d a0 c) (joinAux d a1 c) else .scalarSec 8
  | d + 1, .ptrFields m c, .pair b0 b1 =>
    if m ≤ 8 then .pair (joinAux d c b0) (joinAux d c b1) else .scalarSec 8
  | _, .scalarSec m1, .ptrFields m2 _ => .scalarSec (Nat.min m1 m2)
  | _, .ptrFields m1 _, .scalarSec m2 => .scalarSec (Nat.min m1 m2)
  | _, .scalarSec m1, .pair _ _ => .scalarSec (Nat.min m1 8)
  | _, .pair _ _, .scalarSec m2 => .scalarSec (Nat.min 8 m2)

def join (a b : ObjShape) : ObjShape := joinAux 3 a b

/-- Common shapes for `SecpCt` objects. -/
def fe : ObjShape := .scalarSec 8
def sc : ObjShape := .scalarSec 8
def secretByteArray : ObjShape := .scalarSec 24
def secretWordArray : ObjShape := .ptrFields 24 (.scalarSec 8)
def point : ObjShape := .ptrFields 8 (.scalarSec 8)
def affine : ObjShape := .ptrFields 8 (.scalarSec 8)

end ObjShape

/-- Base of a tracked public pointer. -/
inductive PtrBase where
  | stack
  | heap (shape : ObjShape)
  | alloc (pc : Nat)
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Bucket dynamic non-negative offsets into Lean's three layout thresholds `{0, 8, 24}`
    so the lattice has strictly finite height across loops. -/
def offBucket (o : Int) : Int :=
  if o ≥ 24 then 24 else if o ≥ 8 then 8 else 0

/-- Abstract value of a 64-bit register or stack slot. -/
inductive AbsVal where
  /-- Known 64-bit constant (public). -/
  | const (v : BitVec 64)
  /-- Public pointer `base + off`. -/
  | ptr (base : PtrBase) (off : Int)
  /-- Public pointer `base + dynamicOffset` with lower-bound bucket `minOff ∈ {0, 8, 24}`. -/
  | ptrDyn (base : PtrBase) (minOff : Int)
  /-- Non-pointer value with secrecy taint (`true` = secret, `false` = public). -/
  | val (secret : Bool)
  deriving DecidableEq, Repr, BEq, Inhabited

namespace AbsVal

/-- Is the 64-bit value itself secret? (Public pointers to secret objects are NOT secret addresses.) -/
def isSecret : AbsVal → Bool
  | .val true => true
  | _ => false

/-- Resolve `.alloc pc` bases against the current allocation shape map. -/
def resolveAlloc (allocs : List (Nat × ObjShape)) : AbsVal → AbsVal
  | .ptr (.alloc pc) off =>
    let sh := match allocs.find? (·.1 == pc) with | some (_, s) => s | none => .pubObj
    .ptr (.heap sh) off
  | .ptrDyn (.alloc pc) b =>
    let sh := match allocs.find? (·.1 == pc) with | some (_, s) => s | none => .pubObj
    .ptrDyn (.heap sh) b
  | v => v

def joinBase (allocs : List (Nat × ObjShape)) (b1 b2 : PtrBase) : Option PtrBase :=
  if b1 == b2 then some b1
  else
    let s1 : Option ObjShape := match b1 with
      | .heap s => some s
      | .alloc pc => some ((allocs.find? (·.1 == pc)).map (·.2) |>.getD .pubObj)
      | .stack => none
    let s2 : Option ObjShape := match b2 with
      | .heap s => some s
      | .alloc pc => some ((allocs.find? (·.1 == pc)).map (·.2) |>.getD .pubObj)
      | .stack => none
    match s1, s2 with
    | some sh1, some sh2 => some (.heap (sh1.join sh2))
    | _, _ => none

/-- Finite-height join of two abstract values. -/
def join (allocs : List (Nat × ObjShape)) (a b : AbsVal) : AbsVal :=
  if a == b then a
  else if a.isSecret || b.isSecret then .val true
  else match a, b with
  | .ptr b1 o1, .ptr b2 o2 =>
    match joinBase allocs b1 b2 with
    | some (.stack) => if o1 == o2 then .ptr .stack o1 else .val false
    | some jb => if o1 == o2 then .ptr jb o1 else .ptrDyn jb (offBucket (min o1 o2))
    | none => .val false
  | .ptr b1 o1, .ptrDyn b2 o2 =>
    match joinBase allocs b1 b2 with
    | some (.stack) => .val false
    | some jb => .ptrDyn jb (offBucket (min o1 o2))
    | none => .val false
  | .ptrDyn b1 o1, .ptr b2 o2 =>
    match joinBase allocs b1 b2 with
    | some (.stack) => .val false
    | some jb => .ptrDyn jb (offBucket (min o1 o2))
    | none => .val false
  | .ptrDyn b1 o1, .ptrDyn b2 o2 =>
    match joinBase allocs b1 b2 with
    | some (.stack) => .val false
    | some jb => .ptrDyn jb (offBucket (min o1 o2))
    | none => .val false
  | _, _ => .val false

end AbsVal

/-- Flat 29-register file for `O(1)` kernel evaluation without list lookups. -/
structure RegFile where
  rax : AbsVal := .val false
  rcx : AbsVal := .val false
  rdx : AbsVal := .val false
  rbx : AbsVal := .val false
  rsp : AbsVal := .ptr .stack 0
  rbp : AbsVal := .val false
  rsi : AbsVal := .val false
  rdi : AbsVal := .val false
  r8  : AbsVal := .val false
  r9  : AbsVal := .val false
  r10 : AbsVal := .val false
  r11 : AbsVal := .val false
  r12 : AbsVal := .val false
  r13 : AbsVal := .val false
  r14 : AbsVal := .val false
  r15 : AbsVal := .val false
  cf  : AbsVal := .val false
  zf  : AbsVal := .val false
  sf  : AbsVal := .val false
  ovf : AbsVal := .val false
  pf  : AbsVal := .val false
  df  : AbsVal := .const 0
  ra  : AbsVal := .val false
  t0  : AbsVal := .val false
  t1  : AbsVal := .val false
  t2  : AbsVal := .val false
  t3  : AbsVal := .val false
  t4  : AbsVal := .val false
  t5  : AbsVal := .val false
  deriving DecidableEq, Repr, BEq, Inhabited

namespace RegFile

def get (rf : RegFile) : Reg → AbsVal
  | .rax => rf.rax | .rcx => rf.rcx | .rdx => rf.rdx | .rbx => rf.rbx
  | .rsp => rf.rsp | .rbp => rf.rbp | .rsi => rf.rsi | .rdi => rf.rdi
  | .r8  => rf.r8  | .r9  => rf.r9  | .r10 => rf.r10 | .r11 => rf.r11
  | .r12 => rf.r12 | .r13 => rf.r13 | .r14 => rf.r14 | .r15 => rf.r15
  | .cf  => rf.cf  | .zf  => rf.zf  | .sf  => rf.sf  | .ovf => rf.ovf
  | .pf  => rf.pf  | .df  => rf.df  | .ra  => rf.ra
  | .t0  => rf.t0  | .t1  => rf.t1  | .t2  => rf.t2
  | .t3  => rf.t3  | .t4  => rf.t4  | .t5  => rf.t5

def set (rf : RegFile) (r : Reg) (v : AbsVal) : RegFile :=
  match r with
  | .rax => { rf with rax := v } | .rcx => { rf with rcx := v }
  | .rdx => { rf with rdx := v } | .rbx => { rf with rbx := v }
  | .rsp => { rf with rsp := v } | .rbp => { rf with rbp := v }
  | .rsi => { rf with rsi := v } | .rdi => { rf with rdi := v }
  | .r8  => { rf with r8  := v } | .r9  => { rf with r9  := v }
  | .r10 => { rf with r10 := v } | .r11 => { rf with r11 := v }
  | .r12 => { rf with r12 := v } | .r13 => { rf with r13 := v }
  | .r14 => { rf with r14 := v } | .r15 => { rf with r15 := v }
  | .cf  => { rf with cf  := v } | .zf  => { rf with zf  := v }
  | .sf  => { rf with sf  := v } | .ovf => { rf with ovf := v }
  | .pf  => { rf with pf  := v } | .df  => { rf with df  := v }
  | .ra  => { rf with ra  := v }
  | .t0  => { rf with t0  := v } | .t1  => { rf with t1  := v }
  | .t2  => { rf with t2  := v } | .t3  => { rf with t3  := v }
  | .t4  => { rf with t4  := v } | .t5  => { rf with t5  := v }

def join (allocs : List (Nat × ObjShape)) (a b : RegFile) : RegFile :=
  let j := AbsVal.join allocs
  { rax := j a.rax b.rax, rcx := j a.rcx b.rcx, rdx := j a.rdx b.rdx, rbx := j a.rbx b.rbx,
    rsp := j a.rsp b.rsp, rbp := j a.rbp b.rbp, rsi := j a.rsi b.rsi, rdi := j a.rdi b.rdi,
    r8  := j a.r8  b.r8,  r9  := j a.r9  b.r9,  r10 := j a.r10 b.r10, r11 := j a.r11 b.r11,
    r12 := j a.r12 b.r12, r13 := j a.r13 b.r13, r14 := j a.r14 b.r14, r15 := j a.r15 b.r15,
    cf  := j a.cf  b.cf,  zf  := j a.zf  b.zf,  sf  := j a.sf  b.sf,  ovf := j a.ovf b.ovf,
    pf  := j a.pf  b.pf,  df  := j a.df  b.df,  ra  := j a.ra  b.ra,
    t0  := j a.t0  b.t0,  t1  := j a.t1  b.t1,  t2  := j a.t2  b.t2,
    t3  := j a.t3  b.t3,  t4  := j a.t4  b.t4,  t5  := j a.t5  b.t5 }

end RegFile

/-- Sorted association-list helpers for stack slots and allocation shapes. -/
def insertSortedInt (allocs : List (Nat × ObjShape)) (k : Int) (v : AbsVal) :
    List (Int × AbsVal) → List (Int × AbsVal)
  | [] => [(k, v)]
  | (k', v') :: rest =>
    if k < k' then (k, v) :: (k', v') :: rest
    else if k == k' then (k, v) :: rest
    else (k', v') :: insertSortedInt allocs k v rest

def joinSlotsGo (allocs : List (Nat × ObjShape)) (k1 : Int) (v1 : AbsVal)
    (xs : List (Int × AbsVal)) (recXs : List (Int × AbsVal) → List (Int × AbsVal)) :
    List (Int × AbsVal) → List (Int × AbsVal)
  | [] => (k1, AbsVal.join allocs v1 (.val false)) ::
          xs.map fun (k, v) => (k, AbsVal.join allocs v (.val false))
  | (k2, v2) :: ys =>
    if k1 < k2 then (k1, AbsVal.join allocs v1 (.val false)) :: recXs ((k2, v2) :: ys)
    else if k2 < k1 then (k2, AbsVal.join allocs (.val false) v2) :: joinSlotsGo allocs k1 v1 xs recXs ys
    else (k1, AbsVal.join allocs v1 v2) :: recXs ys

def joinSlots (allocs : List (Nat × ObjShape)) :
    List (Int × AbsVal) → List (Int × AbsVal) → List (Int × AbsVal)
  | [], ys => ys.map fun (k, v) => (k, AbsVal.join allocs (.val false) v)
  | (k1, v1) :: xs, ys => joinSlotsGo allocs k1 v1 xs (joinSlots allocs xs) ys

def upsertAlloc (pc : Nat) (sh : ObjShape) : List (Nat × ObjShape) → List (Nat × ObjShape)
  | [] => [(pc, sh)]
  | (p, s) :: rest =>
    if pc < p then (pc, sh) :: (p, s) :: rest
    else if pc == p then (p, s.join sh) :: rest
    else (p, s) :: upsertAlloc pc sh rest

def joinAllocsGo (p1 : Nat) (s1 : ObjShape) (xs : List (Nat × ObjShape))
    (recXs : List (Nat × ObjShape) → List (Nat × ObjShape)) :
    List (Nat × ObjShape) → List (Nat × ObjShape)
  | [] => (p1, s1) :: xs
  | (p2, s2) :: ys =>
    if p1 < p2 then (p1, s1) :: recXs ((p2, s2) :: ys)
    else if p2 < p1 then (p2, s2) :: joinAllocsGo p1 s1 xs recXs ys
    else (p1, s1.join s2) :: recXs ys

def joinAllocs : List (Nat × ObjShape) → List (Nat × ObjShape) → List (Nat × ObjShape)
  | [], ys => ys
  | (p1, s1) :: xs, ys => joinAllocsGo p1 s1 xs (joinAllocs xs) ys

/-- Abstract machine state at a program point. -/
structure AbsState where
  regs   : RegFile := {}
  stack  : List (Int × AbsVal) := [(0, .val false)]
  allocs : List (Nat × ObjShape) := []
  deriving DecidableEq, Repr, BEq, Inhabited

def AbsState.join (a b : AbsState) : AbsState :=
  let al := joinAllocs a.allocs b.allocs
  { regs := RegFile.join al a.regs b.regs,
    stack := joinSlots al a.stack b.stack,
    allocs := al }

/-- Constant-time / secrecy violation kinds. -/
inductive Leak where
  | secretBranch (pc : Nat) (targetLbl : Nat)
  | secretTarget (pc : Nat)
  | secretAddr   (pc : Nat)
  | secretVarTime (pc : Nat) (op : BinOp)
  deriving DecidableEq, Repr, BEq

/-- An effect the analysis could not model. Any of these makes a function not clean. -/
inductive Unknown where
  /-- A secret was stored through an address that is not a tracked pointer. -/
  | untrackedSecretStore (pc : Nat)
  /-- A secret was stored into the first 8 bytes of a heap object (its header). -/
  | headerSecretStore (pc : Nat)
  /-- A secret (or a pointer to one) was stored into a part of an argument object that the
      declared shape says is public. Other pointers to the same object would not see it. -/
  | shapeChangingStore (pc : Nat)
  /-- A call the analysis could not resolve, in a function whose specification does not set
      `trustUnresolvedCalls`. -/
  | unresolvedCall (pc : Nat)
  deriving DecidableEq, Repr, BEq

/-- Entry argument specification for a function. -/
inductive ArgSpec where
  | pubVal
  | secVal
  | objPtr (shape : ObjShape)
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Secrecy specification for the six System V AMD64 integer argument registers. -/
structure FnSecretSpec where
  rdi : ArgSpec := .pubVal
  rsi : ArgSpec := .pubVal
  rdx : ArgSpec := .pubVal
  rcx : ArgSpec := .pubVal
  r8  : ArgSpec := .pubVal
  r9  : ArgSpec := .pubVal
  /-- Assume every call the analysis cannot resolve is a Lean runtime helper: it does not branch
      on its arguments' secret payloads, and it returns a pointer to a heap object (see
      `applyExternalCall`). Off by default; an unresolved call is then an `Unknown`. -/
  trustUnresolvedCalls : Bool := false
  deriving DecidableEq, Repr, BEq, Inhabited

def ArgSpec.toAbsVal : ArgSpec → AbsVal
  | .pubVal => .val false
  | .secVal => .val true
  | .objPtr sh => .ptr (.heap sh) 0

def initState (spec : FnSecretSpec) : AbsState :=
  { regs := {
      rdi := spec.rdi.toAbsVal,
      rsi := spec.rsi.toAbsVal,
      rdx := spec.rdx.toAbsVal,
      rcx := spec.rcx.toAbsVal,
      r8  := spec.r8.toAbsVal,
      r9  := spec.r9.toAbsVal,
      rsp := .ptr .stack 0
    },
    stack := [(0, .val false)],
    allocs := [] }

/-- Evaluate an `Lprog.Expr` abstractly, returning `(abstractValue, varTimeViolations)`. -/
def evalExpr (pc : Nat) (rf : RegFile) : Expr Reg → AbsVal × List Leak
  | .reg r => (rf.get r, [])
  | .imm v => (.const v, [])
  | .un op e =>
    let (v, lk) := evalExpr pc rf e
    let out := match v with
      | .const c => .const (op.eval c)
      | .val true => .val true
      | _ => .val false
    (out, lk)
  | .bin op a b =>
    -- Self-clearing x86 idioms (`xor x, x`, `sub x, x`) always produce 0 regardless of inputs.
    if (op == .xor || op == .sub) && a == b then (.const 0, [])
    else
      let (va, lka) := evalExpr pc rf a
      let (vb, lkb) := evalExpr pc rf b
      let vtLeak :=
        if (op == .div || op == .divu || op == .rem || op == .remu) && (va.isSecret || vb.isSecret) then
          [Leak.secretVarTime pc op]
        else []
      let lks := lka ++ lkb ++ vtLeak
      -- Zero-annihilation (`x & 0`, `0 & x`, `x * 0`, `0 * x`)
      if (op == .and || op == .mul) && (va == .const 0 || vb == .const 0) then
        (.const 0, lks)
      else if va.isSecret || vb.isSecret then
        (.val true, lks)
      else
        let res : AbsVal := match op, va, vb with
          | _, .const ca, .const cb => .const (op.eval ca cb)
          | .add, .ptr base off, .const c => .ptr base (off + c.toInt)
          | .add, .const c, .ptr base off => .ptr base (off + c.toInt)
          | .sub, .ptr base off, .const c => .ptr base (off - c.toInt)
          | .add, .ptrDyn base b, .const c => .ptrDyn base (offBucket (b + c.toInt))
          | .add, .const c, .ptrDyn base b => .ptrDyn base (offBucket (b + c.toInt))
          | .add, .ptr (.heap sh) off, .val false => .ptrDyn (.heap sh) (offBucket off)
          | .add, .val false, .ptr (.heap sh) off => .ptrDyn (.heap sh) (offBucket off)
          | .add, .ptr (.alloc id) off, .val false => .ptrDyn (.alloc id) (offBucket off)
          | .add, .val false, .ptr (.alloc id) off => .ptrDyn (.alloc id) (offBucket off)
          | .add, .ptrDyn base b, .val false => .ptrDyn base b
          | .add, .val false, .ptrDyn base b => .ptrDyn base b
          | _, _, _ => .val false
        (res, lks)

def operandSecret (rf : RegFile) : LOperand Reg → Bool
  | .reg r => (rf.get r).isSecret
  | .imm _ => false
  | .cmp _ a b => operandSecret rf a || operandSecret rf b

/-- Read from an `ObjShape` at byte offset `off` (exact or lower-bounded). -/
def loadFromShape (sh : ObjShape) (off : Int) (w : Width) : AbsVal :=
  if off < 0 then .val true
  else if off + Int.ofNat w.bytes ≤ 8 then .val false -- lean_object header / refcount
  else match sh with
  | .pubObj => .val false
  | .scalarSec minSec =>
    if off + Int.ofNat w.bytes ≤ Int.ofNat minSec then .val false else .val true
  | .ptrFields minOff child =>
    if off + Int.ofNat w.bytes ≤ Int.ofNat minOff then .val false
    else if w == .b8 && off ≥ Int.ofNat minOff then .ptr (.heap child) 0
    else .val false
  | .pair f0 f1 =>
    if w == .b8 then
      if off == 8 then .ptr (.heap f0) 0
      else if off ≥ 16 then .ptr (.heap f1) 0
      else .val false
    else .val false

def ObjShape.hasSecret : ObjShape → Bool
  | .pubObj => false
  | .scalarSec _ => true
  | .ptrFields _ c => c.hasSecret
  | .pair a b => a.hasSecret || b.hasSecret

/-- Read from an `ObjShape` at an offset known only to be `≥ minOff`. The read may land anywhere
    from there on, so it is public only if nothing from there on can be secret. -/
def loadFromShapeDyn (sh : ObjShape) (minOff : Int) (w : Width) : AbsVal :=
  match sh with
  | .pubObj => .val false
  | .scalarSec _ => .val true
  | .ptrFields minF child =>
    if w == .b8 && minOff ≥ Int.ofNat minF then .ptr (.heap child) 0
    else .val child.hasSecret
  | .pair f0 f1 => .val (f0.hasSecret || f1.hasSecret)

def evalLoad (st : AbsState) (w : Width) (addr : AbsVal) : AbsVal :=
  match addr with
  | .ptr .stack off =>
    -- Any other 8-byte slot `[k, k+8)` that overlaps `[off, off + w.bytes)` and holds a secret
    -- makes the read secret, whether or not a slot is recorded at `off` itself.
    let overlapSecret := st.stack.any fun (k, v) =>
      k != off && decide (k < off + Int.ofNat w.bytes ∧ off < k + 8) && v.isSecret
    if overlapSecret then .val true
    else match st.stack.find? (·.1 == off) with
      -- An exact 8-byte slot returns its full AbsVal (preserving spilled pointers).
      | some (_, v) => if w == .b8 then v else .val v.isSecret
      | none => .val false
  | .ptr (.heap sh) off => loadFromShape sh off w
  | .ptr (.alloc pc) off =>
    let sh := (st.allocs.find? (·.1 == pc)).map (·.2) |>.getD .pubObj
    loadFromShape sh off w
  | .ptrDyn (.heap sh) minOff => loadFromShapeDyn sh minOff w
  | .ptrDyn (.alloc pc) minOff =>
    let sh := (st.allocs.find? (·.1 == pc)).map (·.2) |>.getD .pubObj
    loadFromShapeDyn sh minOff w
  -- A constant address is global data, assumed public.
  | .const _ => .val false
  -- Anything else is an address the analysis does not track: what is there may be secret.
  | _ => .val true

def inferFieldStoreShape (cur : ObjShape) (off : Int) (w : Width) (srcResolved : AbsVal) :
    Option ObjShape :=
  if off < 8 then none
  else if srcResolved.isSecret then
    some (.scalarSec (if off ≥ 24 && w == .b1 then 24 else 8))
  else match srcResolved with
    | .ptr (.heap ch) _ | .ptrDyn (.heap ch) _ =>
      if !ch.hasSecret then none
      else if off == 8 then some (.pair ch .pubObj)
      else if off == 16 then some (.pair .pubObj ch)
      else match cur with
        | .pair f0 f1 => some (.pair f0 (f1.join ch))
        | _ => some (.ptrFields 24 ch)
    | _ => none

/-- Write `src` (of width `w`) at stack offset `off`. A full 8-byte store replaces the slot at
    `off`. A narrower store can add taint to that slot but not remove it. Any other slot the write
    overlaps loses its pointer shape, and becomes secret if `src` is. -/
def storeStack (allocs : List (Nat × ObjShape)) (off : Int) (w : Width) (src : AbsVal)
    (slots : List (Int × AbsVal)) : List (Int × AbsVal) :=
  let hi := off + Int.ofNat w.bytes
  let others := slots.map fun (k, v) =>
    if k != off && decide (k < hi ∧ off < k + 8) then (k, AbsVal.val (v.isSecret || src.isSecret))
    else (k, v)
  let newVal : AbsVal :=
    if w == .b8 then src
    else
      let old := (others.find? (·.1 == off)).map (·.2) |>.getD (.val false)
      .val (old.isSecret || src.isSecret)
  insertSortedInt allocs off newVal others

/-- Abstract effect of a store. Returns the new state, whether a secret word was spilled to the
    stack, and, when a secret went somewhere the analysis cannot follow, which kind of `Unknown`. -/
def evalStore (pc : Nat) (st : AbsState) (w : Width) (addr src : AbsVal) :
    AbsState × Bool × Option Unknown :=
  let srcResolved := src.resolveAlloc st.allocs
  match addr with
  | .ptr .stack off =>
    let st' := { st with stack := storeStack st.allocs off w srcResolved st.stack }
    (st', srcResolved.isSecret, none)
  | .ptr (.alloc apc) off =>
    if off < 8 && srcResolved.isSecret then (st, false, some (.headerSecretStore pc))
    else
      let cur := (st.allocs.find? (·.1 == apc)).map (·.2) |>.getD .pubObj
      match inferFieldStoreShape cur off w srcResolved with
      | some sh => ({ st with allocs := upsertAlloc apc sh st.allocs }, false, none)
      | none => (st, false, none)
  | .ptr (.heap oldSh) off =>
    if off < 8 && srcResolved.isSecret then (st, false, some (.headerSecretStore pc))
    else match inferFieldStoreShape oldSh off w srcResolved with
      | some sh =>
        -- The object's shape is shared by every pointer to it, so it cannot be widened here.
        if oldSh.join sh == oldSh then (st, false, none)
        else (st, false, some (.shapeChangingStore pc))
      | none => (st, false, none)
  | .ptrDyn (.alloc apc) minOff =>
    if srcResolved.isSecret then
      ({ st with allocs := upsertAlloc apc (.scalarSec (if minOff ≥ 24 then 24 else 8)) st.allocs },
        false, none)
    else (st, false, none)
  | .ptrDyn (.heap sh) minOff =>
    if !srcResolved.isSecret then (st, false, none)
    else match sh with
      | .scalarSec m =>
        if minOff ≥ Int.ofNat m then (st, false, none) else (st, false, some (.shapeChangingStore pc))
      | _ => (st, false, some (.shapeChangingStore pc))
  | _ =>
    if srcResolved.isSecret then (st, false, some (.untrackedSecretStore pc)) else (st, false, none)

/-- Stack offsets currently holding secret scalar words. -/
def secretStackOffsets (st : AbsState) : List Int :=
  (st.stack.filter fun (_, v) => v.isSecret).map (·.1)

/-- Stack offsets strictly below `curRsp` still holding secret scalar words (dead frame residue). -/
def deadSecretStackOffsets (st : AbsState) : List Int :=
  let curRsp : Int := match st.regs.rsp with | .ptr .stack o => o | _ => 0
  (st.stack.filter fun (off, v) => decide (off < curRsp) && v.isSecret).map (·.1)

/-- System V AMD64 summary for an external Lean runtime / helper call (e.g. `lean_alloc_*`,
    `lean_dec_ref_cold`, `lean_array_push`, `lean_byte_array_push`, `Sha256.tagged`, `lean_nat_big_*`):
    preserves callee-saved `rbx, rbp, r12..r15, rsp` and stack slots. External runtime helpers return
    a Lean heap object pointer (or tagged scalar / void), never a raw unboxed secret memory address;
    container helpers (`lean_byte_array_push`, `lean_array_push`, `Sha256.tagged`, `lean_mk_array`)
    propagate secret payload shapes into the returned heap object while keeping its header public.

    That summary is an assumption about the callee. It is used only when `trusted` is set (from
    `FnSecretSpec.trustUnresolvedCalls`); otherwise the result of an unresolved call is a secret. -/
def applyExternalCall (pc : Nat) (st : AbsState) (retVal : Option AbsVal := none)
    (trusted : Bool := false) : AbsState :=
  let rf := st.regs
  let rdiR := rf.rdi.resolveAlloc st.allocs
  let rsiR := rf.rsi.resolveAlloc st.allocs
  let (raxVal, allocs') : AbsVal × List (Nat × ObjShape) :=
    match retVal with
    | some rv => (rv, st.allocs)
    | none =>
      let baseSh : ObjShape := match rdiR with
        | .ptr (.heap sh) _ | .ptrDyn (.heap sh) _ => sh
        | _ => .pubObj
      let inferredSh : ObjShape :=
        if rsiR.isSecret then
          -- e.g. `lean_byte_array_push(ba, secretByte)`
          baseSh.join (.scalarSec 24)
        else match rsiR with
          | .ptr (.heap (.scalarSec 24)) _ | .ptrDyn (.heap (.scalarSec 24)) _ =>
            -- e.g. `Sha256.tagged(tag, secretByteArray)` or `lean_byte_array_copy_slice`
            baseSh.join (.scalarSec 24)
          | .ptr (.heap ch) _ | .ptrDyn (.heap ch) _ =>
            -- e.g. `lean_array_push(arr, elem)` or `lean_mk_array(n, elem)`
            if ch == .pubObj then baseSh else baseSh.join (.ptrFields 24 ch)
          | _ => baseSh
      if inferredSh == .pubObj then
        (.ptr (.alloc pc) 0, st.allocs)
      else
        (.ptr (.alloc pc) 0, upsertAlloc pc inferredSh st.allocs)
  { st with
    allocs := allocs',
    regs := {
      rbx := rf.rbx, rbp := rf.rbp, rsp := rf.rsp,
      r12 := rf.r12, r13 := rf.r13, r14 := rf.r14, r15 := rf.r15,
      df  := rf.df,
      rax := if retVal.isNone && !trusted then .val true else raxVal,
      rdx := .val (retVal.isNone && !trusted)
    } }

/-- Summary report of checking a lifted function. -/
structure FnReport where
  name : String
  leaks : List Leak := []
  unknowns : List Unknown := []
  incomplete : Bool := false
  secretSpillStores : Nat := 0
  liveSecretSlotsAtCall : List Int := []
  unwipedSecretSlotsAtRet : List Int := []
  returnVal : Option AbsVal := none
  deriving DecidableEq, Repr, BEq, Inhabited

def joinOptVal (allocs : List (Nat × ObjShape)) : Option AbsVal → AbsVal → Option AbsVal
  | none, v => some v
  | some a, b => some (AbsVal.join allocs a b)

/-- No leak was found, nothing was left unmodelled, and the analysis ran to completion. -/
def FnReport.isTimingClean (r : FnReport) : Bool :=
  r.leaks.isEmpty && r.unknowns.isEmpty && !r.incomplete

def dedupUnknowns : List Unknown → List Unknown
  | [] => []
  | x :: xs => if xs.contains x then dedupUnknowns xs else x :: dedupUnknowns xs

def dedupLeaks : List Leak → List Leak
  | [] => []
  | x :: xs => if xs.contains x then dedupLeaks xs else x :: dedupLeaks xs

def dedupInts : List Int → List Int
  | [] => []
  | x :: xs =>
    let rest := dedupInts xs
    if rest.contains x then rest else x :: rest

def sortInts : List Int → List Int
  | [] => []
  | x :: xs =>
    let rec ins (a : Int) : List Int → List Int
      | [] => [a]
      | b :: bs => if a ≤ b then a :: b :: bs else b :: ins a bs
    ins x (sortInts xs)

/-- Collect ONLY labels that are branch/jump targets, and map them to instruction indices. -/
def collectTargets (body : Lcmd (Op Reg) Reg) : List (Nat × Nat) × List Nat :=
  let rec usedLbls : Lcmd (Op Reg) Reg → List Nat
    | [] => []
    | .Lgoto l :: rest => l :: usedLbls rest
    | .Lcond _ l :: rest => l :: usedLbls rest
    | .Ligoto _ cs :: rest => cs.map (·.2) ++ usedLbls rest
    | _ :: rest => usedLbls rest
  let targets := usedLbls body
  let rec mapLbls (pc : Nat) : Lcmd (Op Reg) Reg → List (Nat × Nat) × List Nat
    | [] => ([], [])
    | .Llabel _ l :: rest =>
      let (m, pcs) := mapLbls (pc + 1) rest
      if targets.contains l then ((l, pc) :: m, pc :: pcs) else (m, pcs)
    | _ :: rest => mapLbls (pc + 1) rest
  mapLbls 0 body

def mergeInState (pc : Nat) (st : AbsState) :
    List (Nat × AbsState) → List (Nat × AbsState) × Bool
  | [] => ([(pc, st)], true)
  | (p, old) :: rest =>
    if p == pc then
      let joined := old.join st
      if joined == old then ((p, old) :: rest, false)
      else ((p, joined) :: rest, true)
    else
      let (rest', ch) := mergeInState pc st rest
      ((p, old) :: rest', ch)

def enqueue (pc : Nat) (wl : List Nat) : List Nat :=
  if wl.contains pc then wl else wl ++ [pc]

/-- Core analyzer parameterized by an optional interprocedural callee resolver. -/
def analyzeBody (name : String) (body : Lcmd (Op Reg) Reg) (spec : FnSecretSpec)
    (resolveCall : Option (Nat → AbsState → Option (AbsVal × List Leak × List Unknown × Bool))) : FnReport :=
  let (lblToPc, mergePcs) := collectTargets body
  let lookupLbl (l : Nat) : Option Nat := (lblToPc.find? (·.1 == l)).map (·.2)
  let init := initState spec
  let trusted := spec.trustUnresolvedCalls
  let unresolved (pc : Nat) : List Unknown := if trusted then [] else [.unresolvedCall pc]
  let bodyArr := body -- pure List indexing for kernel reducibility

  let rec walkBlock (pc : Nat) (isStart : Bool) (st : AbsState)
      (inStates : List (Nat × AbsState)) (wl : List Nat) (acc : FnReport) (stepFuel : Nat) :
      List (Nat × AbsState) × List Nat × FnReport :=
    match stepFuel with
    | 0 => (inStates, wl, { acc with incomplete := true })
    | stepFuel' + 1 =>
      if !isStart && mergePcs.contains pc then
        let (inStates', ch) := mergeInState pc st inStates
        let wl' := if ch then enqueue pc wl else wl
        (inStates', wl', acc)
      else
        match bodyArr[pc]? with
        | none => (inStates, wl, { acc with incomplete := true })
        | some instr =>
          match instr with
          | .Llabel _ _ =>
            walkBlock (pc + 1) false st inStates wl acc stepFuel'
          | .Lopn op =>
            match op with
            | .set dst e =>
              let (v, lks) := evalExpr pc st.regs e
              let st' := { st with regs := st.regs.set dst v }
              let acc' := { acc with leaks := acc.leaks ++ lks }
              walkBlock (pc + 1) false st' inStates wl acc' stepFuel'
            | .load dst w _ addrE =>
              let (av, lks) := evalExpr pc st.regs addrE
              let addrLeak := if av.isSecret then [Leak.secretAddr pc] else []
              let loaded := if av.isSecret then .val true else evalLoad st w av
              let st' := { st with regs := st.regs.set dst loaded }
              let acc' := { acc with leaks := acc.leaks ++ lks ++ addrLeak }
              walkBlock (pc + 1) false st' inStates wl acc' stepFuel'
            | .store w addrE srcE =>
              let (av, lka) := evalExpr pc st.regs addrE
              let (sv, lks) := evalExpr pc st.regs srcE
              let addrLeak := if av.isSecret then [Leak.secretAddr pc] else []
              let (st', spilledSec, unk) := evalStore pc st w av sv
              let acc' := { acc with
                leaks := acc.leaks ++ lka ++ lks ++ addrLeak,
                unknowns := acc.unknowns ++ unk.toList,
                secretSpillStores := acc.secretSpillStores + (if spilledSec then 1 else 0) }
              walkBlock (pc + 1) false st' inStates wl acc' stepFuel'
            | .skip =>
              walkBlock (pc + 1) false st inStates wl acc stepFuel'
            | .trap =>
              (inStates, wl, acc)
          | .Lgoto lbl =>
            match lookupLbl lbl with
            | some tpc =>
              let (inStates', ch) := mergeInState tpc st inStates
              let wl' := if ch then enqueue tpc wl else wl
              (inStates', wl', acc)
            | none => (inStates, wl, { acc with incomplete := true })
          | .Lcond cnd lbl =>
            let brLeak := if operandSecret st.regs cnd then [Leak.secretBranch pc lbl] else []
            let acc' := { acc with leaks := acc.leaks ++ brLeak }
            match lookupLbl lbl with
            | some tpc =>
              let (inStates', ch) := mergeInState tpc st inStates
              let wl' := if ch then enqueue tpc wl else wl
              walkBlock (pc + 1) false st inStates' wl' acc' stepFuel'
            | none =>
              (inStates, wl, { acc' with incomplete := true })
          | .Ligoto e cands =>
            let (ev, lks) := evalExpr pc st.regs e
            let tgtLeak := if ev.isSecret then [Leak.secretTarget pc] else []
            let acc' := { acc with leaks := acc.leaks ++ lks ++ tgtLeak }
            let (inStates', wl', ok) := cands.foldl
              (fun (ins, w, good) (_, lbl) =>
                match lookupLbl lbl with
                | some tpc =>
                  let (ins', ch) := mergeInState tpc st ins
                  (ins', if ch then enqueue tpc w else w, good)
                | none => (ins, w, false))
              (inStates, wl, true)
            (inStates', wl', if ok then acc' else { acc' with incomplete := true })
          | .Lcall _ tgt =>
            let tgtLeak := match tgt with
              | .direct _ => []
              | .indirect e _ =>
                let (ev, lks) := evalExpr pc st.regs e
                lks ++ (if ev.isSecret then [Leak.secretTarget pc] else [])
            let liveSec := secretStackOffsets st
            let (retOpt, calleeLeaks, calleeUnknowns, calleeInc) := match tgt, resolveCall with
              | .direct f, some resolver =>
                match resolver f st with
                | some (rv, clks, cunk, inc) => (some rv, clks, cunk, inc)
                | none => (none, [], [], false)
              | _, _ => (none, [], [], false)
            let st' := applyExternalCall pc st retOpt trusted
            let acc' := { acc with
              leaks := acc.leaks ++ tgtLeak ++ calleeLeaks,
              unknowns := acc.unknowns ++ calleeUnknowns ++ (if retOpt.isNone then unresolved pc else []),
              incomplete := acc.incomplete || calleeInc,
              liveSecretSlotsAtCall := acc.liveSecretSlotsAtCall ++ liveSec }
            walkBlock (pc + 1) false st' inStates wl acc' stepFuel'
          | .Ltail tgt =>
            let tgtLeak := match tgt with
              | .direct _ => []
              | .indirect e _ =>
                let (ev, lks) := evalExpr pc st.regs e
                lks ++ (if ev.isSecret then [Leak.secretTarget pc] else [])
            let liveSec := deadSecretStackOffsets st
            let extRet := (applyExternalCall pc st none trusted).regs.rax.resolveAlloc st.allocs
            let (retVal, calleeLeaks, calleeUnknowns, calleeInc, resolved) := match tgt, resolveCall with
              | .direct f, some resolver =>
                match resolver f st with
                | some (rv, clks, cunk, inc) => (rv, clks, cunk, inc, true)
                | none => (extRet, [], [], false, false)
              | _, _ => (extRet, [], [], false, false)
            let acc' := { acc with
              leaks := acc.leaks ++ tgtLeak ++ calleeLeaks,
              unknowns := acc.unknowns ++ calleeUnknowns ++ (if resolved then [] else unresolved pc),
              incomplete := acc.incomplete || calleeInc,
              unwipedSecretSlotsAtRet := acc.unwipedSecretSlotsAtRet ++ liveSec,
              returnVal := joinOptVal st.allocs acc.returnVal retVal }
            (inStates, wl, acc')
          | .Lret =>
            let deadSec := deadSecretStackOffsets st
            let retResolved := st.regs.rax.resolveAlloc st.allocs
            let acc' := { acc with
              unwipedSecretSlotsAtRet := acc.unwipedSecretSlotsAtRet ++ deadSec,
              returnVal := joinOptVal st.allocs acc.returnVal retResolved }
            (inStates, wl, acc')
          | .Lext _ =>
            let liveSec := secretStackOffsets st
            let st' := applyExternalCall pc st none trusted
            let acc' := { acc with
              unknowns := acc.unknowns ++ unresolved pc,
              liveSecretSlotsAtCall := acc.liveSecretSlotsAtCall ++ liveSec }
            walkBlock (pc + 1) false st' inStates wl acc' stepFuel'
          | .Labort =>
            -- In single-function / symbol-filtered ELFs, an unresolved `call` becomes `Labort`
            -- immediately followed by the next instruction's `Llabel`; an undecoded instruction
            -- (e.g. SSE `movdqu`) is at the end (`Labort` followed by `Labort` or EOF).
            match bodyArr[pc + 1]? with
            | some (.Llabel _ _) =>
              let liveSec := secretStackOffsets st
              let st' := applyExternalCall pc st none trusted
              let acc' := { acc with
                unknowns := acc.unknowns ++ unresolved pc,
                liveSecretSlotsAtCall := acc.liveSecretSlotsAtCall ++ liveSec }
              walkBlock (pc + 1) false st' inStates wl acc' stepFuel'
            | _ =>
              (inStates, wl, { acc with incomplete := true })

  let rec solve (wl : List Nat) (inStates : List (Nat × AbsState)) (acc : FnReport) (fuel : Nat) :
      FnReport :=
    match fuel with
    | 0 => { acc with incomplete := true }
    | fuel' + 1 =>
      match wl with
      | [] =>
        { acc with
          leaks := dedupLeaks acc.leaks,
          unknowns := dedupUnknowns acc.unknowns,
          liveSecretSlotsAtCall := sortInts (dedupInts acc.liveSecretSlotsAtCall),
          unwipedSecretSlotsAtRet := sortInts (dedupInts acc.unwipedSecretSlotsAtRet) }
      | pc :: restWl =>
        match inStates.find? (·.1 == pc) with
        | none => solve restWl inStates acc fuel'
        | some (_, st) =>
          let (inStates', wl', acc') := walkBlock pc true st inStates restWl acc (body.length + 4)
          solve wl' inStates' acc' fuel'

  solve [0] [(0, init)] { name := name } (32 * (mergePcs.length + 2))

/-- Intraprocedural secrecy and stack-residue check of a single `Lfundef`.
    Computable in Lean's kernel (`decide`). -/
def checkFundef (fd : Lfundef (Op Reg) Reg) (spec : FnSecretSpec) : FnReport :=
  analyzeBody fd.name fd.body spec none

/-- Build a callee `FnSecretSpec` from the caller's abstract state at a call site. -/
def specFromState (st : AbsState) (trustUnresolvedCalls : Bool := false) : FnSecretSpec :=
  let toArg (v : AbsVal) : ArgSpec :=
    match v.resolveAlloc st.allocs with
    | .val true => .secVal
    | .ptr (.heap sh) _ | .ptrDyn (.heap sh) _ => .objPtr sh
    | _ => .pubVal
  { rdi := toArg st.regs.rdi,
    rsi := toArg st.regs.rsi,
    rdx := toArg st.regs.rdx,
    rcx := toArg st.regs.rcx,
    r8  := toArg st.regs.r8,
    r9  := toArg st.regs.r9,
    trustUnresolvedCalls := trustUnresolvedCalls }

/-- Interprocedural secrecy check over a multi-function `Lprog`, following direct `Lcall`/`Ltail`
    edges up to call depth `callDepth` (handling self-tail-recursion via fixed-point iteration). -/
def checkProgFn (prog : Lprog (Op Reg) Reg) (fnIdx : Nat) (spec : FnSecretSpec) :
    Nat → FnReport
  | 0 =>
    match prog[fnIdx]? with
    | some fd => checkFundef fd spec
    | none => { name := s!"fn#{fnIdx}", incomplete := true }
  | depth + 1 =>
    match prog[fnIdx]? with
    | none => { name := s!"fn#{fnIdx}", incomplete := true }
    | some fd =>
      let resolver (callee : Nat) (callerSt : AbsState) : Option (AbsVal × List Leak × List Unknown × Bool) :=
        if callee == fnIdx then
          let sub := checkFundef fd (specFromState callerSt spec.trustUnresolvedCalls)
          some (sub.returnVal.getD (.val false), sub.leaks, sub.unknowns, sub.incomplete)
        else
          let sub := checkProgFn prog callee (specFromState callerSt spec.trustUnresolvedCalls) depth
          if sub.incomplete then
            let cspec := specFromState callerSt spec.trustUnresolvedCalls
            let fallback : AbsVal :=
              match cspec.rdi, cspec.rsi, cspec.rdx with
              | .objPtr sh, _, _ => .ptr (.heap sh) 0
              | _, .objPtr sh, _ => .ptr (.heap sh) 0
              | _, _, .objPtr sh => .ptr (.heap sh) 0
              | _, _, _ => .val true
            some (sub.returnVal.getD fallback, sub.leaks, sub.unknowns, true)
          else
            some (sub.returnVal.getD (.val false), sub.leaks, sub.unknowns, false)
      analyzeBody fd.name fd.body spec (some resolver)

end SiloAsm.Secrecy
