# `@[secret]`: Confidentiality, Constant-Time Codegen, and Zeroization in the Lean 4 Compiler

Status: design specification / RFC, layered cleanly beside `uniqueness-v2` (`doc/dev/uniqueness.md`). Sections 1 to 5 state the design; section 6 says what the `secret-v1` fork does today and where it falls short of the design.
Kernel impact: none (zero kernel changes; annotations live in compiler side-tables and erase before kernel type-checking).
Unannotated code impact: byte-identical C output, zero runtime overhead.

## 1. Motivation and Separation of Concerns

Proofs in Lean 4's kernel establish what a function computes on mathematical values. When that function handles cryptographic keys, nonces, or field/scalar elements (`SecpCt`), four properties of the compiled machine code determine whether secrets stay confidential at run time:

1. **No secret-dependent control flow or memory addresses.** Lowering through LCNF (`findJoinPoints`, `Simp/JpCases`, `ExpandResetReuse`) and LLVM (`-O2`/`-O3`) can turn branchless source expressions into conditional jumps (`jcc`), variable-latency instructions (`div`/`rem`), or table lookups indexed by secret bits — and, as our multi-pass round-trip study demonstrates, once an `if`/`cases` split enters LCNF across heap projections, LLVM `-O3` cannot recover branchless `cmov` (`dudect` $|t| = 34\text{--}91$ on Intel Xeon Emerald Rapids).
2. **No SIMD auto-vectorization behind formal lifters' backs.** At `-O3`, LLVM auto-vectorizes scalar masking loops and limb checks into SSE/NEON instructions unless constrained per function.
3. **No unwiped register or stack-spill residue.** Under System V x86-64 (only 6 callee-saved GPRs), calling `lean_alloc_ctor` *after* loading or computing secret limbs spills 2 to 32 live secret words onto the stack frame (`[-64(%rsp)]..[-16(%rsp)]`), and 1,027-instruction kernels such as `Fe.mul` spill intermediate limbs under 15-GPR register pressure without zeroing them before `ret`.
4. **Deterministic heap zeroization before `free`.** Naive `memset(payload, 0, sz)` before `lean_free_small_object` is deleted by Clang `-O3` Dead Store Elimination (`SiloAsm.HardenedProofs.naive_fewipe_dse_eliminated`: the lifted function has no zeroing stores), and `lean_dec_ref` only frees when `m_rc` reaches `0`, so an unintended second reference silently defers zeroization.

### Why `@*` stays separate on its own, while `@[secret]` requires and uses `@*`

`uniqueness-v2` introduces `@* T`, `@*? T`, `Lend.lean` ("keeps nothing" borrows), and `claim%` to enforce **aliasing contracts (`m_rc == 1`)** at compile time. Rather than supporting general reference-counted sharing (`m_rc > 1`) on secret heap objects — which would allow an accidental second reference to silently defer `lean_dec_ref` zeroization, trigger cold-path `lean_alloc_ctor` copies, and emit atomic `lock subl` decrements — **`@[secret]` is a strict one-way layer on top of `@*` uniqueness**:

- **`@* T` without `@[secret]`** remains pure, general-purpose uniqueness for arrays, `qsort`, `unionfind`, and `silo-os` DMA `Region`s: arbitrary branching is allowed and `free` pays zero wiping or register-scrubbing cost.
- **`@[secret]` requires `@*` unique ownership (`m_rc == 1`) + `@&` lending (`keepsNothing`) — never `m_rc > 1` reference counting:**
  - Every heap object of a `@[secret]` type has **at most one owner (`m_rc == 1`)** at every point in its life; `Uniqueness/Check.lean` rejects sharing a secret (known gap, still open after [posix4e/lean4#2](https://github.com/posix4e/lean4/pull/2): projecting a field out of a unique secret pair still emits `lean_inc_ref`).
  - **Lending (`@& T` / `Lend.lean`) replaces reference counting for multi-use reads:** functions like `Fe.mul (a b : @& Fe) : @* Fe`, `Fe.sqr a := Fe.mul a a`, and `Point.add (p q : @& Point) : @* Point` only project scalar limbs (`keepsNothing = true`), so callers lend `@*` values across multiple calls with **zero `inc` and zero `dec`** while retaining `m_rc == 1`.
  - Any signature taking or returning a `@[secret]` heap type without `@*` (unique owner) or `@&` (non-escaping borrow) — and any body that tries to share/duplicate a secret, capture it in an escaping closure, or hoist it into a static `m_rc == 0` constant (unless `@pub`) — is **rejected at compile time**.

| Property | `@* T` Alone (`uniqueness-v2`) | `@[secret]` (Requires & Uses `@*` / `@&`) |
|---|---|---|
| **Core invariant** | Single reference (`m_rc == 1`) | Single reference (`m_rc == 1`, lent via `@&`) *and* constant-time + zeroized |
| **Primary workloads** | Zero-copy arrays, `qsort`, `unionfind`, DMA `Region`s | Field/scalar/group arithmetic (`Fe`, `Sc`, `Point`), keys, nonces, `SecretBuffer` |
| **Branching allowed?** | Yes (arbitrary branches on unique data) | No branches/indices on secret values (unless `declassify%`) |
| **`m_rc > 1` sharing?** | No (`m_rc == 1` enforced statically) | **Forbidden** (`@*` move/in-place or `@&` `keepsNothing` borrow only; the fork still emits `lean_inc_ref` when a field is projected out of a unique secret pair, and this is still open after [posix4e/lean4#2](https://github.com/posix4e/lean4/pull/2)) |
| **Heap free & reuse** | Normal `lean_free_object`; runtime `isShared` kept | **`lean_wipe_free_ctor`** on drop of a whole owned secret (`0` RC checks, `0` `lock subl`, in the cases tested) + **`isShared` elided** |

---

## 2. Surface Design

One unified attribute, `@[secret]`, applies to both **type declarations** and **function declarations**, complemented by one side-table binder mark (`@pub T`), one explicit escape (`declassify%`), four zero-proof-overhead `Init` primitives (`CT.*`), and one fixed-capacity byte container (`SecretBuffer`).

### 2.1 `@[secret]` on fixed-layout types

```lean
@[secret]
structure Fe where
  a0 : UInt64
  a1 : UInt64
  a2 : UInt64
  a3 : UInt64
```

Marking an inductive/structure type `@[secret]` records its compile-time constructor layout(s) in `secretTypeExt : SimplePersistentEnvExtension Name NameSet`:

- **Eligibility:** Every constructor of a `@[secret]` inductive type must have fixed compile-time scalar/object size (`CtorInfo.size`, `CtorInfo.usize`, `CtorInfo.ssize`); dynamic variable-capacity containers (`Array`, `ByteArray`, `String`) are rejected on `@[secret]` with a diagnostic pointing to `SecretBuffer` (section 2.4). Design intent: `@[secret]` fields of a `@[secret]` type are wiped when the parent is released. Today, on drop of a whole owned secret, `EmitC` wipes its direct `@[secret]` child constructors and then the parent cell (`emitSecretSingleWipe`); projecting a field out of a unique secret pair frees the sibling without wiping it (lean-unique #2).
- **Uniqueness requirement (`@[secret]` $\implies$ `@*` / `@&`):** Every parameter of a `@[secret]` heap type must be written `@* T` (unique owner) or `@& T` (lent reader, verified by `Lend.lean` to keep no reference), and every returned `@[secret]` heap value must carry `@* T`. Unannotated shared `(x : Fe)` or `: Fe` signatures are rejected at compile time, with the intent that `m_rc > 1` never arises on a secret object.
- **Effect on RC lowering:** The uniqueness checker rejects sharing a secret; in the cases tested, drops of a whole owned secret emit `lean_wipe_free_ctor(o, num_objs, scalar_sz)` with no `if (lean_is_exclusive(o))` branch and no `lean_dec_ref` (section 4.1). The defects of `secret-v1` are listed in section 6.
- **Effect on constant hoisting:** `extractClosed` and `detectSimpleGround` never hoist a constructor of a `@[secret]` type into a persistent static `m_rc == 0` global (`static const lean_ctor_object`), unless explicitly marked `@pub`, so secret temporaries never become immortal read-only `.rodata`/`.data` objects.
- **Effect on taint:** Any parameter or projection of a `@[secret]` type carries secret taint inside `@[secret]` functions. Outside them nothing is checked: a non-`@[secret]` function can branch on a field of a secret on `secret-v1` until [posix4e/lean4#2](https://github.com/posix4e/lean4/pull/2) was merged ([lean-unique#1](https://github.com/posix4e/lean-unique/issues/1), fixed in posix4e/lean4#2, merged 2026-12-11).

### 2.2 `@[secret]` on functions, `@pub T`, and `declassify%`

```lean
@[secret]
def Fe.choose (m : UInt64) (a b : @& Fe) : @* Fe :=
  ⟨CT.select m a.a0 b.a0, CT.select m a.a1 b.a1,
   CT.select m a.a2 b.a2, CT.select m a.a3 b.a3⟩

@[secret]
def Fe.powVarPublicExp (base : @& Fe) (exp : @pub UInt64) : @* Fe := ...

@[secret]
def Fe.ctEq (a b : @& Fe) : Bool :=
  let d := (a.a0 ^^^ b.a0) ||| (a.a1 ^^^ b.a1) ||| (a.a2 ^^^ b.a2) ||| (a.a3 ^^^ b.a3)
  declassify% "field equality verdict" (CT.isZero64 d == 1)
```

- **Fail-closed parameter taint:** Inside a `@[secret]` function, **every parameter defaults to secret** — including raw scalar parameters like `(m : UInt64)` in `Fe.choose` or `(bit : UInt64)` in `CT.mask`. Forgetting an annotation therefore fails closed instead of silently allowing `if m == 0` (the Regime-3 leak).
- **Public literals, lengths, and `@pub T`:**
  - Compile-time scalar literals (`0`, `64`, `0x1000003d1`) and public container metadata (`SecretBuffer.size`) are **untainted**, so fixed-bound loops (`for i in [:64]`, `0...buf.size`) pass with zero annotation.
  - Parameters that are genuinely public by protocol specification carry `(n : @pub USize)` or `(pk : @pub PubKey)`. Exactly like `@* T` in `uniqueness-v2` (`uniqueSigExt`), `@pub T` is recorded in `secretSigExt` during elaboration and **stripped from the environment's `Expr` type**. The kernel, tactics, `#check`, and unification see plain `T`. `@pub` on a result is not checked today (lean-unique #1).
- **Explicit declassification (`declassify% "reason" e`):**
  - Mirrors `claim% "name" e` in `uniqueness-v2`: an explicit, grep-auditable marker stating that the value of `e` (typically a 1-bit `Bool` tag/signature/equality verdict) intentionally crosses from secret taint to public control flow.
  - At compile time, `declassify%` untaints its result after inserting a `CT.barrier` on the underlying scalar so LLVM cannot hoist upstream secret branches across the declassification point.

### 2.3 Zero-proof-overhead `Init` constant-time primitives (`Lean.Data.CT` / `Init.Data.CT`)

```lean
namespace CT

/-- Identity in the kernel (`rfl`); 0-byte register value barrier in C (`asm volatile("" : "+r"(x))`). -/
@[extern "lean_ct_barrier_u64", secret]
def barrier64 (x : UInt64) : UInt64 := x

/-- All-ones mask when `bit != 0`, all-zeros when `bit == 0`, protected against range/branch folding. -/
@[inline, secret]
def mask64 (bit : UInt64) : UInt64 :=
  (0 : UInt64) - barrier64 ((bit ||| (0 - bit)) >>> 63)

/-- Constant-time bitwise mux: returns `a` when `m = 0xffff_ffff_ffff_ffff`, `b` when `m = 0`. -/
@[inline, secret]
def select64 (m a b : UInt64) : UInt64 :=
  b ^^^ (barrier64 m &&& (a ^^^ b))

/-- Constant-time 64-bit zero test returning `1 : UInt64` iff `x == 0`, `0` otherwise. -/
@[inline, secret]
def isZero64 (x : UInt64) : UInt64 :=
  let d := barrier64 x
  (((d ||| (0 - d)) >>> 63) ^^^ 1)

end CT
```

Because `CT.barrier64` has Lean definition `x`, **every existing `SecpCt` correctness theorem proves unchanged** (`simp [CT.barrier64]` or `rfl`), while `EmitC` lowers `@[extern "lean_ct_barrier_u64"]` to an inline function in `lean.h`:

```c
static inline uint64_t lean_ct_barrier_u64(uint64_t x) {
#if defined(__GNUC__) || defined(__clang__)
    __asm__ __volatile__("" : "+r"(x));
#endif
    return x;
}
```

### 2.4 Fixed-capacity `SecretBuffer` (no silent reallocating `ByteArray.push`)

In `src/runtime/object.cpp`, `lean_byte_array_push` and `lean_byte_array_copy_slice` call `lean_sarray_ensure_capacity`, which allocates a larger `lean_sarray_object`, copies bytes, and calls `lean_dec_ref` on the old buffer *without* zeroing it. Polluting `lean_sarray_object`'s `m_other` header bits would touch every `ByteArray` free in the runtime.

Instead, variable-length secret bytes use a dedicated fixed-capacity `SecretBuffer` (`opaque SecretBuffer` backed by an external object whose finalizer calls `lean_memzero_explicit(data, cap)` before `lean_dealloc`, matching `Region` in `uniqueness-v2`):

```lean
@[secret] opaque SecretBuffer : Type

@[extern "lean_secret_buf_alloc", secret]
opaque SecretBuffer.alloc (cap : @pub USize) : @* SecretBuffer

@[extern "lean_secret_buf_size", secret]
opaque SecretBuffer.size (b : @& SecretBuffer) : @pub USize

@[extern "lean_secret_buf_uget", secret, unique_prim]
opaque SecretBuffer.uget (b : @& SecretBuffer) (i : @pub USize) (h : i.toNat < b.size.toNat) : UInt8

@[extern "lean_secret_buf_uset", secret, unique_prim]
opaque SecretBuffer.uset (b : @* SecretBuffer) (i : @pub USize) (v : UInt8)
    (h : i.toNat < b.size.toNat) : @* SecretBuffer

@[extern "lean_secret_buf_ct_eq", secret]
opaque SecretBuffer.ctEq (a b : @& SecretBuffer) : UInt64

@[extern "lean_secret_buf_wipe", secret]
opaque SecretBuffer.wipe (b : @* SecretBuffer) : Unit
```

- Capacity is fixed at creation (`alloc`), so **no operation ever silently reallocates and leaves an unwiped copy**.
- `@* SecretBuffer` is meant to guarantee `m_rc == 1` (the uniqueness check that this rests on accepted a sharing program on `secret-v1` until posix4e/lean4#2 was merged, [lean-unique#7](https://github.com/posix4e/lean-unique/issues/7)) across in-place `uset` writes and deterministic `wipe`, while the external object's finalizer guarantees `lean_memzero_explicit` even if dropped on an error path. On `secret-v1` until posix4e/lean4#2 was merged an unused `SecretBuffer.wipe` was removed by the compiler ([lean-unique#2](https://github.com/posix4e/lean-unique/issues/2); fixed in [posix4e/lean4#2](https://github.com/posix4e/lean4/pull/2), merged 2026-12-11).
- `i : @pub USize` statically rejects secret-indexed memory lookups (`S-box` cache timing leaks) at compile time!
---

## 3. Static LCNF Secrecy & Constant-Time Pass (`LCNF/Secret/Check.lean`)

### 3.1 Where the check runs in `Passes.lean`

Exactly like `Uniqueness/Check.lean`, the static secrecy check runs **at the end of the `.mono` phase, right after `saveMono` and before `extractClosed` and `toImpure`**:

```text
monoPassesNoLambda := #[
  extendJoinPointContext (phase := .mono) (occurrence := 1),
  simp (occurrence := 5) (phase := .mono),
  elimDeadBranches,
  cse (occurrence := 2) (phase := .mono),
  saveMono,             -- End of mono phase (Uniqueness.check & Secret.check run here)
  inferVisibility (phase := .mono),
  extractClosed,        -- Respects both Uniqueness non-hoist set and @[secret] types
  toImpure,
]
```

Running right after `saveMono` has four major advantages:

1. **Typed, pure SSA with structure projections already lowered (`structProjCases`).** Every limb read (`a.a0`) is an explicit `cases` projection; lambdas are lifted (`lambdaLifting`); loops are specialized helper declarations.
2. **Sees what the optimizer actually did.** If `simp` or `elimDeadBranches` or boolean short-circuiting turned an expression into a `cases` branch on a secret-derived value, the check catches the post-simplification code that `toImpure` is about to lower.
3. **Zero cost on non-`@[secret]` batches.** A compilation batch is checked if and only if at least one declaration in the batch carries `@[secret]` or constructs/projects a `@[secret]` type (`importedSecretExt`, mirroring `importedAskExt` in `uniqueness-v2`). Every other module in `Init`, `Std`, `Lean`, and user code skips the pass in $O(1)$ per declaration and compiles to byte-identical C.
4. **Controls `simp` / `JpCases` / `CSE` upstream inside `@[secret]` batches.** Just as `Uniqueness.instrument` prevents `CSE` from merging two `@*` allocations, inside a `@[secret]` declaration:
   - `Simp/JpCases.lean` does not split join points across constructor branches when the scrutinee is secret-tainted;
   - `extractClosed` and `detectSimpleGround` never hoist a `@[secret]` value into a persistent static `m_rc == 0` constant.

### 3.2 Abstract taint lattice and transfer rules

Each live `FVarId` in `Secret/Check.lean` carries a taint lattice value $\tau \in \{\mathsf{Pub}, \mathsf{Sec}\}$ (or a small tree of `TShape` nodes for containers/tuples holding mixed `@pub` and secret fields, reusing `Uniqueness/Contract.lean`'s `TShape` machinery):

- **Entry state of `@[secret] def f (p₁ … pₙ)`:**
  - `τ(pᵢ) = Pub` if `pᵢ` is marked `@pub` in `secretSigExt` (or is a type/instance erasure);
  - `τ(pᵢ) = Sec` otherwise (fail-closed).
- **Literals and public metadata:**
  - `.lit _` $\mapsto \mathsf{Pub}$;
  - calls returning `@pub` in `secretSigExt` (such as `SecretBuffer.size`) $\mapsto \mathsf{Pub}$;
  - `declassify% "reason" x` $\mapsto \mathsf{Pub}$ (and emits a `CT.barrier` wrap around `x`).
- **Pure propagation (`let x := e`):**
  - Safe constant-time arithmetic/bitwise primitives (`UInt*.add`, `sub`, `mul`, `and`, `or`, `xor`, `not`, `CT.*`, fixed-amount shifts `shiftLeft`/`shiftRight` where the shift amount has $\tau = \mathsf{Pub}$): $\tau(x) = \bigsqcup_{a \in \text{args}} \tau(a)$.
- **Rejected operations when operand taint is $\mathsf{Sec}$ (compile-time error with call-site position via `secretCallSiteExt`):**
  1. **Secret control flow (`cases discr`):** `τ(discr) = Sec` is rejected (`error: @[secret] function branches on secret value 'm'; use CT.select / CT.mask or explicit declassify%`). Note that `cases a` on a single-constructor structure (`Fe.mk a0 a1 a2 a3` from `structProjCases`) has 1 alternative (no branch!) and simply propagates `τ(a)` to `a0..a3`! Only multi-alternative `cases` (`alts.size > 1`, such as `Bool`, `Decidable`, `Nat`, `Option`, `Except`) require `τ(discr) = Pub`.
  2. **Variable-latency arithmetic:** integer division/remainder (`UInt*.div`, `mod`, `Nat.div`, `Nat.mod`), floating-point operations, and `Nat` bignum operations (`Nat.add`, `Nat.mul`, etc., which branch on `lean_is_scalar` small-int tags — our Regime-5 `1,152x` timing collapse!) when any argument has $\tau = \mathsf{Sec}$.
  3. **Secret shift counts:** `a <<< s` or `a >>> s` when $\tau(s) = \mathsf{Sec}$ (architectural/microarchitectural shift-count hazards and `s ≥ 64` clamping branches in Lean's `UInt64.shiftLeft`!). Wait: note that Lean's default `UInt64.shiftRight a b` reduces `b % 64` (`and $63`), which is branchless on `UInt64`, whereas `Nat` shifts branch; requiring `τ(s) = Pub` (or `CT.shrVar` where explicitly constant-time) prevents accidental variable-shift leaks.
  4. **Secret memory indexing:** `Array.uget`/`fget`/`get!`, `ByteArray.uget`, `SecretBuffer.uget`/`uset` when the index has $\tau = \mathsf{Sec}$.
  5. **Unchecked callees:** calling a non-`@[secret]` function with any argument of taint $\mathsf{Sec}$ is rejected unless it is a compiler-synthesized specialized loop/lambda helper of the current batch (which `Secret/Check.lean` follows interprocedurally to fixed point, exactly as `Uniqueness/Check.lean` §3 follows loop helpers!).

---

## 4. Impure & C-Backend Hardening (`ExplicitRC`, `ExpandResetReuse`, `EmitC`)

### 4.1 Automatic heap zeroization before free (`@[secret]` types)

In `src/include/lean/lean.h`, we add a portable explicit-zeroize helper immune to Clang/GCC `-O3` Dead Store Elimination:

```c
static inline void lean_memzero_explicit(void * ptr, size_t len) {
    if (len > 0) {
        __builtin_memset(ptr, 0, len);
#if defined(__GNUC__) || defined(__clang__)
        __asm__ __volatile__("" : : "r"(ptr) : "memory");
#else
        atomic_signal_fence(memory_order_seq_cst);
#endif
    }
}

static inline void lean_wipe_free_ctor(lean_object * o, unsigned num_objs, unsigned scalar_sz) {
    for (unsigned i = 0; i < num_objs; i++) {
        lean_dec(lean_ctor_get(o, i));
    }
    size_t payload_sz = sizeof(void*) * (size_t)num_objs + (size_t)scalar_sz;
    lean_memzero_explicit((uint8_t*)o + sizeof(lean_ctor_object), payload_sz);
    lean_free_small_object(o);
}
```

Why compile-time `(num_objs, scalar_sz)` + `@*` (`m_rc == 1`) makes this tiny and exact:
1. As `lean.h` line 624 notes (`"The runtime does not track the size of the scalar size area"`), `lean_free_object` does not know a constructor's scalar byte size without querying allocator page metadata, whereas `ExplicitRC.lean` (`VarInfo.ctorInfo`) already knows the exact `CtorInfo` (`size`, `usize`, `ssize`) of every `@[secret]` structure.
2. Because `@[secret]` requires `@*` unique ownership, the design has **no `if (lean_is_exclusive(o))` fallback to `lean_dec_ref`**: a `dec` or `del` on a whole owned `@[secret]` constructor emits `lean_wipe_free_ctor(x, objs, scalarBytes)` directly, and does so in the cases tested. On that path `EmitC` first wipes the direct `@[secret]` child constructors, then the parent cell; other object fields get `lean_dec`, as in the helper above. On `secret-v1` until posix4e/lean4#2 was merged, reading a field of a secret nested in another secret gave a double free ([lean-unique#9](https://github.com/posix4e/lean-unique/issues/9)); [posix4e/lean4#2](https://github.com/posix4e/lean4/pull/2) (merged 2026-12-11) releases a child that is still held instead of wiping and freeing it.
  - Planned: multi-constructor `@[secret]` inductives emit a small generated tag-switch wipe helper `l_<Type>___wipe(lean_object*)` using each constructor's exact `CtorInfo`.
  - On a `reset` + `reuse` fast path where `c₁` and `c₂` have identical sizes (`mayReuse` already enforces `c₁.size == c₂.size && c₁.usize == c₂.usize && c₁.ssize == c₂.ssize`), every scalar/object slot is immediately overwritten in place by the new constructor's fields — zero extra wipe or allocation needed!

### 4.2 Three-layer elimination of x86-64 stack-spill and register residue

Inside `@[secret]` functions, `ExpandResetReuse.lean` and `EmitC.lean` apply all three layers agreed upon:

1. **Layer 1 — `@*` unique in-place `reset`/`reuse` specialization (`ExpandResetReuse.lean`):**
   Because every owned `@[secret]` parameter is `@*` unique (sharing is rejected by `Uniqueness/Check.lean`), `isShared origAllocId` in `reset nFields origAllocId` is statically `false`! `ExpandResetReuse` elides `isShared` and `mkSlowPath` (`lean_alloc_ctor` / `lean_dec_ref`) altogether, emitting only `mkFastPath`. Result: **zero calls** inside in-place `@[secret]` kernels (`Fe.add (a : @& Fe) (b : @* Fe) : @* Fe`), zero RC branches, zero `lock` instructions, and zero call-clobber spills.
2. **Layer 2 — Hoist fresh constructor allocation ahead of `@&` scalar limb loads (`ToImpure` / `EmitC`):**
   When a `@[secret]` function lends all of its inputs (`Fe.mul (a b : @& Fe) : @* Fe`, `Fe.addFresh (a b : @& Fe) : @* Fe`) and allocates a fresh `@*` scalar-only constructor, `v_out = lean_alloc_ctor(tag, 0, scalar_sz)` is hoisted to function entry **before** the first `sproj` load of `@[secret]` inputs — ensuring zero secret limbs are live in caller-saved registers across `lean_alloc_ctor` (`liveSecretSlotsAtCall = []`, `unwipedSecretSlotsAtRet = []`).
3. **Layer 3 — Per-function `no-SIMD`, `zero_call_used_regs("used")`, and epilogue stack scrub (`EmitC.lean`):**
   - Tried on Lean's bundled LLVM/Clang (`clang 23.1.0`) for both `x86_64-unknown-linux-gnu` and `aarch64-apple-darwin`, `EmitC.emitDecl` prefixes `@[secret]` C function definitions with `LEAN_SECRET_FN_ATTR`:

     ```c
     #if defined(__clang__) || defined(__GNUC__)
     #  if defined(__x86_64__)
     #    define LEAN_SECRET_FN_ATTR __attribute__((zero_call_used_regs("used"), target("no-sse,no-mmx")))
     #  elif defined(__aarch64__)
     #    define LEAN_SECRET_FN_ATTR __attribute__((zero_call_used_regs("used"), target("+nofp+nosimd")))
     #  else
     #    define LEAN_SECRET_FN_ATTR __attribute__((zero_call_used_regs("used")))
     #  endif
     #else
     #  define LEAN_SECRET_FN_ATTR
     #endif
     ```

   - **What `target("no-sse,no-mmx")` / `target("+nofp+nosimd")` solves:** disables LLVM auto-vectorization **per `@[secret]` function** rather than requiring global `-mno-implicit-float -fno-vectorize` flags on the whole binary — keeping non-secret code vectorized while keeping `@[secret]` functions in the integer ISA that `machine-checked` lifts (with **0.0 TSC-tick overhead** measured on Intel Xeon Gold 6526Y for `Fe.add`, `Fe.sub`, and `Fe.mul`; the raw data is not yet in the repository).
   - **What `zero_call_used_regs("used")` solves:** emits `xorl %ecx, %ecx; ...` (x86-64) or `mov x1, #0; ...` (arm64) before every `ret`, clearing all caller-saved registers that held intermediate limbs.
   - **What outer-wrapper stack scrubbing (`@[secret (scrubStack := N)]` or automatic on high-register-pressure `@[secret]` entrypoints) solves:** for 1,000+-instruction kernels like `Fe.mul` where 15-GPR register pressure spills intermediate 64-bit limbs onto the local stack frame even with zero calls, `EmitC` emits the body as `static __attribute__((noinline)) ... l_fn___body(...)` and wraps `LEAN_EXPORT ... l_fn(...)` with a call to `l_fn___body(...)` followed immediately by `lean_scrub_stack(N)` (64-bit zero stores + inline-asm memory clobber over the just-popped stack frame below `%rsp`).

---

## 5. Implementation Footprint on `lean4-unique` (`uniqueness-v2`)

Because `uniqueness-v2` already solved side-table signature recording (`uniqueSigExt`), call-site diagnostic tracking (`uniqueCallSiteExt`), batch demand gating (`importedAskExt`), and `extractClosed` non-hoist sets, adding `@[secret]` touches a minimal, cleanly isolated set of files:

| Component | Files in `src/` | Role |
|---|---|---|
| Syntax & side-tables | `Lean/Elab/BuiltinNotation.lean`, `Lean/Compiler/LCNF/Secret/Contract.lean` | `@[secret]` attr, `@pub T` binder erasure into `secretSigExt`, `declassify% "reason" e`, `secretTypeExt` |
| `Init` primitives | `Init/Data/CT.lean`, `Init/Data/SecretBuffer.lean` | `CT.barrier64`/`mask64`/`select64`/`isZero64` (`rfl` in kernel) + fixed-capacity `SecretBuffer` |
| Mono taint checker | `Lean/Compiler/LCNF/Secret/Check.lean`, `Passes.lean`, `Simp/JpCases.lean`, `ExtractClosed.lean` | Fail-closed taint check after `saveMono`; block `JpCases` secret splits & constant hoisting of `@[secret]` types |
| Impure alloc-hoist & RC wipe | `Lean/Compiler/LCNF/ExpandResetReuse.lean`, `ExplicitRC.lean`, `DetectSimpleGround.lean` | `@*` fast-path elision, alloc-before-load on `@[secret]` scalar ctors, `dec`/`del` wipe lowering |
| C emission & runtime | `Lean/Compiler/LCNF/EmitC.lean`, `include/lean/lean.h`, `runtime/object.cpp` | `LEAN_SECRET_FN_ATTR`, `lean_memzero_explicit`, `lean_wipe_free_ctor`, `lean_scrub_stack`, `SecretBuffer` C shims |

### Verification & Regression Gates

1. **Byte-identical C gate on unannotated code:** Re-run `uniqueness-v2`'s 2,864-module standard-library C comparison and all 36 `tests/compile_bench` benchmarks — every module without `@[secret]` must emit byte-identical C.
2. **Negative & positive LCNF compile suite (`tests/elab/secret_check.lean`):** Verify compile-time rejection of `if m == 0` in `Fe.choose`, `a == b && ...` in `Fe.same`, `Nat` bignum ops, `div`/`mod`, secret array indexing, and `ByteArray` on `@[secret]`, and acceptance of `CT.select64`, `@pub` loop bounds, and `declassify%`.
3. **Binary-level `machine-checked` + `secrecy-audit` gate:** Lift the compiled `-O3` x86-64 ELF of `@[secret]` `SecpCt` with `decompile --to lprog` and verify **100% integer lift coverage (0 SSE aborts)**, **`isTimingClean = true`**, **`liveSecretSlotsAtCall = []`**, **`unwipedSecretSlotsAtRet = []`**, and retained `memzero_explicit` stores (`countZeroStores ≥ 4`).
4. **Hardware `dudect` gate (`tdx2`):** Confirm Welch $|t| < 4.5$ across exclusive (`m_rc = 1`) and shared (`m_rc = 2`) inputs on physical x86-64 silicon.

---

## 6. Stage-1 Compiler Implementation Results (`secret-v1` on `uniqueness-v2`)

Implemented on branch [`secret-v1`](https://github.com/posix4e/lean4/tree/secret-v1) (off `uniqueness-v2` at `13de0516`). The fork has no CI, and the build and byte-identity counts below are the author's measurements and were not re-run. The test suite was run locally: 5,138 of 5,140 tests pass (one stale expected output, one Lake cache test unexplained). `secret-v1` had five known defects until pull request [posix4e/lean4#2](https://github.com/posix4e/lean4/pull/2) was merged on 2026-12-11, which fixed all of them: the `@[secret]` checker did not compare a `@pub` result with the function body and did not check functions without `@[secret]` ([lean-unique#1](https://github.com/posix4e/lean-unique/issues/1)); the uniqueness check accepted a program that shares a `@*` value ([lean-unique#7](https://github.com/posix4e/lean-unique/issues/7)); a `@*` parameter named `result` was read as the function's result, so sharing the value passed to it was accepted ([lean-unique#7](https://github.com/posix4e/lean-unique/issues/7)); reading a field of a secret nested in another secret gave a double free ([lean-unique#9](https://github.com/posix4e/lean-unique/issues/9)); and an unused `SecretBuffer.wipe` was removed by the compiler and two `CT.barrier64` on one value were merged ([lean-unique#2](https://github.com/posix4e/lean-unique/issues/2)). After that pull request a projection out of a unique secret still emits a reference-count increment, the uniqueness check has no soundness proof, a false `claim%` is not caught, and the fork has no CI ([lean-unique#3](https://github.com/posix4e/lean-unique/issues/3)); four gaps remain in the `@[secret]` checker: results of `@[secret]` calls used outside `@[secret]` code, taint through callees the checker does not know, type-directed taint of fields, and closures.

- **Clean compiler bootstrap (`stage0` + `stage1`):** `8,655 / 8,655` build targets succeed with `0` errors and `0` warnings.
- **Byte-identical C on unannotated code:** `1,371 / 1,371` unannotated `Init`, `Std`, and `Lake` C module bodies match `stage0` (`0` diffs), and all six `uniqueness-v2` regression suites (`unique_check`, `unique_written`, `unique_boundaries`, `unique_example`, `unique_positions`, `unique_prims`) pass.
- **`@[secret]` positive & negative suites (`tests/elab/secret_check.lean`, `tests/compile/secret_zeroize.lean`):** verifies compile-time rejection of all 7 violation classes (variable-capacity `ByteArray`/`Array` on `@[secret]`, unannotated shared `Fe` without `@*`/`@&`, `@* Fe` duplication, secret `if`/`match` branches, secret `div`/`mod`/`Nat.add`, secret `Array`/`SecretBuffer` indexing, and calls to non-`@[secret]` functions) and both native `-O3` and `--run` interpreter execution of `Fe` + `SecretBuffer`.
- **Binary-level x86-64 `-O3` check (`clang -O3` with no CLI vector-disable flags, lifted by `machine-checked` and run through `secrecy-audit --depth 8`).** The `secrecy-audit` column is what that checker reports. The checker has no soundness theorem and is known to miss some patterns ([winnow-lean#159](https://github.com/winnowwallet/winnow-lean/issues/159)), so `CLEAN` there means "nothing flagged", not "proved constant-time". With the fail-closed checker of draft pull request [winnow-lean#170](https://github.com/winnowwallet/winnow-lean/pull/170) (not merged), on the no-vector build, it no longer reports all 27 clean: trusting unresolved calls, 16 clean, 8 leak reports and 3 unknown; not trusting them, 3 clean, 22 leak reports and 2 unknown; whether the 8 are real is not known (table in [winnow-lean#159](https://github.com/winnowwallet/winnow-lean/issues/159)). Wipes in the table are the cases tested, not a proof of wiping:

| Compiled Symbol (`stage1` C $\to$ Clang 23 `-O3` x86-64 ELF) | Bytes | Insns | SSE/XMM | `isShared` / `jcc` | `lock` | Wipe Stores (`movq $0`) | Zeroed GPRs | `secrecy-audit` reports | Stack Spills (`call` / `ret`) |
|---|---:|---:|---:|---:|---:|---:|---:|:---:|---|
| `l_feAddInPlace` (`@& Fe -> @* Fe -> @* Fe`) | `396` | `126` | **`0`** | **`0`** | **`0`** | `0` | `8` (`%rcx..%r11`) | **`CLEAN`** | **`0`** (`[]` / `[]`, down from `[-64,-56]`) |
| `l_feAddFresh` (`@& Fe -> @& Fe -> @* Fe`, alloc hoisted) | `427` | `134` | **`0`** | **`0`** | **`0`** | `0` | `8` (`%rcx..%r11`) | **`CLEAN`** | **`0`** (`[]` / `[]`) |
| `l_feChoose` (`UInt64 -> @& Fe -> @& Fe -> @* Fe`) | `158` | `51` | **`0`** | **`0`** | **`0`** | `0` | `9` (`%rcx..%r11`) | **`CLEAN`** | **`0`** (was SSE `abort` + `3` spills) |
| `l_feCtEq` (`@& Fe -> @& Fe -> Bool`, `declassify%`) | `66` | `19` | **`0`** | **`0`** | **`0`** | `0` | `4` (`%rax..%rdi`) | **`CLEAN`** | **`0`** (`[]` / `[]`) |
| `l_feConsumeWipe` (`@* Fe -> UInt64`, `lean_wipe_free_ctor`) | `65` | `15` | **`0`** | **`0`** | **`0`** | **`4`** (`0x8..0x20(%rdi)`) | `1` (`%rdi`) | **`CLEAN`** | **`0`** (`4 x 8B` zero stores survive `-O3` DSE) |
| `l_feMulScrub` (`@[secret scrub]` 1,054-insn mul + `lean_scrub_stack(256)`) | `26+3781` | `9+1054` | **`0`** | **`0`** | **`0`** | loop (`-264..-8`) | `1 + 8` | **`CLEAN`** | **`0`** (`[]` at call; scrub zeroes `-256..-64`) |
| `l_mkFe` (`4 x UInt64 -> @* Fe`) | `79` | `28` | **`0`** | **`0`** | **`0`** | `0` | `4` | **`CLEAN`** | **`0`** (`[]` / `[]`) |

### 6.1 Verbatim Examples (`stage1` Diagnostics & x86-64 `-O3` Assembly)

```lean
-- Accepted: lending (`@&`), in-place `@*` reuse, `declassify%`, and `rfl` theorems on plain kernel types
@[secret] def feSqr (a : @& Fe) : @* Fe := feMulLike a a
theorem feSqr_def (a : Fe) : feSqr a = feMulLike a a := rfl

-- Rejected at compile time: reference-counted sharing without `@*` or `@&`
@[secret] def badSharedParam (x : Fe) : UInt64 := x.a0
-- error: parameter `x` of `@[secret]` type `Fe` in `badSharedParam` must be marked `@*` (unique owner)
-- or `@&` (non-escaping borrow); shared reference-counted `@[secret]` values are forbidden

-- Rejected at compile time: variable-capacity reallocating container
@[secret] structure BadByteWrap where buf : ByteArray
-- error: cannot mark `BadByteWrap` as `@[secret]`: field of type `ByteArray` uses variable-capacity
-- container `ByteArray`, which may reallocate without zeroizing old memory; use fixed-capacity `SecretBuffer` instead
```

Verbatim x86-64 `-O3` output for `feConsumeWipe (x : @* Fe)` (`0` `is_exclusive` branch, `4 x 8B` zero stores retained across `mi_free`, `%rdi` cleared):

```asm
l_feConsumeWipe:
    pushq   %rbx
    leaq    8(%rdi), %rax
    movq    16(%rdi), %rbx
    movq    $0, 16(%rdi)
    addq    8(%rdi), %rbx
    movq    $0, 8(%rdi)
    addq    24(%rdi), %rbx
    movq    $0, 24(%rdi)
    addq    32(%rdi), %rbx
    movq    $0, 32(%rdi)
    #APP
    #NO_APP
    callq   mi_free@PLT
    movq    %rbx, %rax
    popq    %rbx
    xorl    %edi, %edi
    retq
```

---

## 7. Boundary With Post-Link Binary Tooling (`Lean -> C -> Asm -> Lean` in `LeanNative`)

The compiler (`@[secret]` on `@*`) and the `Lean -> C -> Asm -> Lean` binary lifter/measurement suite belong in **two separate tools connected by a lightweight symbol manifest**:

- **Inside `lean4` (`@[secret]` + `@*`):** enforces source-level contracts (`m_rc == 1` ownership + `@&` lending, `.mono` taint checking (incomplete on `secret-v1`, see section 6), `lean_wipe_free_ctor` on drop of a whole owned secret, elided `isShared`, hoisted `lean_alloc_ctor`, and `LEAN_SECRET_FN_ATTR`). Lean stops at `.c`.
- **Standalone binary measurement & audit tool in `LeanNative` / `silo-os` (alongside `verify-app`):** audits and measures the **actual linked Mach-O / ELF binary** produced by Xcode or `build-bare` — catching platform build-flag hazards (missing `-DNDEBUG`, Mach-O vs. ELF register allocation, ABI callee-saved spill differences, `-O3` DSE, `PSTATE.DIT` / `DOIT` initialization) without bundling gigabytes of ARM64/x86-64 ISA semantics into `lean4`. Planned: emitting a small `.secret.json` manifest (or `.note.lean.secret` section) from `EmitC` would let the external `LeanNative` tool auto-discover every `@[secret]` symbol and its parameter shapes in CI. No compiler emits either today.
