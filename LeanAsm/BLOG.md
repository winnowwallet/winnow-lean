# Closing the Compiler Gap: From Lean 4 Types to Checked x86-64 Nitro ELF Assembly

Draft — Alex Newman · December 2026

> **Code pointers:** The `zellic-x86` `AsmVerify/` prototype described in this post lives on branch [`asm-verify`](https://github.com/winnowwallet/winnow-lean/tree/asm-verify/AsmVerify).
> No CI builds `AsmVerify/`, and it is not in the tree of branch `asm-lift-secpct`, where this post lives ([winnow-lean#161](https://github.com/winnowwallet/winnow-lean/issues/161)).
> [`posix4e/lean-bincheck`](https://github.com/posix4e/lean-bincheck) is a separate, early, unproved linter over `objdump -d` text for x86-64 ELF and ARM64 Mach-O (the Mach-O side is untested in CI). It is not a lift into Lean and has no decoder, and it reports `CLEAN` on four functions that branch on a secret (lean-bincheck #1). Its two-tier gate, DOIT/DIT allowlist and three-oracle scheme are a design, partly implemented.

*Winnow verifies its `secp256k1` scalar and field arithmetic (`SecpCt`) inside Lean 4's kernel, while Silo (`silo-os`) compiles Lean-adjacent wallet logic for AWS Nitro Enclaves on x86-64. Proofs about the Lean source leave a second trust boundary unverified: Lean's C emitter (`compiler.reuse`, refcount branches, closed-term globals) and Clang/LLVM's x86-64 lowering (`--target=x86_64-unknown-none-elf`). In standalone Lake package `AsmVerify/` (on branch [`asm-verify`](https://github.com/winnowwallet/winnow-lean/tree/asm-verify/AsmVerify), not in this branch's tree), we check six cryptographic and secret-handling functions: phantom-indexed `CtWord (pol : OptPolicy)` barriers control Lean and LLVM, `.note.ct_policy` ELF notes carry those contracts into `ZellicX86`'s `#file_image sha256`-pinned binary loader, `lift-asm` lifts straight-line x86-64 back into Lean, and `AsmVerify.Gate` checks **594** theorems under strictly `[propext, Classical.choice, Quot.sound]` — leaving `Lean/` and `LeanApp/` untouched.*

Bitcoin signing hardware and programmatic wallets live or die below the high-level source language.

In Winnow (`Lean/SecpCt`), our pure-Lean `secp256k1` stack proves field addition modulo $P$, canonicalization, scalar multiplication, and BIP340/ECDSA signatures inside Lean 4 with zero `sorry` and zero trusted solver axioms (`scripts/check-proofs`). In Silo (`silo-os`), programmatic wallets act as signers inside AWS Nitro Enclaves on x86-64, where small secret-handling primitives (like constant-time bit selection `Mini.Secret.select` / `silo_secret_select`) run directly on raw enclave CPU cores.

Between a clean Lean proof and the machine bytes executing on a Nitro vCPU sits a wide, quiet gap:

1. **Lean's runtime emitter inserts secret-dependent branches by default.** Even when a pure function writes branchless bitwise code in `SecpCt.Fe.add`, Lean's LCNF reuse pass (`compiler.reuse`) checks object reference counts (`lean_is_exclusive`) to decide whether to mutate a buffer in place or allocate a fresh 40-byte heap object (`lean_alloc_small_object_core`). Compiling without `-DNDEBUG` adds even more branches (`no_ndebug_feAdd`: **557** x86-64 instructions, **42** `jcc` conditional jumps).
2. **Clang/LLVM turns branchless arithmetic into conditional jumps or conditional moves.** At `-O2` on `--target=x86_64-unknown-none-elf`, Clang lowers `SecpCt.Fe.same` (`a0 == b0 && ...`) into 3 short-circuit `jne` branches (`baseline_feSame`) and lowers `SecpCt.Fe.canon`'s bitwise `select` into 4 `cmovnsq` conditional moves (`baseline_feCanon`).

`AsmVerify/` approaches this from both ends at once, for six functions: constraining the compiler with type-directed optimization policies on the way down, and lifting the exact compiled x86-64 ELF machine code back into Lean to verify policy compliance, memory-access traces, and bit-exact functional equivalence on the way back up.

## Empirical checks first: `ctgrind` and `dudect.h`

Before building formal assembly proofs, we built two concrete C harnesses in `AsmVerify/bench/` against both Winnow's baseline `SecpCt` C output and our policy-controlled `AsmVerify.Controlled` C output plus `silo_secret_select`:

- **Dynamic taint checking (`AsmVerify/bench/ctgrind_bench.c`).** Uses Valgrind's `VALGRIND_MAKE_MEM_UNDEFINED` / `VALGRIND_MAKE_MEM_DEFINED` model (with no-op fallbacks on macOS hosts without `<valgrind/memcheck.h>`) to taint secret limbs and branch bits as uninitialized memory, linking `controlled_strip.o` and `silo_secret.o` freestanding against a 64 KB bump-allocated `lean_alloc_small_object_core` with `-Wl,-dead_strip` (zero dependency on `libleanshared`). Under `valgrind --track-origins=yes --error-exitcode=42`, any conditional jump or memory index derived from tainted input aborts immediately. On the host runner, `ctgrind_bench` executes end-to-end and outputs `ctgrind smoke ok: sel=1234605616436508552 eq=0 sum0=2`.
- **Black-box statistical timing (`AsmVerify/bench/dudect.h`, `AsmVerify/bench/dudect_bench.c`).** Runs `N=50000` batches of `64` calls (`DROP_FIRST=256`, reading `cntvct_el0` on ARM64 / `rdtsc` on x86-64) computing Welch's $|t|$ statistic against the standard `dudect` leak threshold $|t| < 4.5$:

| Function | Policy / Variant | Host `dudect` max $\|t\|$ | Verdict |
|---|---|---|---|
| `SecpCt.Fe.same` | Uncontrolled baseline (`jne` branches) | `26.02` | **LEAK DETECTED** |
| `controlled_feSame` | `.strictCT` (SSE2 `pxor`/`por`/`pshufd`) | `0.85` | **PASS** |
| `controlled_feCanon` | `.strictCT` (mask + `xor`/`and`/`xor`) | `0.64` | **PASS** |
| `controlled_feAdd` | `.strictCT` (adc4 + mask&c + canon) | `0.79` | **PASS** |
| `silo_secret_select` | `.strictCT` (`0 - (bit & 1)` + barrier) | `1.74` | **PASS** |

### Necessary, not sufficient: the Apple Silicon zero-vs-random surprise

While testing `dudect_bench` on Apple Silicon ARM64, we ran into an instructive reason why statistical timing tests cannot be the final word.

When class 0 in `dudect_bench` used an all-zero constant (`{0, 0, 0, 0} + {1, 0, 0, 0}`) against random 256-bit inputs in class 1, `controlled_feAdd` tripped `max |t| = 9.46–16.88` even though `objdump -d` confirmed the compiled ARM64 machine code contained zero conditional branches and zero `csel` instructions. Switching class 0 to standard fixed-random non-zero limbs vs random inputs dropped `controlled_feAdd` cleanly back to `max |t| = 0.88–1.01` (`0.79` in the latest `./scripts/check-asm-example` run), because the asymmetry came from zero-operand microarchitectural effects on the host CPU rather than control flow.

`dudect` catches gross compiler branches reliably (`26.02` on `SecpCt.Fe.same`), and `ctgrind` tracks taint across concrete executions, but neither gives a static, hardware-independent statement over all $2^{256}$ field elements. For that, we constrain the compiler from types down and check the x86-64 ELF object it emits.

## Type-directed optimization control

In `AsmVerify/AsmVerify/Policy.lean`, optimization policy becomes a phantom type index on every 64-bit word:

```lean
inductive OptPolicy where
  | strictCT       -- 0 jcc, 0 cmov, 0 div/idiv, 0 secret-indexed mem
  | strictCTCmov   -- 0 jcc, cmov allowed via rawCmov (requires Intel DOIT)
  | noOpt          -- __attribute__((optnone)): forbidden on secret values
  | unconstrained  -- normal -O2/-O3 on public values
```

A `CtWord (pol : OptPolicy)` wraps a `UInt64` that erases completely to `uint64_t` in generated C (`0` runtime wrapper overhead), with three deliberate rules enforced at Lean's typechecker, Lean's IR compiler, and Clang's backend:

1. **No boolean/comparison instances on `.strictCT*`.** `CtWord pol` provides no `BEq`, `DecidableEq`, `Bool`, `Nat`, `ToString`, or `Repr` instances for `.strictCT`. Writing short-circuit field comparison like `SecpCt.Fe.same` (`a0 == b0 && ...`) simply fails to typecheck unless you lower through bitwise `lxor`/`lor`/`nonzero`.
2. **Closing Lean compiler + Clang optimization leaks without `optnone`.**
   - Inside `AsmVerify/AsmVerify/ControlledSecp.lean`, `section StrictCT` enables `set_option compiler.reuse false` and `set_option compiler.extract_closed false` and marks heap field arguments borrowed (`@& SecpCt.Fe`). Without `compiler.reuse false` and `@&`, `lp_winnow_SecpCt_Fe_add` in `AsmVerify/.generated/baseline_field.s` emits `movl (%rsi), %ecx; cmpl $1, %ecx; je ...; jle ...; decl %ecx` — branching on the reference count of every secret field element even with `-DNDEBUG`.
   - Crucially, we **do not** use Clang `__attribute__((optnone))` / `-O0`. Compiling CT C code at `-O0` (`noOpt`) eliminates branch conversion only at the cost of spilling live secret words onto stack slots, creating cache-bank and store-to-load forwarding side channels and blocking clean SSE2 register allocation. Instead, `rawBarrier` uses a `@[never_extract, extern c inline]` empty `asm volatile("" : "+r"(_x))` register-pinned barrier. In Lean's kernel, `rawBarrier x = x` holds definitionally (`rfl`); to LLVM, it pinches optimization passes like InstCombine/`cmov` formation right across mask boundaries (`mask`, `selectMask`, `selectBit`) while keeping full `-O2` register allocation and vectorization enabled.
   - Where `cmov` is explicitly desired under Intel Data Operand Independent Timing (DOIT) mode, `.strictCTCmov` lowers `selectBit` through `rawCmov` (whereas `.strictCT` forces XOR/AND masking, complementing flags like `-mllvm -x86-cmov-converter=false` when global `cmov` conversion would otherwise re-introduce branches).
3. **Policy metadata travels inside the ELF binary (`.note.ct_policy`).** `AsmVerify/AsmVerify/EmitPolicy.lean` generates `AsmVerify/.generated/opt_policy_attrs.h`, injecting non-alloc ELF notes (`cSymbol|policy|leanSpec|rules`) via `__asm__(".pushsection .note.ct_policy, ...")`. Our extractor `AsmVerify/tools/elf2lean.py` parses those notes straight out of compiled `.o` files so `AsmVerify.SecurityGate` enforces each symbol's declared policy automatically:

```text
  controlled_carryOf -> .strictCT (spec=SecpCt.carryOf, alloc=false)
  controlled_select  -> .strictCT (spec=SecpCt.select, alloc=false)
  ..._controlled__feSame  -> .strictCT (spec=SecpCt.Fe.same, alloc=false)
  controlled_feCanon -> .strictCT (spec=SecpCt.Fe.canon, alloc=true)
  ..._controlled__feAdd   -> .strictCT (spec=SecpCt.Fe.add, alloc=true)
  silo_secret_select -> .strictCT (spec=Mini.Secret.select, alloc=false)
```

## Survey: assembly-to-Lean verification in 2026

When we started looking at pulling compiled assembly back into Lean 4 in a security-centric way, five points in the 2026 landscape stood out:

1. **Zellic `zellic-x86` (used in `AsmVerify`).** A pure-Lean 4 x86-64 decoder, semantic model, and cryptographic binary loader (`ZellicX86.Load.FileImage`), pinning compiled ELF bytes with `#file_image "..." sha256 "..."` inside Lean's environment so decoded bytes and proofs are inseparable from the exact artifact hash.
2. **AWS LNSym.** Models ARMv8 instruction semantics directly in Lean 4 for AWS cryptographic verification, validating instruction decoders and semantics natively in Lean's kernel rather than an unverified external SMT backend.
3. **Sail-to-Lean.** Auto-generates Lean 4 ISA models from Sail architecture specs (such as RISC-V / CHERI / ARM), giving specification-faithful ISA transitions as Lean terms.
4. **`lean-mlir` / SSA IR approaches.** Verify middle-end LLVM/MLIR rewrites directly in Lean via `bv_decide`/SMT, proving optimizer passes sound upstream — complementary to checking post-codegen machine ELF bytes.
5. **Verified-compiler & crypto-DSL stacks (Fiat-Crypto, Jasmin, Bedrock2/CompCert).** Avoid Clang completely via verified extraction or constant-time DSLs (`jasminc` / `fiat-crypto`). Those remain the gold standard for standalone primitives, whereas `AsmVerify` specifically addresses the Lean 4 → C → LLVM toolchain already shipping Winnow and Silo without rewriting the whole application in a second DSL.

## Lifting and verifying the Nitro x86-64 ELF in Lean 4

Every verification run in `scripts/check-asm-example` compiles all five Nitro ELF `.o` objects using Lean 4.35.0's bundled LLVM 23.1.0 `clang` (`--target=x86_64-unknown-none-elf -O2 -ffunction-sections -fdata-sections`):

| Artifact | SHA-256 (pinned via `#file_image`) | Role |
|---|---|---|
| `controlled.o` | `257835ef93eda33e757bf1a246be9f60ec6c4dd6fcea4065dbca2d2782516865` | Controlled `SecpCt` primitives (`-DNDEBUG`) |
| `silo_secret.o` | `3323fe64e6e8e86e99b84db09821880045bfd422bfc43614729aab537ad42aea` | Silo selector `silo_secret_select` (`-DNDEBUG`) |
| `baseline_word.o` | `67d4e4a0bd14b9993084eda9d971f2bb49e15986133065179c98f5543fdaafce` | Uncontrolled `SecpCt/Word.c` (`-DNDEBUG`) |
| `baseline_field.o` | `dc75e688b399886b4f3760c9bd82fa70d2cc03216d71bbe9a34e45e3c7d67537` | Uncontrolled `SecpCt/Field.c` (`-DNDEBUG`) |
| `controlled_no_ndebug.o` | `3aeed044ac3ece9f7bc32bcc05e50bf57faf2f6bc059ef7aab972517e4b06460` | `ControlledSecp.c` built *without* `-DNDEBUG` |

Our negative pinning test (`scripts/check-asm-example` step `[8/8]`) copies `controlled.o` to `/tmp`, flips a single bit (`b[128] ^= 0x01`), and runs `lake env lean` against `#file_image ... sha256 "257835ef..."` — confirming the kernel rejects the mutated ELF with a non-zero exit code.

### What Clang actually emits — and what `lift-asm` lifts back

Comparing the uncontrolled baseline against the `.strictCT` ELF shows both why `SecurityGate` rejects the baseline and what LLVM actually optimizes under barriers:

Uncontrolled `SecpCt.Fe.same` (`AsmVerify/.generated/baseline_field.s`) short-circuits with 3 conditional jumps (`jne`):

```asm
lp_winnow_SecpCt_Fe_same:
    pushq %rbp
    movq  %rsp, %rbp
    movq  8(%rdi), %rax
    cmpq  8(%rsi), %rax
    jne   .LBB33_5          # leaks which limb differed first
    movq  16(%rdi), %rcx
    xorl  %eax, %eax
    cmpq  16(%rsi), %rcx
    jne   .LBB33_4
    ...
```

Policy-controlled `controlled_feSame` (`AsmVerify/.generated/controlled.s`) vectorizes cleanly into straight-line SSE2 with zero branches — `CtWord.barrier` kept LLVM from branching while leaving vectorization intact:

```asm
lp_winnow_x2dasm_x2dverify_AsmVerify_Controlled_controlled__feSame:
    pushq   %rbp
    movq    %rsp, %rbp
    movdqu  8(%rdi), %xmm0
    movdqu  24(%rdi), %xmm1
    movdqu  8(%rsi), %xmm2
    pxor    %xmm0, %xmm2
    movdqu  24(%rsi), %xmm0
    pxor    %xmm1, %xmm0
    por     %xmm2, %xmm0
    pshufd  $238, %xmm0, %xmm1
    por     %xmm0, %xmm1
    movq    %xmm1, %rcx
    xorl    %eax, %eax
    testq   %rcx, %rcx
    setne   %al
    xorq    $1, %rax
    popq    %rbp
    retq
```

And `lift-asm` (`AsmVerify/AsmVerify/Lift/X86Lift.lean`) symbolically lifts those decoded x86-64 bytes straight back into Lean expressions:

```lean
def lifted_silo_secret_select (rdi rsi rdx rcx : BitVec 64) (mem : BitVec 64 → BitVec 8) : BitVec 64 :=
  (((rsi ^^^ rdx) &&& (0 - ((BitVec.setWidth 32 rdi) &&& (1#32)))) ^^^ rdx)

def lifted_controlled_carryOf (rdi rsi rdx rcx : BitVec 64) (mem : BitVec 64 → BitVec 8) : BitVec 64 :=
  (((rsi &&& rdi) ||| ((~~~rdx) &&& (rsi ||| rdi))) >>> 63)

def lifted_controlled_select (rdi rsi rdx rcx : BitVec 64) (mem : BitVec 64 → BitVec 8) : BitVec 64 :=
  (((rsi ^^^ rdx) &&& rdi) ^^^ rdx)

def lifted_controlled_feSame (rdi rsi rdx rcx : BitVec 64) (mem : BitVec 64 → BitVec 8) : BitVec 64 :=
  ((if (BitVec.setWidth 64 ((pshufd ((load128 ((rsi + (24#64))) ^^^ load128 ((rdi + (24#64)))) |||
    (load128 ((rsi + (8#64))) ^^^ load128 ((rdi + (8#64))))) 238) |||
    ((load128 ((rsi + (24#64))) ^^^ load128 ((rdi + (24#64)))) |||
    (load128 ((rsi + (8#64))) ^^^ load128 ((rdi + (8#64))))))) != 0 then 1 else 0) ^^^ (1#64))
```

In `controlled_feAdd`, LLVM also revealed an algebraic optimization we had to match formally in Lean: when computing the carry of adding $s_0$ with $(m \land \mathrm{Fe.c})$ where $\mathrm{Fe.c} = \text{0x1000003d1}$, LLVM noticed bit 63 of $(m \land \mathrm{Fe.c})$ is always `0` and collapsed `carryOf` into `(((~~~((m &&& Fe.c) + s0)) &&& s0) >>> 63)`. Rather than fighting LLVM over a valid constant-time simplification, `bv64_carryOf_const_and` in `Equivalence.lean` proves that identity in the kernel.

### SecurityGate results across all 11 checked configurations

Running `./.lake/build/bin/lift-asm` (and checked in Lean by `decide +kernel` in `AsmVerify/AsmVerify/SecurityGate.lean`) produces:

| Symbol & Policy | Insns | `jcc` | `cmov` | `div` | `idxMem` | Single-block `ret` | Gate |
|---|---|---|---|---|---|---|---|
| `silo_secret_select (.strictCT)` | 10 | 0 | 0 | 0 | 0 | `true` | **PASS** |
| `controlled_carryOf (.strictCT)` | 11 | 0 | 0 | 0 | 0 | `true` | **PASS** |
| `controlled_select (.strictCT)` | 8 | 0 | 0 | 0 | 0 | `true` | **PASS** |
| `controlled_feSame (.strictCT)` | 18 | 0 | 0 | 0 | 0 | `true` | **PASS** |
| `controlled_feCanon (.strictCT)` | 57 | 0 | 0 | 0 | 0 | `true` | **PASS** |
| `controlled_feAdd (.strictCT)` | 121 | 0 | 0 | 0 | 0 | `true` | **PASS** |
| `baseline_feSame (.strictCT)` | 20 | **3** | 0 | 0 | 0 | `true` | **FAIL** |
| `baseline_feCanon (.strictCT)` | 45 | 0 | **4** | 0 | 0 | `true` | **FAIL** |
| `baseline_feCanon (.strictCTCmov)` | 45 | 0 | 4 | 0 | 0 | `true` | **PASS** |
| `baseline_feAdd (.strictCT)` | 131 | **3** | **4** | 0 | 0 | `false` | **FAIL** |
| `no_ndebug_feAdd (.strictCT)` | 557 | **42** | 0 | 0 | 0 | `false` | **FAIL** |

Notice the policy trade-off on `baseline_feCanon`: the exact same binary fails `.strictCT` (4 `cmovnsq` instructions) and passes `.strictCTCmov` (Intel DOIT), whereas `baseline_feSame`, `baseline_feAdd`, and `no_ndebug_feAdd` fail both.

### Kernel-checked equivalence theorems (`[propext, Classical.choice, Quot.sound]`)

In `AsmVerify/AsmVerify/Proofs/DecodedCerts.lean` and `AsmVerify/AsmVerify/Proofs/Equivalence.lean`, we close the loop in Lean 4's kernel — with **zero `sorry`**, **zero `bv_decide`**, and **zero `native_decide`**:

1. **`*_in_blob` (6 theorems, `SecurityGate.lean`):** every verified function's byte slice sits literally inside its `#file_image sha256`-pinned Nitro ELF `.o`.
2. **`*_decoded` (6 theorems, `DecodedCerts.lean`):** `ZellicX86.Decode.decode` decodes each byte slice sequentially into the exact `Inst` sequence.
3. **`siloSecretSelect_equiv`, `controlledCarryOf_equiv`, `controlledSelect_equiv`, `controlledFeSame_equiv`, `controlledFeCanon_equiv`, `controlledFeAdd_equiv`:** executing the decoded x86-64 instructions under `execStraight` terminates cleanly (`sf.halted = true`), computes the exact `Mini.Secret.select` / `SecpCt` result in register/heap memory, and produces a **secret-independent address `trace`** (only stack slots `rsp - 8..40`, fixed limb offsets `+8..+32`, and allocator pointer `allocPtr`).
4. **`controlledFeCanon_mod_P` and `controlledFeAdd_mod_P`:** transitively compose assembly execution with `SecpCt.canon_spec`, `SecpCt.add_spec`, and `SecpCt.add_lt`, proving the decoded x86-64 Nitro ELF computes $(a + b) \bmod P$ canonically for all $a, b < P$.

`AsmVerify/AsmVerify/Gate.lean` audits every theorem with `#assert_axioms` and `#assert_all_axioms AsmVerify`, finishing with:

```text
all theorems OK: 594 checked under AsmVerify
```

And across the main repository, `./scripts/check-proofs` (`175 runtime/spec modules theorem-free, 26 proof modules axiom-clean, 24 modules bounds-clean`) and `./scripts/check-core` (`WinnowCore is 49 modules, 7352 non-blank lines, all on the list`) both pass unchanged.

## Limitations and what sits inside the TCB

Being explicit about the trust boundary keeps this useful instead of misleading:

1. **Decoder faithfulness and Intel SDM semantics.** `Equivalence.lean` relies on `ZellicX86.Decode` decoding instruction bytes faithfully and `X86Lift.execStraightInst` accurately capturing System V AMD64 semantics for the straight-line x86-64 subset used here.
2. **Microarchitectural assumptions.** Proving zero `jcc`, zero `cmov`, zero `div`, and a fixed memory address `trace` establishes architectural constant-timeness (program-counter and operand-address independence). It does **not** prove silicon-level microarchitectural properties (e.g., speculative-execution side channels, Intel DOIT enforcement across hyperthreads, or zero-operand multiplier timing — as the ARM64 zero-vs-random test illustrated).
3. **Runtime allocator abstraction.** In `feCanon` and `feAdd`, `execStraightInst` models `call lean_alloc_small_object_core` (when `%edi = 40`) as returning a deterministic fresh pointer `allocPtr` and incrementing `allocCount`. Lean's C allocator internals (`small_allocator` bucket locking / page faults) sit inside the trusted runtime boundary.
4. **Scope is a vertical slice.** `AsmVerify` verifies 6 functions end-to-end (`silo_secret_select`, `carryOf`, `select`, `feSame`, `feCanon`, `feAdd`), not full 4x64→256x256 Montgomery/Solinas `Fe.mul`, `Fe.inv`, scalar multiplication, or BIP340/ECDSA signing yet.

## Roadmap toward a full research paper

This vertical slice shows the approach on six functions: type-level optimization policies (`CtWord (pol : OptPolicy)`) + policy-carrying `.note.ct_policy` ELF notes + `#file_image sha256`-pinned symbolic lifting check the output of the Lean 4 → C → LLVM → x86-64 toolchain without trusting the compiler or an SMT solver (the decoder and the instruction semantics are trusted, as above). Four concrete steps bridge from here to a publishable systems/verification paper:

1. **Compositional scaling to `Fe.mul`, `Fe.sqr`, `Fe.inv`, and `SecpCt.Point.mul`.** Our 8–11-instruction `foldlM` chunking pattern in `Equivalence.lean` already compiles `121` instructions (`controlledFeAdd`) in seconds; automating chunk generation + intermediate register-state framing in a Lean tactic will handle unrolled 500–2,000-instruction field multipliers without manual boilerplate.
2. **Formalizing `.strictCTCmov` under an explicit DOIT contract.** Parameterizing the straight-line semantics by a hardware capability flag (`HardwareProfile.intelDOIT`) so enclave attestation (Nitro/TDX CPUID checks) links directly to which `OptPolicy` variants are admissible.
3. **Integrating Valgrind `ctgrind` on Linux x86-64 CI alongside static ELF gates.** Running `ctgrind_bench` under native Linux Valgrind in CI pairs dynamic whole-program taint checks (covering runtime glue) with kernel-checked static equivalence (covering the hot cryptographic paths).
4. **Upstream Nitro enclave artifact (`silo-os`).** Extracting the full Enclave signing entrypoint ELF so the `.note.ct_policy` gate audits every cryptographic symbol inside the shipped Nitro Enclave image (`EIF`).

On branch `asm-verify`, the steps are run from the repository root with `./scripts/check-asm-example`, `./scripts/check-proofs`, and `./scripts/check-core`. No CI runs `check-asm-example`.

## Update (December 2026): Full Enclave Image Lifting, Iterative Round-Trip Dynamics, Emerald Rapids `dudect`, and `@[secret]`

On branch `asm-lift-secpct` (`LeanAsm/PAPER.md` and `LeanAsm/SECRET_RFC.md`), we extended this vertical slice across the shipped `SecpCt` library and Silo's CI-attested x86-64 Nitro Enclave image (`silo-signer.bzImage`, SHA-256 `9f5b2c23382b54065eafef2177b7a988b8e79185b226314cb9cafb965a26fc0a`):

1. **Whole-enclave x86-64 lifting (`98.6%` attested / `100.0%` integer-only) & `secrecy-audit`:** Adding `0xF0` `lock`-prefix decoding to `machine-checked` cut whole-image decode aborts across 6,873 enclave functions from **9,735 to 337** (this reproduces, commands in [winnow-lean#168](https://github.com/winnowwallet/winnow-lean/issues/168); the census files are not in the repository, and the patch has no tests), lifting **93/99 `SecpCt` functions whole (98.6% bytes)** on the attested image (leaving only 6 SSE-vectorized functions) and **99/99 (100.0%, 0 unread bytes of 57,467)** with vectorization disabled. Our computable `Lprog` abstract interpreter (`SiloAsm.Secrecy`; **10 kernel theorems** record its verdicts on four lifted functions) reports **27/27** `[ct]` functions clean of secret branches/addresses on the build with vectorization disabled, which is not the attested code (on the attested image: 15 clean and 12 incomplete, where the lift stops at SSE instructions), flags **3/3** `[control]` functions, and reports **2–32 words** of System V x86-64 stack-spill residue across late `lean_alloc_ctor` calls ([winnow-lean#157](https://github.com/winnowwallet/winnow-lean/issues/157)). The checker is unproved and known to miss some patterns ([winnow-lean#159](https://github.com/winnowwallet/winnow-lean/issues/159)). With the fail-closed checker of draft pull request [winnow-lean#170](https://github.com/winnowwallet/winnow-lean/pull/170) (not merged), on the no-vector build, it no longer reports all 27 clean: trusting unresolved calls, 16 clean, 8 leak reports and 3 unknown; not trusting them, 3 clean, 22 leak reports and 2 unknown; whether the 8 are real is not known (table in [winnow-lean#159](https://github.com/winnowwallet/winnow-lean/issues/159)).
2. **Multi-pass `Lean <-> C <-> x86-64` round-trip regimes & a Pass-1 `Fe.mul` proof:** Iterating `Lean -> C -> Lean` (4 passes, **20 theorems**) and `Lean -> C -> x86-64 ELF -> Lprog -> Lean` (80 binaries, **55 theorems** about Lean reconstructed from the lifted code by a Python script, [winnow-lean#163](https://github.com/winnowwallet/winnow-lean/issues/163); one of them is for 1,027-instruction `-O3` 256-bit `Fe.mul`, Pass 1 only, proved through 16 step lemmas and one reduction lemma, [winnow-lean#164](https://github.com/winnowwallet/winnow-lean/issues/164)) showed five dynamical regimes — notably showing that lifting `cmov` to `if-then-else` (`ite-u64`) narrows mask validity from $\forall m : \text{UInt64}$ to $\{0, 2^{64}-1\}$ and induces LCNF join-point branches that defeat LLVM `-O3` if-conversion.
3. **28-suite Intel Xeon Emerald Rapids (`tdx2`) timing measurements (raw data not yet in the repository, [winnow-lean#165](https://github.com/winnowwallet/winnow-lean/issues/165)):** Across `20,800,000 / 20,800,000` bit-exact hardware evaluations (`m_rc = 1` and `m_rc = 2`), all **132/132** `CLEAN` configurations passed `dudect` ($\max |t| \le 2.79 < 4.5$), all **36/36** `ite-u64` configurations leaked ($|t| = 21.47\text{--}477.99$), and integer-only field codegen incurred **0.0 TSC-tick** overhead on `Fe.add`, `Fe.sub`, and `Fe.mul`.
4. **`@[secret]` layered on `@*` uniqueness (`secret-v1` compiler branch) & standalone `LeanNative` binary audit tooling:**
   Rather than supporting reference-counted (`m_rc > 1`) secret heap objects — where a second reference silently defers `lean_dec_ref` zeroization and `!lean_is_exclusive(b)` cold paths spill secret limbs across `lean_alloc_ctor` — we implemented `@[secret]` in the `stage1` Lean 4 compiler (the author's measurement, not re-run: `8,655/8,655` targets built, `1,371/1,371` unannotated stdlib C modules byte-identical to `stage0`; the fork has no CI) as a **one-way layer requiring `@*` unique ownership (`m_rc == 1`) + `@&` non-escaping borrows**:

```lean
@[secret] structure Fe where a0 : UInt64  a1 : UInt64  a2 : UInt64  a3 : UInt64

@[secret] def feAddInPlace (a : @& Fe) (b : @* Fe) : @* Fe := ...  -- 0 jcc, 0 calls, 0 spills
@[secret] def feMul (a b : @& Fe) : @* Fe := ...                   -- alloc hoisted before limb loads
@[secret] def feSqr (a : @& Fe) : @* Fe := feMul a a               -- lends `a` twice: 0 inc, 0 dec

@[secret] def badShared (x : Fe) : UInt64 := x.a0
-- error: parameter `x` of `@[secret]` type `Fe` in `badShared` must be marked `@*` (unique owner)
-- or `@&` (non-escaping borrow); shared reference-counted `@[secret]` values are forbidden
```

   The uniqueness checker rejects sharing a secret; in the cases tested, drops of a whole owned `@* Fe` emit `lean_wipe_free_ctor` (`4 x movq $0` + memory barrier defeating `-O3` DSE, `0` refcount checks, `0` `lock` instructions); `secret-v1` had five known defects until pull request [posix4e/lean4#2](https://github.com/posix4e/lean4/pull/2) was merged on 2026-12-11, which fixed all of them: the `@[secret]` checker did not compare a `@pub` result with the function body and did not check functions without `@[secret]` ([lean-unique#1](https://github.com/posix4e/lean-unique/issues/1)); the uniqueness check accepted a program that shares a `@*` value ([lean-unique#7](https://github.com/posix4e/lean-unique/issues/7)); a `@*` parameter named `result` was read as the function's result, so sharing the value passed to it was accepted ([lean-unique#7](https://github.com/posix4e/lean-unique/issues/7)); reading a field of a secret nested in another secret gave a double free ([lean-unique#9](https://github.com/posix4e/lean-unique/issues/9)); and an unused `SecretBuffer.wipe` was removed by the compiler and two `CT.barrier64` on one value were merged ([lean-unique#2](https://github.com/posix4e/lean-unique/issues/2)). In-place `reset`/`reuse` elides `isShared`, and `LEAN_SECRET_FN_ATTR` applies per-function `no-sse,no-mmx` / `+nofp+nosimd` and `zero_call_used_regs("used")`. Because `lean4` stops at `.c`, while downstream Xcode (`LeanNative`) and `build-bare` (`silo-os`) flags determine the final shipped machine code (`-DNDEBUG`, Mach-O vs. ELF register allocation, ABI spill frames), `@[secret]` + `@*` lives inside the compiler, and `Lean -> C -> Asm -> Lean` is planned as a standalone post-link measurement tool alongside `LeanNative`'s `verify-app` pipeline.
