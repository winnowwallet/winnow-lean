# Iterative Source–Binary Round-Trip Dynamics, Binary-Level Secrecy Checking, and Compiler Hardening for Verified Lean 4 Cryptography

## Abstract

Cryptographic implementations proved functionally correct in interactive theorem provers remain vulnerable to side-channel and memory-lifecycle hazards introduced below the source language by reference-counting lowering, intermediate-representation join points, register allocation, and C/LLVM optimizations. We investigate this compilation gap on `SecpCt`, a pure Lean 4 constant-time `secp256k1` library deployed in an iOS wallet (ARM64) and an attested AWS Nitro Enclave co-signer (`Silo`, x86-64).

First, we extend the `machine-checked` x86-64 binary lifter with `lock`-prefix (`0xF0`) atomic read-modify-write decoding, reducing whole-enclave decode aborts across 6,873 functions from **9,735 to 337** (these counts reproduce, commands in [winnow-lean#168](https://github.com/winnowwallet/winnow-lean/issues/168)) and raising `SecpCt` full-function lift coverage from **58/99 (87.1% bytes) to 93/99 (98.6% bytes)** on the CI-attested enclave image (and **99/99, 100.0% of 57,467 bytes** with vectorization disabled). On the lifted `Lprog` intermediate form, we build a computable abstract-interpretation secrecy and stack-residue checker (`SiloAsm.Secrecy`, `secrecy-audit`) with **10 kernel-checked theorems** that record its verdicts on four lifted functions. On the no-vector build, which is not the attested code, the checker reports all **27/27** constant-time field, scalar, and point entrypoints clean of secret-dependent branches and memory addresses (on the attested image it reports 15 clean and 12 incomplete), and reports **2 to 32 words** of unwiped x86-64 stack-spill residue across reference-counted allocation paths. The checker has no soundness theorem and is known to miss some patterns ([winnow-lean#159](https://github.com/winnowwallet/winnow-lean/issues/159)).

Second, inspired by iterative back-translation ("Google Translate" round-tripping), we feed `SecpCt` primitives repeatedly through `Lean -> C -> Lean` (4 passes) and `Lean -> C -> x86-64 ELF -> Lprog -> Lean` (80 compiled binary configurations across 3 reconstruction strategies and `-O3`/`-O2`/`-O0`). Rather than uniform convergence or random drift, multi-pass compilation partitions cleanly into **five dynamical regimes**: (1) branchless fixed points (`cmov` eliminated in favor of algebraic masking), (2) period-2 register-allocation limit cycles, (3) **compiler-induced secret-branching fixed points** where lifting `cmov` to structured `if-then-else` narrows semantic mask domains and causes LCNF join-point lowering to defeat LLVM `-O3` if-conversion, (4) linear `-O0` stack-spill drift (`+70` instructions/pass), and (5) $2^k$ branch explosion (`jcc: 3 -> 7 -> 15 -> 31`) and `1,152x` `Nat` bignum collapse. The Lean files hold **20 Stage-1** theorems (5 of them `rfl` fixed-point statements) and **55 Stage-2** theorems (`0` `sorry`); the Stage-2 theorems are about Lean text that a Python script reconstructs from the lifted code, not about the kernel-checked lift itself. For 1,027-instruction `-O3` 256-bit field multiplication there is one Stage-2 theorem (`feMulMaskO3P1_eq`, Pass 1), proved through 16 step lemmas and one reduction lemma.

Third, we measure all 28 compiled binary suites on physical Intel Xeon Gold 6526Y (Emerald Rapids) silicon; the raw data is not yet in the repository (`20,800,000 / 20,800,000` bit-exact outputs across exclusive `m_rc = 1` and shared `m_rc = 2` paths; `132 / 132` `dudect` passes with $\max |t| \le 2.79 < 4.5$; `36 / 36` hardware-confirmed leaks at $|t| = 21.47\text{--}477.99$ on `ite-u64`). Finally, drawing on a full architectural review of Bitcoin Core's `libsecp256k1` and Lean 4's `@* T` uniqueness checker (`uniqueness-v2`), we lift a `-O3` x86-64 hardened prototype into Lean (`SiloAsm.HardenedProofs`: the checker reports zero timing leaks and zero stack spills, the zeroing stores are counted in the lifted code, and two functions are proved equal to their source) and specify an orthogonal `@[secret]` compiler extension ([`SECRET_RFC.md`](./SECRET_RFC.md)) for upstream integration.

---

## 1. Introduction

Interactive theorem provers such as Lean 4 make it practical to write pure, executable cryptographic libraries and prove their algebraic specifications inside a small kernel. In `Winnow`, the `SecpCt` `secp256k1` module defines 256-bit field arithmetic ($\mathbb{F}_p$, $p = 2^{256} - 2^{32} - 977$), scalar arithmetic ($\mathbb{Z}_n$), Jacobian group operations, and BIP340 Schnorr / RFC 6979 ECDSA signing in pure Lean 4, backed by **605 source theorems** checked under Lean's standard axioms (`[propext, Classical.choice, Quot.sound]`).

Yet a theorem about pure Lean expressions says nothing directly about the machine instructions executed by a CPU. Between a Lean 4 definition and silicon sit two aggressive optimizing compilers and a reference-counted runtime:

1. **Lean 4's LCNF compiler (`ToLCNF -> Mono -> Impure -> EmitC`):** lowers functional code through join-point discovery (`findJoinPoints`), case splitting (`Simp/JpCases`), destructive reset/reuse insertion (`ResetReuse`, `ExpandResetReuse`), borrow inference (`InferBorrow`), and explicit reference counting (`ExplicitRC`). Even branchless bitwise arithmetic over a 4-limb `Fe` structure acquires reference-count exclusivity checks (`!lean_is_exclusive(b)`), conditional heap allocation calls (`lean_alloc_ctor`), and atomic decrements (`lock subl` / `lock decl`).
2. **Clang/LLVM (`-O2` / `-O3`):** lowers emitted C to AArch64 or System V x86-64 machine code, applying instruction combining, `cmov`/`csel` conversion, SLP/SSE auto-vectorization, dead-store elimination (DSE), and Chaitin–Briggs / greedy register allocation across function calls.

### Contributions

1. **Production Binary Lifting & Enclave Reproducibility (Section 2):** We audit both the iOS ARM64 build and the CI-attested x86-64 AWS Nitro Enclave image (`silo-signer.bzImage`), diagnosing an missing-`-DNDEBUG` 2x code bloat on iOS and a build-home-path measurement hazard (`CI_HOME`) in enclave attestation. By adding `0xF0` `lock`-prefix decoding to `machine-checked`, we lift **98.6%** of attested `SecpCt` bytes and **100.0%** of integer-only `SecpCt` bytes.
2. **Binary Secrecy & Stack-Residue Checker (Section 3):** We implement a computable two-point taint and stack-slot abstract interpreter over lifted x86-64 `Lprog` (`SiloAsm.Secrecy`) with 10 theorems recording its verdicts on four lifted functions (`SiloAsm.SecrecyProofs`; none is a soundness theorem). The checker reports no secret-dependent branch or address in any of the 27 `[ct]` `SecpCt` functions of the no-vector build (not the attested code; on the attested image, 15 clean and 12 incomplete) and reports x86-64 stack-spill residue (`2..32` secret 64-bit words).
3. **Multi-Pass Round-Trip Dynamics & Modular Equivalence Proofs (Section 4):** By iterating `Lean -> C -> Lean` and `Lean -> C -> x86-64 ELF -> Lprog -> Lean` over multiple passes, we classify five dynamical regimes of decompilation-recompilation feedback, state `20` Stage-1 and `55` Stage-2 theorems about the reconstructed Lean (Section 4 says what each count contains), and prove one of them, for 1,027-instruction `-O3` 256-bit schoolbook multiplication at Pass 1, through 16 step lemmas and one reduction lemma.
4. **Emerald Rapids Silicon Timing Suite (Section 5):** Across 28 hardware binaries (`20.8M` differential checks + `dudect` Welch *t*-tests on pinned Intel Xeon Gold 6526Y silicon), the measurements agree with every `CLEAN` and `LEAK` report of the checker (raw data not yet in the repository), and we resolve a $2^{-224}$ canonicalization sampling trap, and measure `0.0` TSC-tick overhead for integer-only field arithmetic.
5. **`libsecp256k1` Comparison, Hardening Prototype, and `@[secret]` Compiler RFC (Sections 6–7):** Comparing `SecpCt` against Bitcoin Core's `libsecp256k1` across 10 defense mechanisms, we lift a barrier-protected x86-64 prototype on which the checker reports zero spills and whose zeroing stores survive `-O3` (`SiloAsm.HardenedProofs`) and design an orthogonal `@[secret]` compiler pass family layered cleanly beside `uniqueness-v2` (`@* T`).

---

## 2. Auditing Shipped Binaries: Mobile ARM64 and Attested x86-64 Enclaves

### 2.1 Mobile ARM64 (`code-verification`) and the `-DNDEBUG` Outlining Gap

Using the ARMv9.4-A lifter from `google-deepmind/code-verification`, we first audited `SecpCt` as compiled by Xcode 27.2 (Apple Clang 21.0.0) versus Lake's test build:

| Build Configuration (`SecpCt`, ARM64 `-O3`) | Instructions | Conditional Branches | Assertion Call Sites | Lift Coverage |
|---|---:|---:|---:|---:|
| Shipped iOS app config (missing `-DNDEBUG`) | 32,210 | 4,134 | 706 | 593 / 678 fragments |
| Release test config (`-DNDEBUG`) | 16,697 | 1,795 | 0 | 218 / 220 fns (**97.8%** insns) |

Without `-DNDEBUG`, every `lean_ctor_get_uint64` macro expands runtime tag assertions, more than doubling instruction count and triggering Apple Clang's machine outliner (`24` outlined fragments in `Fe.add` alone). Under `-DNDEBUG`, `Fe.add` drops from 278 instructions (53 branches) to 84 instructions (4 reference-count branches and a 57-instruction straight-line arithmetic block), proved bit-exact against `SecpCt.Fe.add` and `SecpCt.Fe.sub` in [`WinnowAsm/FieldMatch.lean`](./WinnowAsm/FieldMatch.lean). Two additional platform findings emerged: (1) Apple Clang allocates registers differently between Mach-O and Linux ELF targets (`2 / 117` identical functions in `SecpCt.Field`), and (2) neither runtime sets ARM's Data Independent Timing (`DIT`) PSTATE bit.

### 2.2 Reproducing the Attested AWS Nitro Enclave Image (`Silo` x86-64)

In `Silo` (`e52931f`, pinning `silo-os c05654d` and `winnow f0ada0b`), an AWS Nitro Enclave holds signing keys and attests via SHA-384 `PCR0` over its exact `bzImage`. Reproducing CI run `45054783871` byte-for-byte on macOS (`scripts/silo-image`) exposed two build-reproducibility subtleties:

1. **Cross-host flag divergence:** On x86-64 Linux, `silo-os` links Lake's `-O3 -DNDEBUG -fPIC` objects; on non-Linux hosts, `build-bare` recompiles C at `-O2` without `-fPIC`, yielding a distinct binary.
2. **Build-directory leakage into `.rodata`:** Because `silo-os` compiles seven of its own C files without `-DNDEBUG`, `lean.h` assertion strings embed `/home/runner/.elan/toolchains/…/lean.h` directly into the enclave image — making `PCR0` depend on the builder's `$HOME` path length unless remapped (`CI_HOME`).

With both controlled, [`scripts/silo-image`](./scripts/silo-image) reproduces the exact attested `silo-signer.bzImage` (`SHA-256 = 9f5b2c23382b54065eafef2177b7a988b8e79185b226314cb9cafb965a26fc0a`) and all three Nitro `PCR0` measurements (regtest, signet, mainnet).

### 2.3 Closing the `lock`-Prefix Lifter Gap and Isolating the 6-Function SSE Frontier

In the attested image (`obj/silo-x64/sym`), `SecpCt` comprises **99 functions** (`16,021` instructions, `1,990` `jcc`, `1,200` `call`, `125` `lock`-prefixed instructions, `68` SSE instructions across 6 functions, and `0` divisions). Prior to our patch, `machine-checked`'s x86-64 decoder rejected the `0xF0` `lock` prefix, aborting on Lean's inlined atomic reference-count decrement (`lock decl` / `lock subl`) in 35 of the 99 `SecpCt` functions — blocking everything above basic field ops (`Point.add`, `sign`, `verify`).

Adding minimal `0xF0` `lock`-prefix validation (`lockOk` on memory-destination ALU/unary/`bit`/`xchg` operations under single-threaded `Lprog` semantics) to `MachineChecked/X86/Lift/Instr.lean` transformed coverage across the entire 6,873-function enclave kernel (the abort counts reproduce, commands in [winnow-lean#168](https://github.com/winnowwallet/winnow-lean/issues/168)):

| Binary Target | Functions Read Whole | Instructions Read | Unread `SecpCt` Bytes | Whole-Image `abort`s | Remaining Blockers |
|---|---:|---:|---:|---:|---|
| Attested `sym` (before `0xF0`) | 58 / 99 (58.6%) | ~13,950 | 7,412 / 57,456 (12.9%) | 9,735 | 35 `lock`, 6 SSE |
| **Attested `sym` (after `0xF0`)** | **93 / 99 (93.9%)** | **15,695** | **794 / 57,456 (1.4%)** | **337** | **6 SSE functions only** |
| **Integer-only `int` (after `0xF0`)** | **99 / 99 (100.0%)** | **15,920** | **0 / 57,467 (0.0%)** | — | **None (0 unread bytes)** |

The remaining 1.4% gap on `sym` consists solely of 6 functions where LLVM `-O3` SLP-vectorizes adjacent 64-bit limb masks or zero-tests into 128-bit `%xmm` operations (`Fe.ofWord`: `xorps`; `Fe.isZero`, `Fe.choose`, `Sc.isZero`, `Sc.neg`, `Sc.negIf`: `movdqu`/`pand`/`por`/`pshufd`). Compiling `SecpCt` with `-mno-implicit-float -fno-vectorize -fno-slp-vectorize` (`int`) eliminates all 68 vector instructions and lifts **99/99 functions (100.0%, 0 unread bytes)**.

For `Fe.add` (`430` bytes at `0x10149b0`) and `Fe.sub` in the attested image, [`X64/SiloAsm/FeAddMatch.lean`](./X64/SiloAsm/FeAddMatch.lean) and [`X64/SiloAsm/FeSubMatch.lean`](./X64/SiloAsm/FeSubMatch.lean) prove whole-function memory-and-register correctness on the `m_rc = 1` path (`feadd_unique`, `fesub_unique`) from prologue entry through loads, 256-bit modular arithmetic, in-place object stores, callee-saved restoration, and `ret`.

---

## 3. Computable Binary-Level Secrecy & Stack-Residue Checking

Proving input–output equivalence (`feadd_unique`) does not by itself prove absence of timing channels or secret memory residue. In [`X64/SiloAsm/Secrecy.lean`](./X64/SiloAsm/Secrecy.lean) and [`X64/SecrecyMain.lean`](./X64/SecrecyMain.lean) (`secrecy-audit`), we construct a computable abstract interpreter directly over lifted x86-64 `Lprog` programs. It is a checker without a soundness theorem: its own header says it is "not yet accompanied by a formal non-interference soundness theorem over `Lprog.Sem`".

### 3.1 Two-Point Secrecy Domain and Heap/Stack Transfer Semantics

Our abstract state tracks a 5-element domain `ValClass`:

$$\mathcal{V} = \{\mathsf{pub}, \; \mathsf{sec}, \; \mathsf{rspOff}(\delta : \text{Int}), \; \mathsf{objPtr}(\sigma : \text{ObjShape}), \; \mathsf{unknown}\}$$

over all architectural GPRs, EFLAGS (`cf, zf, sf, ovf, pf`), temporary micro-registers (`t0..t5`), and `rsp`-relative stack frame offsets `stack : List (Int × ValClass)`:

- **Pointer vs. payload separation:** An object pointer `.objPtr shape` (`Fe`, `Sc`, `Gej`, `Aff`, `Bytes`, `PairFeSc`) has a **public** header at byte offset `0` (`m_rc`, `m_tag`, `m_other`) and **secret** scalar limbs at payload offsets `≥ 8` (or recursive sub-objects for `Bytes` / `PairFeSc`). Thus Lean's reference-count branches (`cmp $1, (%rsi); je ...`) evaluate on `.pub` headers without false positives, whereas any branch or memory address depending on limb bytes `8(%rsi)..32(%rsi)` is flagged immediately.
- **Worklist fixed-point & interprocedural summaries:** `analyzeWithEnv` iterates basic-block states across `Lgoto` and `Lcond` edges to fixed point, checking at every instruction:
  1. `Lcond c _`: operand taint of `c` must not be `.sec` (no secret branch);
  2. `Op.load` / `Op.store`: effective address taint must not be `.sec` (no secret memory index/lookup);
  3. `Lcall`: records every stack slot holding `.sec` across external calls (`liveSecretSlotsAtCall`), models `lean_alloc_*` / `lean_dec_ref_cold` as returning fresh pointers and clobbering caller-saved registers, and follows `SecpCt` callees up to `--depth 8`;
  4. `Lret`: records every local stack slot below entry `%rsp` still holding `.sec` upon function exit (`unwipedSecretSlotsAtRet`).

### 3.2 Kernel-Evaluated Verdicts and Whole-Library `SecpCt` Audit (`99` Functions)

In [`X64/SiloAsm/SecrecyProofs.lean`](./X64/SiloAsm/SecrecyProofs.lean), there are **10 theorems** under strictly `[propext, Classical.choice, Quot.sound]` (`0` `sorry`, `0` `bv_decide`):

None of the ten is a soundness or non-interference theorem. Each states what `checkFundef` returns on one specific lifted function, evaluated in the kernel by `decide +kernel`:

- `feadd_timing_clean`, `fesub_timing_clean`: the checker returns `isTimingClean = true` on the attested `FeAdd` and `FeSub` lifts.
- `feadd_stack_residue`, `fesub_stack_residue`: the checker returns `liveSecretSlotsAtCall = [-64, -56]` and `unwipedSecretSlotsAtRet = [-64, -56]` on both, that is, it reports **2 secret 64-bit limb words** spilled across `lean_alloc_small_object_core` on the shared allocation path (`m_rc > 1`) and still there at `ret`.
- `fechoose_int_timing_and_residue`: the same two kinds of verdict for integer-only `Fe.choose` (clean; slots `[-72, -64, -56]`).
- `fesame_control_flagged`: the checker returns three `secretBranch` leaks on control `Fe.same`.
- `feadd_lift_secrecy`, `fesub_lift_secrecy`, `fechoose_int_lift_secrecy`, `fesame_lift_control_flagged`: the four statements above composed with the lift certificates (`FeAdd.f0_eq` and so on), so that each is about the term the kernel checked to be the lift of the function's bytes.

What these establish is that the checker's output on those four functions is as stated. They do not establish that a function the checker calls clean has no secret-dependent branch or address: the checker reports clean on five small programs that do branch on a secret ([winnow-lean#159](https://github.com/winnowwallet/winnow-lean/issues/159)).

Running `secrecy-audit obj/silo-x64/secpct-int.lprog --depth 8` across the full `SecpCt` library yields:

- **27 / 27 `[ct]` functions in the tool's built-in list (`defaultAuditSuite` in `SecrecyMain.lean`: nine `Fe.*`, eight `Sc.*`, `Point.add`, `Point.double`, `Point.choose`, `Point.neg`, `Point.affine`, `Point.mulGenerator`, `publicRaw`, `signRaw`, `addRaw`, `Ecdsa.signRaw`):** the checker reports **`CLEAN`** (`0` secret branches, `0` secret memory addresses, `0` unchecked calls) on the integer-only build (`secpct-int.lprog`), which is not the attested code. On the attested image it reports 15 `CLEAN` and 12 `INCOMPLETE`, where the lift stops at SSE instructions. With the fail-closed checker of draft pull request [winnow-lean#170](https://github.com/winnowwallet/winnow-lean/pull/170) (not merged), on the no-vector build, it no longer reports all 27 clean: trusting unresolved calls, 16 clean, 8 leak reports and 3 unknown; not trusting them, 3 clean, 22 leak reports and 2 unknown; whether the 8 are real is not known (table in [winnow-lean#159](https://github.com/winnowwallet/winnow-lean/issues/159)). The checker is unproved and known to miss some patterns ([winnow-lean#159](https://github.com/winnowwallet/winnow-lean/issues/159)). The tool prints verdicts and exits `0` whatever they are, so it is not a gate ([winnow-lean#166](https://github.com/winnowwallet/winnow-lean/issues/166)).
- **3 / 3 `[control]` functions (`Fe.same`, `Sc.same`, `Point.mulPublic`):** the checker reports **`LEAK`** (`Fe.same` and `Sc.same` flagged at 3 short-circuit `jne` branches each).
- **System V x86-64 stack-spill census (tracked in [winnow-lean#157](https://github.com/winnowwallet/winnow-lean/issues/157)):** Because System V x86-64 provides only 6 callee-saved GPRs (`rbx, rbp, r12..r15`) vs. ARM64's 10 (`x19..x28`), live limbs spill onto the stack whenever `lean_alloc_ctor` is called *after* loading inputs or when 15-GPR pressure overflows (`Fe.add`/`Fe.sub`: `2` words `[-64, -56]`; `Fe.choose`/`Sc.mul`: `3` words `[-72, -64, -56]`; `Fe.mul`: `32` words `[-296..-48]`).

---

## 4. Multi-Level Round-Trip Dynamics (`Lean <-> C <-> x86-64`)

To probe how compiler invariants deform under repeated lowering and lifting, we run an iterative "back-translation" experiment at two abstraction depths across five `SecpCt` primitives (`Fe.add`, `Fe.sub`, `Fe.choose`, `Fe.mul`, and negative control `Fe.same`).

### 4.1 Stage 1: Four-Pass `Lean -> C -> Lean` Convergence (`RoundTripCMatch`)

In [`scripts/roundtrip_c.py`](./scripts/roundtrip_c.py), we iterate `Lean_0 -> C_1 -> Lean_1 -> C_2 -> Lean_2 -> C_3 -> Lean_3 -> C_4` using `lean -c` and a structured C-to-Lean SSA reconstructor:

| Function | `Lean_0 -> Lean_1..3` (`let`s) | `C_1..C_4` Lines / Locals | Refcount / Data `if`s | Alpha Fixed Point | Raw Byte Fixed Point |
|---|---:|---:|---:|---|---|
| `Fe.add` | `8 -> 93 -> 93 -> 93` | `137` / `98` | `2` / `0` | Pass 1 (`C_1 = C_2 = C_3 = C_4`) | Pass 2 (`C_2 = C_3 = C_4`) |
| `Fe.sub` | `8 -> 60 -> 60 -> 60` | `104` / `65` | `2` / `0` | Pass 1 (`C_1 = C_2 = C_3 = C_4`) | Pass 2 (`C_2 = C_3 = C_4`) |
| `Fe.choose` | `0 -> 21 -> 21 -> 21` | `65` / `26` | `2` / `0` | Pass 1 (`C_1 = C_2 = C_3 = C_4`) | Pass 2 (`C_2 = C_3 = C_4`) |
| `Fe.mul` | `16 -> 756 -> 756 -> 756` | `800` / `761` | `2` / `0` | Pass 1 (`C_1 = C_2 = C_3 = C_4`) | Pass 2 (`C_2 = C_3 = C_4`) |
| `Fe.same` | `0 -> 12 -> 12 -> 12` | `43` / `12` | `0` / `3` | Pass 1 (`C_1 = C_2 = C_3 = C_4`) | Pass 2 (`C_2 = C_3 = C_4`) |

Once `Lean_0` helper calls inline into flat `UInt64` SSA (`Lean_1`), Lean 4's LCNF pipeline is **strictly idempotent** (`Lean_1 = Lean_2 = Lean_3` syntactically!). One subtle ABI trap had to be solved to prevent divergence on `Fe.same`: Lean erases `Bool` to `uint8_t` in C; lifting `uint8_t` back as `UInt8` rather than `Bool` causes LCNF to inject redundant `lean_uint8_dec_eq` join points (`43 -> 137` C lines, `3 -> 8` data `if`s). [`X64/SiloAsm/RoundTripCMatch.lean`](./X64/SiloAsm/RoundTripCMatch.lean) proves **20 theorems** (15 functional equivalences of Pass 1..3 against `SecpCt` for the five functions, and 5 `rfl` fixed-point theorems, `feAdd_c_fixedpoint` .. `feMul_c_fixedpoint`, which say the three reconstructed passes are the same term; for `Fe.mul`, Passes 1 and 2 follow from Pass 3 through that `rfl`) under `[propext, Classical.choice, Quot.sound]`.

### 4.2 Stage 2: Full x86-64 Binary Round-Tripping and the Five Dynamical Regimes

In [`scripts/roundtrip_x64.py`](./scripts/roundtrip_x64.py), each pass compiles Lean to C, compiles C to a static Linux x86-64 ELF via Clang 23.1.0 (`-O3`, `-O2`, `-O0`), lifts the ELF to `Lprog` via `machine-checked`, reconstructs pure Lean from the `m_rc = 1` register/memory execution graph with a Python script (`lprog_lift_lib.py`; the script is trusted, and nothing in Lean relates its output to the lift, [winnow-lean#163](https://github.com/winnowwallet/winnow-lean/issues/163)), and feeds that Lean back into the next pass (`80` binary records in [`roundtrip/x64/summary.md`](./roundtrip/x64/summary.md)). Comparing three reconstruction idioms (`mask-u64`, `ite-u64`, and `naive-bitvec`) reveals **five distinct dynamical regimes**:

| Regime | Configuration | Pass Trajectory (`ELF_1 -> ELF_2 -> ELF_3 -> ELF_4`) | Secrecy Trajectory | Mechanism |
|---|---|---|---|---|
| **1. Branchless Fixed Point** | `mask-u64` (`-O2`/`-O3`) `Fe.sub`, `Fe.add` | `Fe.sub`: `102 -> 102 -> 102 -> 102` insns (exact hash `2e22d6e8` Pass 1!)<br>`Fe.add`: `128 (4 cmov) -> 137 (0 cmov) -> 137 -> 137` insns | `CLEAN -> CLEAN -> CLEAN -> CLEAN` | Lifting `cmov` to bitwise `(0 - cond) &&& ...` eliminates `cmov` permanently on Pass 2+ |
| **2. Period-2 Limit Cycle** | `mask-u64` (`-O3`/`-O2`) `Fe.choose` | `65 -> 65 -> 65 -> 65` insns, alternating hashes `d034d26e` $\leftrightarrow$ `5b8dc9c4` (`ELF_1 == ELF_3`, `ELF_2 == ELF_4`) | `CLEAN -> CLEAN -> CLEAN -> CLEAN` | Commutative `and`/`or` operand swap across lift/recompile toggles register assignment with period 2 |
| **3. Secret-Branching Fixed Point** | `ite-u64` (`-O3`/`-O2`) `Fe.add`, `Fe.choose` | `Fe.add`: `128 (0 leak) -> 136 (jcc 3->5) -> 136 -> 136` (`e160a595`)<br>`Fe.choose`: `65 -> 26 (jcc 3->5) -> 26 -> 26` (`a5e0af6e`) | `CLEAN -> LEAK(1) -> LEAK(1) -> LEAK(1)` | Lifting `cmov`/`test` to `if cond != 0` creates LCNF constructor join points & pointer eta-returns that defeat LLVM `-O3` if-conversion |
| **4. Linear Spill Drift** | `ite-u64` (`-O0`) `Fe.add`, `Fe.choose` | `Fe.add`: `443 -> 433 -> 507 -> 577` insns (`+70` insns, `+72` spills/pass)<br>`Fe.choose`: `27 -> 102 -> 172` insns | `LEAK` + growing stack residue | `-O0` materializes each `ite` boolean into a byte stack slot that lifts as a fresh branch-and-spill wrapper each pass |
| **5a. $2^k$ Branch Explosion** | `mask-u64` (`-O0`) `Fe.same` | `77 -> 467 -> 1,173 -> 2,665` insns; **`jcc`: `3 -> 7 -> 15 -> 31`** ($2^{k+1}-1$); spills `16 -> 111 -> 287 -> 659` | `LEAK(3) -> LEAK(7) -> LEAK(15) -> LEAK(31)` | At `-O0`, Clang lowers each `Bool` match arm through an intermediate flag check; lifting both arms doubles branch count every pass |
| **5b. `Nat` Bignum Collapse** | `naive-bitvec` (`-O3`) `Fe.add`, `Fe.choose` | `Fe.add`: `128 -> 2,352` insns (`jcc: 3 -> 352`)<br>`Fe.choose`: `65 -> 699` insns (`jcc: 3 -> 105`) | `CLEAN -> LEAK(177)` / `LEAK(136)` | `BitVec 64` wraps arbitrary-precision `Nat` (`lean_nat_*` GMP heap tag checks on every word op) |

#### Semantic Domain Narrowing in Regime 3 (`ite-u64` `Fe.choose`)

Regime 3 also uncovered a deep semantic phenomenon. Source `SecpCt.Fe.choose (m : UInt64) a b` performs bitwise `select m a_i b_i = b_i ^^^ (m &&& (a_i ^^^ b_i))`, which is defined for all $2^{64}$ bit-masks `m`. However, when LLVM compiles `Lean_1` under `ite-u64`, `Fe.choose` branches on `m != 0` (`testq %rdi, %rdi; je ...`) and eta-reduces to returning pointer `a` or `b` directly! Consequently:

- On all valid boolean masks $m \in \{0, \text{0xffffffffffffffff}\}$, `feChooseIte` agrees bit-for-bit with `SecpCt.Fe.choose` (proved in `feChooseIteO3P1_eq`, `feChooseIteO3P2_eq`, `feChooseIteO3P3_eq`).
- On mixed bit-masks such as `m = 1`, `SecpCt.Fe.choose` selects only bit 0 while `feChooseIte` selects *all 64 bits* of `a`! Thus compiler `if`-conversion/branch synthesis **strictly narrows the semantic domain** from $\forall m : \text{UInt64}$ to the two-element invariant $\{0, 2^{64}-1\}$.

### 4.3 The Stage-2 Theorems (`55`) and 1,027-Instruction `-O3` `Fe.mul`

In [`X64/SiloAsm/RoundTripX64Match.lean`](./X64/SiloAsm/RoundTripX64Match.lean), there are **55 equivalence theorems** (`0` `sorryAx`): 36 for `Fe.add`, `Fe.sub`, `Fe.choose` and `Fe.same` under `mask-u64` at `-O3`/`-O2`/`-O0`, Passes 1..3; 18 for `Fe.add` and `Fe.choose` under `ite-u64` at the same levels and passes; and one for `Fe.mul` (`feMulMaskO3P1_eq`: `mask-u64`, `-O3`, Pass 1). There is no theorem for `Fe.mul` at Passes 2 and 3 or at `-O2`/`-O0`, and none for `naive-bitvec`. Each is about a Lean definition written by the Python reconstructor from the lifted code ([winnow-lean#163](https://github.com/winnowwallet/winnow-lean/issues/163)); a further 26 private lemmas support them.

While 256-bit `Fe.add`, `Fe.sub`, `Fe.choose`, and even 31-branch `feSameMaskO0P3_eq` discharge directly via `bv_decide`, monolithic bit-blasting of 1,027-instruction `-O3` `Fe.mul` (`feMulMaskO3P1`, 64 nonlinear 32×32 multiplications plus carry chains and $2^{256} \equiv 2^{32} + 977$ reduction) timed out in CaDiCaL, as did `u64_mul_comm : a * b = b * a`. (The reconstructed `feMulMaskO3P1` contains no `rtMulh64`: it is written with 32×32 products, like the source.)

The Pass-1 proof is generated by `emit_femul_modular_proof` in `roundtrip_x64.py`:

1. **Algebraic multiplier framing:** We prove `u64_mul_comm` algebraically via `BitVec.mul_comm` and `mul32_bound` via `Nat.mul_le_mul` + `omega` (0 SAT calls).
2. **Seventeen lemmas, then composition:** The emitter splits the reconstructed `Fe.mul` into 16 definitions `feMulStep00` .. `feMulStep33`, one per limb product, each proved equal to `SecpCt.mulAdd` on its inputs (`feMulStep00_eq` .. `feMulStep33_eq`), plus one 512→256 reduction lemma (`feMulRed_eq`, against `SecpCt.Fe.reduce`). `feMulMaskO3P1_eq` then follows by unfolding (`simp only`) and rewriting with the 17 lemmas, for all pairs of field elements. This is the only Stage-2 `Fe.mul` theorem ([winnow-lean#164](https://github.com/winnowwallet/winnow-lean/issues/164)).

---

## 5. Hardware Differential & `dudect` Timing Validation on Intel Emerald Rapids

The checker of Section 3 reports whether a lifted branch condition or memory address depends on secret inputs (it does not prove it), and the equivalence theorems are about what the code computes. To test whether microarchitectural artifacts, reference-count paths, or compiler lowering discrepancies surface on physical server silicon, we executed a 28-binary native hardware validation suite ([`roundtrip/tdx2_dudect.c`](./roundtrip/tdx2_dudect.c), [`roundtrip/tdx2_results.md`](./roundtrip/tdx2_results.md)) on a dual-socket **Intel Xeon Gold 6526Y (Emerald Rapids)** host (`tdx2`, Linux 7.0, pinned via `sched_setaffinity` to isolated physical core `CPU 21` with idle SMT sibling `CPU 53`, serialized `lfence; rdtsc` invariant `2.80 GHz` TSC, calibrated empty-pair overhead = `26` TSC ticks). The harness and per-configuration summaries are in the repository; the raw measurements and the 28 binaries are not, so the numbers below were measured on `tdx2` and cannot yet be reproduced from the repository ([winnow-lean#165](https://github.com/winnowwallet/winnow-lean/issues/165)).

### 5.1 Differential Bit-Exactness (`20,800,000 / 20,800,000`)

Across all **28 compiled binaries** (`104` compiled entrypoints $\times$ `2` reference-count modes = **208 `(function, rc)` hardware configurations**), we ran `100,000` vectors per configuration (`5,000` carry/$2^{63}$ limb boundary vectors, `45,000` canonical $< P$ vectors cross-checked against an independent 512-bit `__uint128_t` mod-$P$ C oracle, and `50,000` unconstrained `UInt64^4` vectors) across both:

- **`m_rc = 1` (exclusive in-place path):** destructive reuse of `b` with zero allocator calls; and
- **`m_rc = 2` (shared path):** `!lean_is_exclusive(b)` branch, reference-count decrement `2 -> 1`, and System V x86-64 stack-spill/restore frame across `callq lean_alloc_small_object_core(40)`.

All **20,800,000 / 20,800,000 (100.0%)** 4-limb outputs matched `Pass 0` bit-for-bit.

### 5.2 `dudect` Welch *t*-Test Results and Two Microarchitectural Lessons

Each configuration underwent `N = 50,000` batches $\times$ `16` calls of Welch's two-sample *t*-test (`|t| < 4.5` pass threshold):

| Suite Family | Configurations (`rc=1` & `rc=2`) | Median Latency (`-O3`, TSC ticks) | Welch `max \|t\|` Range | Hardware Verdict |
|---|---:|---:|---:|:---:|
| **`Pass 0` (`-O3` no-vec & default SSE, `-O2`, `-O0`)** `[ct]` fns | `40` | `add 18.3`, `sub 12.0`, `choose 5.2..7.0`, `mul 152.8..156.0` | `0.46 .. 2.79` | **40 / 40 PASS** |
| **`Stage 1` (`C-Pass 3`, `-O3`/`-O2`/`-O0`)** `[ct]` fns | `32` | `add 18.2`, `sub 12.0`, `choose 5.1..7.0`, `mul 153.0` | `0.64 .. 2.38` | **32 / 32 PASS** |
| **`Stage 2` (`x64 mask-u64` Passes 1..3, `-O3`/`-O2`/`-O0`)** `[ct]` fns | `60` | `add 20.9`, `sub 12.0`, `choose 7.1`, **`mul 141.0..146.1`** | `0.27 .. 2.62` | **60 / 60 PASS** |
| **Negative Control `Fe.same`** (all tiers & passes) | `36` | `1.9 .. 3.8` (`-O3`), `282 .. 2,493` (`-O0` $2^k$) | **`7.88 .. 304.84`** | **36 / 36 LEAK** |
| **`Stage 2` (`x64 ite-u64` Passes 1..3, `-O3`/`-O2`/`-O0`)** | `36` | `add 20.1`, `choose 3.6` (`-O3`) | **`21.47 .. 477.99`** | **36 / 36 LEAK** |
| **`Stage 2` (`x64 naive-bitvec` Pass 1, `-O3`)** | `4` | `add 21,089` (**`1,152x`** slower!), `choose 2,944` | **`1,560.41 .. 2,335.27`** | **4 / 4 LEAK** |

Three empirical findings stand out:

1. **The $2^{-224}$ canonicalization carry trap:** On uniform random canonical inputs $a, b < P$, `Fe.add`'s second reduction check (`s >= P = 2^256 - 4294968273` when `a + b < 2^256`) fires with probability $4294968273 / 2^{256} \approx 2^{-224}$ — completely invisible to naive random `dudect` inputs! Sampling 50% canonical boundary pairs $a \in (\delta, P), b = (P + \delta) - a$ ($\delta \in [0, 4294968272]$) exercises `s >= P` on valid canonical inputs: every `mask-u64` binary stays flat ($\max |t| \le 2.79$), whereas `ite-u64 (-O3)` immediately exposes its LCNF join-point branch ($|t| = 34.17\text{--}60.70$).
2. **Pre-`rdtsc` Branch History Register (BHR) & STLF driver bias:** On sub-10-tick functions (`Fe.choose`, `5.1..7.0` ticks), a `if (cls == 0)` branch or class-indexed counter increment `pos[cls]++` *outside* `lfence; rdtsc` perturbs Emerald Rapids' Global BHR and Store-to-Load Forwarding buffer across `lfence`, creating false $|t| = 6\text{--}35$ artifacts. Indexing a pre-populated L1d dual-class array `g_bank[cls][idx]` branchlessly eliminates all harness bias.
3. **Zero performance penalty for integer-only codegen — and a 6–10% `mulq` speedup:** Disabling SSE/SLP vectorization adds **`0.0` TSC ticks** to `Fe.add` (`18.3` vs. `18.3`), `Fe.sub` (`12.0` vs. `12.0`), and `Fe.mul` (`156.0` vs. `152.8`), while shrinking `Fe.choose`'s `rc=2` stack spills from 64 bytes (`%xmm1..%xmm4`) to 24 bytes (`3` GPRs). Moreover, `Stage 2` `mask-u64 (-O3)` `Fe.mul` (`141.0` ticks) ran **6–10% faster** than `Pass 0` (`156.0` ticks); the cause has not been established.

---

## 6. Comparative Review of Bitcoin Core's `libsecp256k1` and a Hardening Prototype

To benchmark our findings against battle-tested C cryptographic engineering, we reviewed `bitcoin-core/secp256k1` across ten defensive mechanisms and adapted its core binary-hardening idioms to Lean 4's reference-counted runtime.

### 6.1 Architectural Comparison (`libsecp256k1` vs. `Winnow/SecpCt`)

| Defense Mechanism | `bitcoin-core/secp256k1` | `Winnow/SecpCt` (Baseline) | Hardened Prototype & `@[secret]` Design |
|---|---|---|---|
| **Mask value barriers** | `secp256k1_int_cmov`: `VG_UNDEF` / volatile-asm barrier stops LLVM branch synthesis | Pure `UInt64` `(0 : UInt64) - bit` (LLVM converts to `cmovns` / SSE) | `CT.barrier64` (`rfl` in kernel, `asm volatile("" : "+r"(x))` in C): `0` `jcc`, `0` `cmov` |
| **Constant-time equality** | Branchless XOR/OR limb accumulation | `Fe.same` / `Sc.same` use short-circuit `&&` (`3` `jne`, `\|t\| = 160` LEAK) | `feCtEq`: XOR/OR + `CT.barrier64` (`0` `jcc`, checker reports `CLEAN`, proved `= Fe.same`) |
| **Memory model & spills** | Caller-allocated stack structs; 0 heap allocs in field/group ops | Refcounted 40B heap `Fe`; late `lean_alloc_ctor` spills 2–32 secret words on x86-64 | `@*` elides slow-path alloc; alloc-before-load eliminates call spills (`0` words) |
| **Secret zeroization** | `secp256k1_memczero` / explicit volatile wipe of stack nonces & keys before return | `lean_free_small_object` returns unwiped secret limbs to `mimalloc` freelist | `lean_memzero_explicit` before free + `zero_call_used_regs("used")` + stack scrub |
| **Scalar multiplication** | Fixed-window constant-time Strauss/Pippenger + **`secp256k1_ecmult_gen` blinding** ($kG = (k-b)G + bG$) | Constant-time 4-bit masked table scan (`16` entries scanned branchlessly); no projective/scalar blinding | Constant-time table scan + `@*` mutable blinding context roadmap |
| **Verification tests** | `ctime_tests.c` (Valgrind Memcheck undefined-bit taint) + exhaustive subgroup tests | **605 Lean kernel theorems** + binary `machine-checked` lift + `secrecy-audit` + `tdx2` `dudect` | Kernel functional proofs + binary secrecy checker (unproved) + zero-store counts + silicon `dudect` |

### 6.2 `-O3` x86-64 Hardening Prototype (`SiloAsm.HardenedProofs`)

In [`scripts/verify_hardened.py`](./scripts/verify_hardened.py) and [`X64/SiloAsm/HardenedProofs.lean`](./X64/SiloAsm/HardenedProofs.lean), we compiled three hardened adaptations with Clang 23.1.0 `-O3` to x86-64 ELF, lifted the resulting binaries back into Lean via `machine-checked`, and state six theorems about the lifts. Four record checker verdicts or store counts, evaluated in the kernel; two are equalities with the source:

1. **Barrier-protected constant-time equality (`HardenedFeCtEq`):**
   - `hardened_fecteq_clean_and_zero_spill`: `checkFundef` returns `isTimingClean = true`, `liveSecretSlotsAtCall = []`, and `unwipedSecretSlotsAtRet = []`, with all caller-saved registers cleared before `ret`.
   - `lifted_fecteq_iff_same`: `∀ a b : SecpCt.Fe, liftedFeCtEq a b = SecpCt.Fe.same a b` (replacing `Fe.same`'s 3 `jne` leaks with straight-line `xorq`/`orq` + barrier).
2. **Zero-spill `Fe.add` via alloc-before-load + `zero_call_used_regs("used")` (`HardenedFeAdd`):**
   - Hoisting `v_excl = lean_is_exclusive(b)` and `lean_alloc_ctor(0, 0, 32)` *ahead* of the 8 `lean_ctor_get_uint64` limb loads (and running `if (!v_excl) lean_dec_ref(b)` *after* storing the output limbs) ensures zero external calls occur while any secret limb is live in a register, and the checker no longer reports the `[-64, -56]` stack spills (`hardened_feadd_clean_and_zero_spill`: `liveSecretSlotsAtCall = []`, `unwipedSecretSlotsAtRet = []`), with `lifted_feadd_zerospill_eq : ∀ a b, liftedFeAddZeroSpill a b = SecpCt.Fe.add a b`.
3. **DSE-resistant heap zeroization vs. Clang `-O3` Dead Store Elimination (`HardenedFeWipe` vs. `HardenedFeWipeDse`):**
   - `hardened_fewipe_retains_stores`: with `__builtin_memset(payload, 0, 32)` followed by `__asm__ __volatile__("" : : "r"(payload) : "memory")` prior to ISO C `free(o)` (`49` ELF bytes), the lifted `-O3` x86-64 binary retains all **4 $\times$ 64-bit zeroing `movq $0, offset(%rdi)` stores** (`countZeroStores fd ≥ 4`).
   - `naive_fewipe_dse_eliminated`: omitting the inline-asm memory barrier before `free(o)` (`13` ELF bytes, matching Lean's non-`LEAN_MIMALLOC` libc deallocation path and LTO-visible allocators) causes Clang `-O3` DSE to **delete all four 64-bit zeroing stores** (`countZeroStores fd = 0`), leaving all 32 secret bytes intact on the allocator freelist!

---

## 7. Upstream Compiler Implementation: `@[secret]` Layered on `@*` Uniqueness (`secret-v1`)

Rather than maintaining fragile post-hoc C regex patches — or supporting reference-counted (`m_rc > 1`) secret heap objects where an unintended alias silently defers `lean_dec_ref` zeroization and triggers cold-path `lean_alloc_ctor` stack spills — [`SECRET_RFC.md`](./SECRET_RFC.md) integrates `@[secret]` directly on top of `uniqueness-v2` (`@* T`):

1. **One-way layering of `@[secret]` on `@*` (`uniqueness-v2`):** `@* T` alone remains pure, zero-overhead aliasing (`m_rc == 1`) for zero-copy arrays and DMA `Region`s, while **`@[secret]` requires and uses `@*` unique ownership (`m_rc == 1`) + `@&` lending (`keepsNothing`)** rather than supporting reference-counted (`m_rc > 1`) secret sharing. The uniqueness checker rejects sharing a secret; in the cases tested, drops of a whole owned secret emit `lean_wipe_free_ctor` (`memzero_explicit` + `lean_free_small_object`, with no `lean_dec_ref` / `lock subl`), and `ExpandResetReuse` elides `isShared` and slow-path allocation. `secret-v1` had five known defects until pull request [posix4e/lean4#2](https://github.com/posix4e/lean4/pull/2) was merged on 2026-12-11, which fixed all of them: the `@[secret]` checker did not compare a `@pub` result with the function body and did not check functions without `@[secret]` ([lean-unique#1](https://github.com/posix4e/lean-unique/issues/1)); the uniqueness check accepted a program that shares a `@*` value ([lean-unique#7](https://github.com/posix4e/lean-unique/issues/7)); a `@*` parameter named `result` was read as the function's result, so sharing the value passed to it was accepted ([lean-unique#7](https://github.com/posix4e/lean-unique/issues/7)); reading a field of a secret nested in another secret gave a double free ([lean-unique#9](https://github.com/posix4e/lean-unique/issues/9)); and an unused `SecretBuffer.wipe` was removed by the compiler and two `CT.barrier64` on one value were merged ([lean-unique#2](https://github.com/posix4e/lean-unique/issues/2)). A projection out of a unique secret still emits a reference-count increment after that pull request.
2. **Zero kernel footprint via side-tables:** Mirroring `uniqueSigExt`, `@[secret]` type layouts (`secretTypeExt`) and `@pub T` parameter exemptions (`secretSigExt`) erase before kernel type-checking. All existing `SecpCt` theorems continue to type-check without modification, and unannotated modules compile to byte-identical C.
3. **Fail-closed LCNF `.mono` taint checker (`LCNF/Secret/Check.lean`):** Running immediately after `saveMono` beside `Uniqueness/Check.lean`, all parameters of a `@[secret]` function default to $\mathsf{Sec}$ (catching raw `UInt64` masks like `Fe.choose`), while literals, `SecretBuffer.size`, `@pub T` parameters, and explicit `declassify% "reason" e` markers evaluate as $\mathsf{Pub}$. Multi-arm `cases` branches, `div`/`mod`, `Nat` bignum ops, secret shift counts, secret array indexing, and unchecked calls on $\mathsf{Sec}$ values fail compilation with source positions.
4. **Impure & `EmitC` three-layer lowering:**
   - `ExplicitRC` / `ExpandResetReuse` / `EmitC` lower `dec` and `del` on a whole owned `@[secret]` fixed-layout constructor to compile-time-sized `lean_wipe_free_ctor` in the cases tested (see the gaps above), elide `isShared` on `@*` in-place updates, and hoist fresh scalar-only `lean_alloc_ctor` calls ahead of scalar `sproj` loads;
   - Variable-length secrets use a fixed-capacity `SecretBuffer` (forbidding silent reallocating `ByteArray.push`);
   - `EmitC` emits per-function `__attribute__((zero_call_used_regs("used"), target("no-sse,no-mmx")))` on x86-64 and `target("+nofp+nosimd")` on ARM64 (verified on Lean's bundled Clang 23.1.0), eliminating the 6-function SSE lifter gap *per function* without global compiler flags, plus outer-wrapper `lean_scrub_stack` frame wiping on high-register-pressure kernels (`Fe.mul`).

### 7.1 Worked Source, Theorem, and Diagnostic Examples (`stage1`)

On branch `secret-v1` (the author's measurement, not re-run and not checked by any CI: `8,655/8,655` targets built with `0` warnings; `1,371/1,371` unannotated `Init`/`Std`/`Lake` C modules byte-identical to `stage0`), `@&` lending allows multi-use reads (`feSqr`) with zero reference-count traffic while kernel types remain plain:

```lean
@[secret]
structure Fe where
  a0 : UInt64  a1 : UInt64  a2 : UInt64  a3 : UInt64

@[secret] def feAddInPlace (a : @& Fe) (b : @* Fe) : @* Fe := ...  -- in-place: 0 jcc, 0 calls, 0 spills
@[secret] def feMul (a b : @& Fe) : @* Fe := ...                   -- alloc hoisted ahead of limb loads
@[secret] def feSqr (a : @& Fe) : @* Fe := feMul a a               -- lends `a` twice: 0 inc, 0 dec

@[secret] def feCtEq (a b : @& Fe) : Bool :=
  let d := (a.a0 ^^^ b.a0) ||| (a.a1 ^^^ b.a1) ||| (a.a2 ^^^ b.a2) ||| (a.a3 ^^^ b.a3)
  declassify% "eq" (CT.isZero64 d) == 1

-- Kernel types carry no @* or @pub metadata, so specifications prove by `rfl`:
theorem ct_barrier64_eq (x : UInt64) : CT.barrier64 x = x := rfl
theorem feSqr_def (a : Fe) : feSqr a = feMul a a := rfl
```

Conversely, attempting reference-counted sharing, variable-capacity buffers, or secret-dependent control flow fails at compile time:

```lean
@[secret] def badSharedParam (x : Fe) : UInt64 := x.a0
-- error: parameter `x` of `@[secret]` type `Fe` in `badSharedParam` must be marked `@*` (unique owner)
-- or `@&` (non-escaping borrow); shared reference-counted `@[secret]` values are forbidden

@[secret] structure BadByteWrap where buf : ByteArray
-- error: cannot mark `BadByteWrap` as `@[secret]`: field of type `ByteArray` uses variable-capacity
-- container `ByteArray`, which may reallocate without zeroizing old memory; use fixed-capacity `SecretBuffer` instead

@[secret] def badSecretIf (m : UInt64) (a b : @& Fe) : @* Fe :=
  if m == 0 then ⟨a.a0 + 1, a.a1, a.a2, a.a3⟩ else ⟨b.a0 + 1, b.a1, b.a2, b.a3⟩
-- error: `@[secret]` function `badSecretIf` branches on a secret value; use `CT.select64` / `CT.mask64` or explicit `declassify%`
```

### 7.2 Verbatim `stage1` x86-64 `-O3` Lowering

Compiling `stage1`'s emitted C with plain `clang -O3` (zero CLI vector-disable flags) produces **0 `lean_is_exclusive` calls**, **0 SSE/XMM instructions**, **0 `lock` instructions**, and **0 stack spills** (`secrecy-audit --depth 8` reports all of them `CLEAN`):

```asm
l_feConsumeWipe:                        # owned @* Fe dropped at scope exit
    pushq   %rbx
    leaq    8(%rdi), %rax
    movq    16(%rdi), %rbx
    movq    $0, 16(%rdi)                # 4 x 8B payload zero stores retained at -O3
    addq    8(%rdi), %rbx
    movq    $0, 8(%rdi)
    addq    24(%rdi), %rbx
    movq    $0, 24(%rdi)
    addq    32(%rdi), %rbx
    movq    $0, 32(%rdi)
    #APP                                # memory barrier defeats Clang -O3 DSE
    #NO_APP
    callq   mi_free@PLT                 # free with no refcount check in this tested case
    movq    %rbx, %rax
    popq    %rbx
    xorl    %edi, %edi                  # caller-saved GPR wiped before ret
    retq
```

Similarly, in `l_feChoose` (`51` insns, previously cut short by SSE `movdqu` and spilling `3` secret words across `lean_alloc_ctor`), `stage1` hoists `callq lean_alloc_small_object_core` to entry *before* any `8(%rbx)..32(%r14)` limb loads, masks all four limbs in GP registers across `0`-byte `#APP` barriers, stores `8(%rax)..32(%rax)`, and zeroes `%rcx..%r11` before `retq`.

### 7.3 Architectural Split: In-Compiler `@[secret]` vs. Standalone `Lean -> C -> Asm -> Lean` Tooling for `LeanNative`

A natural design question is whether the `Lean -> C -> Asm -> Lean` lifter and binary measurement pipeline should live *inside* the Lean 4 compiler or as a *separate post-build tool* (for example alongside `LeanNative`'s `verify-app` / `leannative-release` pipeline and `silo-os`'s `build-bare`). Our empirical findings strongly favor **keeping `@[secret]` + `@*` inside the compiler, and shipping `Lean -> C -> Asm -> Lean` as a standalone `LeanNative` / enclave binary audit & measurement tool**:

1. **Lean's compiler stops at `.c`.** Half of the real-world hazards uncovered in this paper arise *after* `EmitC`: Xcode compiling `LeanNative` iOS objects without `-DNDEBUG` (`32,210` ARM64 instructions and `706` live assertions vs. `16,697` and `0`), Apple Clang's Mach-O vs. ELF register-allocation divergence (`2/117` identical functions), `$HOME` assertion paths shifting Nitro `PCR0` measurements, System V x86-64 (6 callee-saved GPRs) vs. ARM64 (10 callee-saved GPRs) stack-spill frames, and Clang `-O3` DSE. None of these exist at LCNF time; all of them are directly observable on the final linked `.o` / `.app` / `bzImage`.
2. **ISA semantics and decompilers are heavy and target-coupled.** Pulling `code-verification` (ARMv9.4-A + Rust `arm64-decompile`) and `machine-checked` (x86-64/RISC-V, ~1.8 GB of architecture libraries) into `lean4` would bloat compiler builds for every user, whereas `LeanNative` already owns native target packaging, simulator/device CI gates, and artifact provenance (`evidence.json`).
3. **Clean manifest handoff (`--secret-manifest` / `.note.lean.secret`).** Planned, not implemented: the compiler would export a compact per-module JSON manifest (or non-allocated ELF/Mach-O note section) listing every `@[secret]` C symbol (`l_feAddInPlace`, `l_feMulScrub___secret_body`), its `@pub` parameter bitmask, and its `@[secret]` object layouts. The standalone `LeanNative` binary measurement tool would ingest the final compiled binary + manifest in CI to:
   - gate release builds on `0` `lean_notify_assert` sites, `0` unexpected SIMD/division instructions, `0` secret branches/addresses, `0` unwiped stack spills, and `≥ N` retained zeroization stores;
   - track instruction/register/spill regressions across Xcode and LLVM upgrades; and
   - optionally emit lifted Lean models for kernel `bv_decide` equivalence and multi-pass round-trip stability checks.

---

## 8. Related Work

Constant-time preservation through compilation has been proved for a verified compiler: Barthe et al. (POPL 2020) show that a modified CompCert preserves cryptographic constant-time (CompCert-CT). We prove nothing about Lean's compiler or about Clang; we examine what they emit, one program at a time. Verified taint analysis at the assembly level exists in Vale (Bond et al., USENIX Security 2017), where the analysis itself is proved sound; the checker of Section 3 is not. Constant-time checking of compiled binaries exists in Binsec/Rel (Daniel, Bardin and Rezk, S&P 2020). Bitcoin Core's `libsecp256k1`, our comparison point in Section 6, has Coq/VST proofs. Decompilation of machine code into a prover's logic is Myreen's work (2008), and Sewell, Myreen and Klein (PLDI 2013) used it for translation validation of the compiled seL4 kernel. The lifters used here are others' work: `google-deepmind/code-verification` for arm64 and `Verified-zkEVM/machine-checked` for x86-64. `dudect` and Valgrind-based taint tests are established dynamic checks, and we use `dudect` as a measurement only. What this work adds is narrower than any of these: a kernel-checked, per-program audit and equality, inside one Lean 4 kernel, of assembly produced by an unverified commodity compiler, for x86-64 and arm64, against the functional Lean source.

---

## 9. Trusted Computing Base, Limitations, and Reproducibility

### Trusted Computing Base (TCB)

- **Lean 4 Kernel & `bv_decide`:** `SecpCt`'s 605 source theorems and `SiloAsm.SecrecyProofs`'s 10 checker-verdict theorems use strictly `[propext, Classical.choice, Quot.sound]`. Bit-vector equivalence theorems (`FeAddMatch`, `FeSubMatch`, `RoundTripCMatch`, `RoundTripX64Match`, `HardenedProofs`) additionally use `Lean.ofReduceBool` / `Lean.ofReduceNat` via verified LRAT certificates (`bv_decide`).
- **ISA Decoders & Lifters:** On ARM64, `code-verification`'s model is validated against Sail Armv9.4-A, Unicorn, and LLVM. On x86-64, `machine-checked`'s `X86.Lift` (plus our 18-line `0xF0` `lockOk` extension for single-threaded enclave execution) checks ELF bytes against `Code.lean` in the kernel (`check_elf_input`), while its instruction-to-`Lprog` semantics are tested empirically rather than formally proved against Intel SDM / Sail x86-64.
- **Microarchitectural Scope:** `SiloAsm.Secrecy` checks, without a soundness proof, for architectural program-counter, memory-address, and stack-slot dependence on secrets. Silicon-level data-operand timing still relies on hardware DOIT (`IA32_UARCH_MISC_CTL.DOIT`, enabled by `silo-os` at boot; `PSTATE.DIT` still needed on iOS ARM64) and on the physical `tdx2` `dudect` suite.

### Limitations

- **The secrecy checker is unproved and unsound on known patterns ([winnow-lean#159](https://github.com/winnowwallet/winnow-lean/issues/159)).** It has no soundness theorem, and it reports clean on five small programs that branch on a secret: a load from an unknown address defaults to public, a narrow stack store clears the slot's taint, call returns are public, unrecognised pointer arithmetic is public, and untracked stores are dropped. Every `CLEAN` in this paper is a report of that checker. `secrecy-audit` exits `0` whatever it reports ([winnow-lean#166](https://github.com/winnowwallet/winnow-lean/issues/166)).
- **The Stage-2 theorems are about reconstructed Lean ([winnow-lean#163](https://github.com/winnowwallet/winnow-lean/issues/163)).** `lprog_lift_lib.py` writes the Lean definitions the theorems mention from the lifted code. The script is trusted; no theorem relates its output to the kernel-checked lift.
- **`Fe.mul` and the theorem counts ([winnow-lean#164](https://github.com/winnowwallet/winnow-lean/issues/164)).** The only Stage-2 `Fe.mul` theorem is `feMulMaskO3P1_eq` (Pass 1, `-O3`); Passes 2 and 3 have none. The Stage-1 `*_c_fixedpoint` theorems are `rfl` between reconstructed passes. The counts 20 and 55 are counts of theorem declarations in two files, including those; they are not 75 independent equivalence results.
- **Timing data ([winnow-lean#165](https://github.com/winnowwallet/winnow-lean/issues/165)).** The `tdx2` numbers were measured on one machine. `roundtrip/tdx2_results.md` and `.json` hold per-configuration summaries; the raw measurements and the binaries measured are not in the repository.
- **Not buildable from a clone ([winnow-lean#167](https://github.com/winnowwallet/winnow-lean/issues/167)).** Building `X64/` and checking the lift certificates needs ELF files that are gitignored (`obj/`, `*.elf`) and a checkout of Silo, which is private. No CI builds this branch.
- **Lock-prefix census ([winnow-lean#168](https://github.com/winnowwallet/winnow-lean/issues/168)).** The drop in decode aborts from 9,735 to 337 reproduces (commands in [winnow-lean#168](https://github.com/winnowwallet/winnow-lean/issues/168)), but the census files are in no repository (`census/` is gitignored), and the `lock`-prefix patch to `machine-checked` has no tests.

### Reproducing the Results

These steps need the gitignored ELFs, Silo and the other checkouts named in [`README.md`](./README.md); they do not run from a clone of this repository alone.

From [`LeanAsm/`](./):

```sh
# 1. Reproduce Silo's CI-attested enclave bzImage and lift x86-64 SecpCt (98.6% sym / 100.0% int)
EXPECT_BZIMAGE_SHA256=9f5b2c23382b54065eafef2177b7a988b8e79185b226314cb9cafb965a26fc0a scripts/silo-image --check
scripts/lift-silo-x64

# 2. Run Stage-1 (Lean -> C -> Lean) and Stage-2 (Lean -> C -> x86-64 ELF -> Lprog -> Lean) round-trips
python3 scripts/roundtrip_c.py
python3 scripts/roundtrip_x64.py
python3 scripts/verify_hardened.py

# 3. Check the kernel proofs and build the binary secrecy-audit CLI (zero sorry)
(cd X64 && lake build && .lake/build/bin/secrecy-audit ../obj/silo-x64/secpct-int.lprog --depth 8)
```
