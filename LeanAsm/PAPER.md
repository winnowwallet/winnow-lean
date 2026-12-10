# Iterative Source–Binary Round-Trip Dynamics, Binary-Level Secrecy Verification, and Compiler Hardening for Verified Lean 4 Cryptography

## Abstract

Cryptographic implementations proved functionally correct in interactive theorem provers remain vulnerable to side-channel and memory-lifecycle hazards introduced below the source language by reference-counting lowering, intermediate-representation join points, register allocation, and C/LLVM optimizations. We investigate this compilation gap on `SecpCt`, a pure Lean 4 constant-time `secp256k1` library deployed in an iOS wallet (ARM64) and an attested AWS Nitro Enclave co-signer (`Silo`, x86-64).

First, we extend the `machine-checked` x86-64 binary lifter with `lock`-prefix (`0xF0`) atomic read-modify-write decoding, reducing whole-enclave decode aborts across 6,873 functions from **9,735 to 337** and raising `SecpCt` full-function lift coverage from **58/99 (87.1% bytes) to 93/99 (98.6% bytes)** on the CI-attested enclave image (and **99/99, 100.0% of 57,467 bytes** with vectorization disabled). On the lifted `Lprog` intermediate form, we build a computable abstract-interpretation secrecy and stack-residue checker (`SiloAsm.Secrecy`, `secrecy-audit`) backed by **10 kernel-checked theorems**, verifying all **27/27** constant-time field, scalar, and point entrypoints free of secret-dependent branches and memory addresses while uncovering **2 to 32 words** of unwiped x86-64 stack-spill residue across reference-counted allocation paths.

Second, inspired by iterative back-translation ("Google Translate" round-tripping), we feed `SecpCt` primitives repeatedly through `Lean -> C -> Lean` (4 passes) and `Lean -> C -> x86-64 ELF -> Lprog -> Lean` (80 compiled binary configurations across 3 reconstruction strategies and `-O3`/`-O2`/`-O0`). Rather than uniform convergence or random drift, multi-pass compilation partitions cleanly into **five dynamical regimes**: (1) branchless fixed points (`cmov` eliminated in favor of algebraic masking), (2) period-2 register-allocation limit cycles, (3) **compiler-induced secret-branching fixed points** where lifting `cmov` to structured `if-then-else` narrows semantic mask domains and causes LCNF join-point lowering to defeat LLVM `-O3` if-conversion, (4) linear `-O0` stack-spill drift (`+70` instructions/pass), and (5) $2^k$ branch explosion (`jcc: 3 -> 7 -> 15 -> 31`) and `1,152x` `Nat` bignum collapse. We prove **20 Stage-1** and **55 Stage-2 equivalence theorems** in Lean 4's kernel (`0` `sorry`), scaling `bv_decide` to 1,027-instruction `-O3` 256-bit field multiplication via an automatic 17-cut modular DAG decomposition.

Third, we validate all 28 compiled binary suites on physical Intel Xeon Gold 6526Y (Emerald Rapids) silicon (`20,800,000 / 20,800,000` bit-exact outputs across exclusive `m_rc = 1` and shared `m_rc = 2` paths; `132 / 132` `dudect` passes with $\max |t| \le 2.79 < 4.5$; `36 / 36` hardware-confirmed leaks at $|t| = 21.47\text{--}477.99$ on `ite-u64`). Finally, drawing on a full architectural review of Bitcoin Core's `libsecp256k1` and Lean 4's `@* T` uniqueness checker (`uniqueness-v2`), we verify a `-O3` x86-64 hardened prototype in Lean's kernel (`SiloAsm.HardenedProofs`: zero timing leaks, zero stack spills, and DSE-proof zeroization) and specify an orthogonal `@[secret]` compiler extension ([`SECRET_RFC.md`](./SECRET_RFC.md)) for upstream integration.

---

## 1. Introduction

Interactive theorem provers such as Lean 4 make it practical to write pure, executable cryptographic libraries and prove their algebraic specifications inside a small kernel. In `Winnow`, the `SecpCt` `secp256k1` module defines 256-bit field arithmetic ($\mathbb{F}_p$, $p = 2^{256} - 2^{32} - 977$), scalar arithmetic ($\mathbb{Z}_n$), Jacobian group operations, and BIP340 Schnorr / RFC 6979 ECDSA signing in pure Lean 4, backed by **605 source theorems** checked under Lean's standard axioms (`[propext, Classical.choice, Quot.sound]`).

Yet a theorem about pure Lean expressions says nothing directly about the machine instructions executed by a CPU. Between a Lean 4 definition and silicon sit two aggressive optimizing compilers and a reference-counted runtime:

1. **Lean 4's LCNF compiler (`ToLCNF -> Mono -> Impure -> EmitC`):** lowers functional code through join-point discovery (`findJoinPoints`), case splitting (`Simp/JpCases`), destructive reset/reuse insertion (`ResetReuse`, `ExpandResetReuse`), borrow inference (`InferBorrow`), and explicit reference counting (`ExplicitRC`). Even branchless bitwise arithmetic over a 4-limb `Fe` structure acquires reference-count exclusivity checks (`!lean_is_exclusive(b)`), conditional heap allocation calls (`lean_alloc_ctor`), and atomic decrements (`lock subl` / `lock decl`).
2. **Clang/LLVM (`-O2` / `-O3`):** lowers emitted C to AArch64 or System V x86-64 machine code, applying instruction combining, `cmov`/`csel` conversion, SLP/SSE auto-vectorization, dead-store elimination (DSE), and Chaitin–Briggs / greedy register allocation across function calls.

### Contributions

1. **Production Binary Lifting & Enclave Reproducibility (Section 2):** We audit both the iOS ARM64 build and the CI-attested x86-64 AWS Nitro Enclave image (`silo-signer.bzImage`), diagnosing an missing-`-DNDEBUG` 2x code bloat on iOS and a build-home-path measurement hazard (`CI_HOME`) in enclave attestation. By adding `0xF0` `lock`-prefix decoding to `machine-checked`, we lift **98.6%** of attested `SecpCt` bytes and **100.0%** of integer-only `SecpCt` bytes.
2. **Kernel-Checked Binary Secrecy & Stack-Residue Analysis (Section 3):** We implement a computable two-point taint and stack-slot abstract interpreter over lifted x86-64 `Lprog` (`SiloAsm.Secrecy`) with 10 soundness/certificate theorems (`SiloAsm.SecrecyProofs`), confirming branch/address constant-timeness across all 27 `[ct]` `SecpCt` functions while pinpointing x86-64 stack-spill residue (`2..32` secret 64-bit words).
3. **Multi-Pass Round-Trip Dynamics & Modular Equivalence Proofs (Section 4):** By iterating `Lean -> C -> Lean` and `Lean -> C -> x86-64 ELF -> Lprog -> Lean` over multiple passes, we classify five dynamical regimes of decompilation-recompilation feedback, prove **75 kernel equivalence theorems** (`20` Stage-1 + `55` Stage-2), and introduce a 17-cut modular DAG proof method for 1,027-instruction `-O3` 256-bit schoolbook multiplication.
4. **Emerald Rapids Silicon Timing Suite (Section 5):** Across 28 hardware binaries (`20.8M` differential checks + `dudect` Welch *t*-tests on pinned Intel Xeon Gold 6526Y silicon), we confirm every formal `CLEAN` and `LEAK` prediction, resolve a $2^{-224}$ canonicalization sampling trap, and measure `0.0` TSC-tick overhead for integer-only field arithmetic.
5. **`libsecp256k1` Comparison, Hardened Kernel Proofs, and `@[secret]` Compiler RFC (Sections 6–7):** Comparing `SecpCt` against Bitcoin Core's `libsecp256k1` across 10 defense mechanisms, we verify a zero-spill, barrier-protected, DSE-immune x86-64 prototype (`SiloAsm.HardenedProofs`) and design an orthogonal `@[secret]` compiler pass family layered cleanly beside `uniqueness-v2` (`@* T`).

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

Adding minimal `0xF0` `lock`-prefix validation (`lockOk` on memory-destination ALU/unary/`bit`/`xchg` operations under single-threaded `Lprog` semantics) to `MachineChecked/X86/Lift/Instr.lean` transformed coverage across the entire 6,873-function enclave kernel:

| Binary Target | Functions Read Whole | Instructions Read | Unread `SecpCt` Bytes | Whole-Image `abort`s | Remaining Blockers |
|---|---:|---:|---:|---:|---|
| Attested `sym` (before `0xF0`) | 58 / 99 (58.6%) | ~13,950 | 7,412 / 57,456 (12.9%) | 9,735 | 35 `lock`, 6 SSE |
| **Attested `sym` (after `0xF0`)** | **93 / 99 (93.9%)** | **15,695** | **794 / 57,456 (1.4%)** | **337** | **6 SSE functions only** |
| **Integer-only `int` (after `0xF0`)** | **99 / 99 (100.0%)** | **15,920** | **0 / 57,467 (0.0%)** | — | **None (0 unread bytes)** |

The remaining 1.4% gap on `sym` consists solely of 6 functions where LLVM `-O3` SLP-vectorizes adjacent 64-bit limb masks or zero-tests into 128-bit `%xmm` operations (`Fe.ofWord`: `xorps`; `Fe.isZero`, `Fe.choose`, `Sc.isZero`, `Sc.neg`, `Sc.negIf`: `movdqu`/`pand`/`por`/`pshufd`). Compiling `SecpCt` with `-mno-implicit-float -fno-vectorize -fno-slp-vectorize` (`int`) eliminates all 68 vector instructions and lifts **99/99 functions (100.0%, 0 unread bytes)**.

For `Fe.add` (`430` bytes at `0x10149b0`) and `Fe.sub` in the attested image, [`X64/SiloAsm/FeAddMatch.lean`](./X64/SiloAsm/FeAddMatch.lean) and [`X64/SiloAsm/FeSubMatch.lean`](./X64/SiloAsm/FeSubMatch.lean) prove whole-function memory-and-register correctness (`feadd_unique`, `fesub_unique`) from prologue entry through loads, 256-bit modular arithmetic, in-place object stores, callee-saved restoration, and `ret`.

---

## 3. Computable Binary-Level Secrecy & Stack-Residue Verification

Proving input–output equivalence (`feadd_unique`) does not by itself prove absence of timing channels or secret memory residue. In [`X64/SiloAsm/Secrecy.lean`](./X64/SiloAsm/Secrecy.lean) and [`X64/SecrecyMain.lean`](./X64/SecrecyMain.lean) (`secrecy-audit`), we construct a computable abstract interpreter directly over lifted x86-64 `Lprog` programs.

### 3.1 Two-Point Secrecy Domain and Heap/Stack Transfer Semantics

Our abstract state tracks a 5-element domain `ValClass`:

$$\mathcal{V} = \{\mathsf{pub}, \; \mathsf{sec}, \; \mathsf{rspOff}(\delta : \text{Int}), \; \mathsf{objPtr}(\sigma : \text{ObjShape}), \; \mathsf{unknown}\}$$

over all architectural GPRs, EFLAGS (`cf, zf, sf, ovf, pf`), temporary micro-registers (`t0..t5`), and `rsp`-relative stack frame offsets `stack : List (Int × ValClass)`:

- **Pointer vs. payload separation:** An object pointer `.objPtr shape` (`Fe`, `Sc`, `Gej`, `Aff`, `Bytes`, `PairFeSc`) has a **public** header at byte offset `0` (`m_rc`, `m_tag`, `m_other`) and **secret** scalar limbs at payload offsets `≥ 8` (or recursive sub-objects for `Bytes` / `PairFeSc`). Thus Lean's reference-count branches (`cmp $1, (%rsi); je ...`) evaluate on `.pub` headers without false positives, whereas any branch or memory address depending on limb bytes `8(%rsi)..32(%rsi)` is flagged immediately.
- **Worklist fixed-point & interprocedural summaries:** `analyzeWithEnv` iterates basic-block states across `Lgoto` and `Lcond` edges to fixed point, checking at every instruction:
  1. `Lcond c _`: operand taint of `c` must not be `.sec` (no secret branch);
  2. `Op.load` / `Op.store`: effective address taint must not be `.sec` (no secret memory index/lookup);
  3. `Lcall`: records every stack slot holding `.sec` across external calls (`liveSecretSlotsAtCall`), models `lean_alloc_*` / `lean_dec_ref_cold` as returning fresh pointers and clobbering caller-saved registers, and recursively audits `SecpCt` callees up to `--depth 8`;
  4. `Lret`: records every local stack slot below entry `%rsp` still holding `.sec` upon function exit (`unwipedSecretSlotsAtRet`).

### 3.2 Kernel Theorems and Whole-Library `SecpCt` Audit (`99` Functions)

In [`X64/SiloAsm/SecrecyProofs.lean`](./X64/SiloAsm/SecrecyProofs.lean), we prove **10 theorems** under strictly `[propext, Classical.choice, Quot.sound]` (`0` `sorry`, `0` `bv_decide`):

- `evalExpr_pub_eq` & `evalCond_pub_eq` (**2-safety non-interference**): for any concrete machine states $s_1, s_2$ agreeing on non-`.sec` registers, every expression `e` with `classifyExpr st e ≠ .sec` evaluates identically (`evalExpr s₁ e = evalExpr s₂ e`), and every condition `c` with `condIsSecret st c = false` takes the identical branch (`evalCond s₁ c = evalCond s₂ c`).
- `feadd_is_timing_clean`, `fesub_is_timing_clean`: kernel-evaluated (`decide +kernel`) timing cleanliness of the attested `FeAdd` and `FeSub` lifts.
- `feadd_spills_two_secret_words`, `fesub_spills_two_secret_words`: formal binary certificates that on the shared allocation path (`m_rc > 1`), both functions spill **2 secret 64-bit limb words** at stack offsets `[-64, -56]` across `lean_alloc_small_object_core` and return without zeroing them.

Running `secrecy-audit obj/silo-x64/secpct-int.lprog --depth 8` across the full `SecpCt` library yields:

- **27 / 27 `[ct]` cryptographic functions (`Fe.*`, `Sc.*`, `Gej.*`, `Point.mul`, `Point.mulG`, `ecdh`, `signSchnorr`, `signEcdsa`, `rfc6979`):** **`CLEAN`** (`0` secret branches, `0` secret memory addresses, `0` unverified calls).
- **3 / 3 `[control]` functions (`Fe.same`, `Sc.same`, `checkSignaturePub`):** **`LEAK`** (`Fe.same` and `Sc.same` flagged at 3 short-circuit `jne` branches each).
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

Once `Lean_0` helper calls inline into flat `UInt64` SSA (`Lean_1`), Lean 4's LCNF pipeline is **strictly idempotent** (`Lean_1 = Lean_2 = Lean_3` syntactically!). One subtle ABI trap had to be solved to prevent divergence on `Fe.same`: Lean erases `Bool` to `uint8_t` in C; lifting `uint8_t` back as `UInt8` rather than `Bool` causes LCNF to inject redundant `lean_uint8_dec_eq` join points (`43 -> 137` C lines, `3 -> 8` data `if`s). [`X64/SiloAsm/RoundTripCMatch.lean`](./X64/SiloAsm/RoundTripCMatch.lean) proves **20 theorems** (functional equivalence of Pass 1..3 against `SecpCt` for all five functions, including `Fe.mul`, plus syntactic `rfl` fixed-point theorems `feMul_p1_eq_p2`, `feMul_p2_eq_p3`) under `[propext, Classical.choice, Quot.sound]`.

### 4.2 Stage 2: Full x86-64 Binary Round-Tripping and the Five Dynamical Regimes

In [`scripts/roundtrip_x64.py`](./scripts/roundtrip_x64.py), each pass compiles Lean to C, compiles C to a static Linux x86-64 ELF via Clang 23.1.0 (`-O3`, `-O2`, `-O0`), lifts the ELF to `Lprog` via `machine-checked`, reconstructs pure Lean from the `m_rc = 1` register/memory execution graph (`lprog_lift_lib.py`), and feeds that Lean back into the next pass (`80` binary records in [`roundtrip/x64/summary.md`](./roundtrip/x64/summary.md)). Comparing three reconstruction idioms (`mask-u64`, `ite-u64`, and `naive-bitvec`) reveals **five distinct dynamical regimes**:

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

- On all valid boolean masks $m \in \{0, \text{0xffffffffffffffff}\}$, `feChooseIte` agrees bit-for-bit with `SecpCt.Fe.choose` (proved in `feChooseIteO3P1_eq` .. `P3_eq`).
- On mixed bit-masks such as `m = 1`, `SecpCt.Fe.choose` selects only bit 0 while `feChooseIte` selects *all 64 bits* of `a`! Thus compiler `if`-conversion/branch synthesis **strictly narrows the semantic domain** from $\forall m : \text{UInt64}$ to the two-element invariant $\{0, 2^{64}-1\}$.

### 4.3 Scaling Kernel Equivalence Proofs to 1,027-Instruction `-O3` `Fe.mul` (`55` Theorems)

In [`X64/SiloAsm/RoundTripX64Match.lean`](./X64/SiloAsm/RoundTripX64Match.lean), we prove **55 equivalence theorems** covering every reconstructed Stage-2 function across Passes 1..3 (`0` `sorryAx`, built cleanly via `lake build SiloAsm.RoundTripX64Match`).

While 256-bit `Fe.add`, `Fe.sub`, `Fe.choose`, and even 31-branch `feSameMaskO0P3_eq` discharge directly via `bv_decide`, monolithic bit-blasting of 1,027-instruction `-O3` `Fe.mul` (`feMulMaskO3P1`..`P3`, containing 64 nonlinear 32×32 multipliers lowered into 16 x86-64 `mulq` 64×64→128 `rtMulh64` calls plus carry chains and $2^{256} \equiv 2^{32} + 977$ reduction) timed out in CaDiCaL. Even `u64_mul_comm : a * b = b * a` times out under monolithic 64-bit SAT bit-blasting!

We solved this cleanly and automatically (`emit_femul_modular_proof` in `roundtrip_x64.py`):

1. **Algebraic multiplier framing:** We prove `u64_mul_comm` algebraically via `BitVec.mul_comm` and `mul32_bound` via `Nat.mul_le_mul` + `omega` (0 SAT calls).
2. **Automatic 17-cut SSA DAG slicing:** The emitter partitions the lifted 750-`let` `Fe.mul` SSA graph at its 16 hardware `rtMulh64` (`mulq`) boundaries into 16 small `feMulStep_{i}{j}` sub-DAGs (each proving that one x86-64 64×64→128 `mulq` equals `SecpCt.mulWide`'s four 32×32 half-products in `< 0.5s` via `bv_decide`) plus one 512→256 Solinas reduction lemma (`feMulRed_eq`, `< 1.5s`), and composes all 17 cuts by `rw` + `rfl` to prove `feMulMaskO3P1_eq`, `feMulMaskO3P2_eq`, and `feMulMaskO3P3_eq` over all $(2^{256})^2$ field element pairs!
---

## 5. Hardware Differential & `dudect` Timing Validation on Intel Emerald Rapids

Formal `Lprog` non-interference proves that no lifted branch condition or memory address depends on secret inputs, and kernel equivalence proves algebraic fidelity. To test whether microarchitectural artifacts, reference-count paths, or compiler lowering discrepancies surface on physical server silicon, we executed a 28-binary native hardware validation suite ([`roundtrip/tdx2_dudect.c`](./roundtrip/tdx2_dudect.c), [`roundtrip/tdx2_results.md`](./roundtrip/tdx2_results.md)) on a dual-socket **Intel Xeon Gold 6526Y (Emerald Rapids)** host (`tdx2`, Linux 7.0, pinned via `sched_setaffinity` to isolated physical core `CPU 21` with idle SMT sibling `CPU 53`, serialized `lfence; rdtsc` invariant `2.80 GHz` TSC, calibrated empty-pair overhead = `26` TSC ticks).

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
3. **Zero performance penalty for integer-only codegen — and a 6–10% `mulq` speedup:** Disabling SSE/SLP vectorization adds **`0.0` TSC ticks** to `Fe.add` (`18.3` vs. `18.3`), `Fe.sub` (`12.0` vs. `12.0`), and `Fe.mul` (`156.0` vs. `152.8`), while shrinking `Fe.choose`'s `rc=2` stack spills from 64 bytes (`%xmm1..%xmm4`) to 24 bytes (`3` GPRs). Moreover, `Stage 2` `mask-u64 (-O3)` `Fe.mul` (`141.0` ticks) runs **6–10% faster** than `Pass 0` (`156.0` ticks) because lifted hardware 64×64→128 `mulq` (`rtMulh64`) avoids re-splitting 64-bit limbs into four 32-bit half-products (`SecpCt.mulWide`).

---

## 6. Comparative Review of Bitcoin Core's `libsecp256k1` and Kernel-Verified Hardening

To benchmark our findings against battle-tested C cryptographic engineering, we reviewed `bitcoin-core/secp256k1` across ten defensive mechanisms and adapted its core binary-hardening idioms to Lean 4's reference-counted runtime.

### 6.1 Architectural Comparison (`libsecp256k1` vs. `Winnow/SecpCt`)

| Defense Mechanism | `bitcoin-core/secp256k1` | `Winnow/SecpCt` (Baseline) | Hardened Prototype & `@[secret]` Design |
|---|---|---|---|
| **Mask value barriers** | `secp256k1_int_cmov`: `VG_UNDEF` / volatile-asm barrier stops LLVM branch synthesis | Pure `UInt64` `(0 : UInt64) - bit` (LLVM converts to `cmovns` / SSE) | `CT.barrier64` (`rfl` in kernel, `asm volatile("" : "+r"(x))` in C): `0` `jcc`, `0` `cmov` |
| **Constant-time equality** | Branchless XOR/OR limb accumulation | `Fe.same` / `Sc.same` use short-circuit `&&` (`3` `jne`, `\|t\| = 160` LEAK) | `feCtEq`: XOR/OR + `CT.barrier64` (`0` `jcc`, `CLEAN`, proved `= Fe.same`) |
| **Memory model & spills** | Caller-allocated stack structs; 0 heap allocs in field/group ops | Refcounted 40B heap `Fe`; late `lean_alloc_ctor` spills 2–32 secret words on x86-64 | `@*` elides slow-path alloc; alloc-before-load eliminates call spills (`0` words) |
| **Secret zeroization** | `secp256k1_memczero` / explicit volatile wipe of stack nonces & keys before return | `lean_free_small_object` returns unwiped secret limbs to `mimalloc` freelist | `lean_memzero_explicit` before free + `zero_call_used_regs("used")` + stack scrub |
| **Scalar multiplication** | Fixed-window constant-time Strauss/Pippenger + **`secp256k1_ecmult_gen` blinding** ($kG = (k-b)G + bG$) | Constant-time 4-bit masked table scan (`16` entries scanned branchlessly); no projective/scalar blinding | Constant-time table scan + `@*` mutable blinding context roadmap |
| **Verification tests** | `ctime_tests.c` (Valgrind Memcheck undefined-bit taint) + exhaustive subgroup tests | **605 Lean kernel theorems** + binary `machine-checked` lift + `secrecy-audit` + `tdx2` `dudect` | Kernel functional + binary secrecy + DSE proofs + silicon `dudect` |

### 6.2 Kernel-Verified `-O3` x86-64 Hardening Prototype (`SiloAsm.HardenedProofs`)

In [`scripts/verify_hardened.py`](./scripts/verify_hardened.py) and [`X64/SiloAsm/HardenedProofs.lean`](./X64/SiloAsm/HardenedProofs.lean), we compiled three hardened adaptations with Clang 23.1.0 `-O3` to x86-64 ELF, lifted the resulting binaries back into Lean via `machine-checked`, and proved six theorems in Lean's kernel:

1. **Barrier-protected constant-time equality (`HardenedFeCtEq`):**
   - `hardened_fecteq_clean_and_zero_spill`: `checkFundef` certifies `isTimingClean = true`, `liveSecretSlotsAtCall = []`, and `unwipedSecretSlotsAtRet = []`, with all caller-saved registers cleared before `ret`.
   - `lifted_fecteq_iff_same`: `∀ a b : SecpCt.Fe, liftedFeCtEq a b = SecpCt.Fe.same a b` (replacing `Fe.same`'s 3 `jne` leaks with straight-line `xorq`/`orq` + barrier).
2. **Zero-spill `Fe.add` via alloc-before-load + `zero_call_used_regs("used")` (`HardenedFeAdd`):**
   - Hoisting `v_excl = lean_is_exclusive(b)` and `lean_alloc_ctor(0, 0, 32)` *ahead* of the 8 `lean_ctor_get_uint64` limb loads (and running `if (!v_excl) lean_dec_ref(b)` *after* storing the output limbs) ensures zero external calls occur while any secret limb is live in a register, eliminating the `[-64, -56]` stack spills completely (`liveSecretSlotsAtCall = []`, `unwipedSecretSlotsAtRet = []`) while proving `lifted_feadd_zerospill_eq : ∀ a b, liftedFeAddZeroSpill a b = SecpCt.Fe.add a b`.
3. **DSE-resistant heap zeroization vs. Clang `-O3` Dead Store Elimination (`HardenedFeWipe` vs. `HardenedFeWipeDse`):**
   - `hardened_fewipe_retains_stores`: with `__builtin_memset(payload, 0, 32)` followed by `__asm__ __volatile__("" : : "r"(payload) : "memory")` prior to ISO C `free(o)` (`49` ELF bytes), the lifted `-O3` x86-64 binary retains all **4 $\times$ 64-bit zeroing `movq $0, offset(%rdi)` stores** (`countZeroStores fd ≥ 4`).
   - `naive_fewipe_dse_eliminated`: omitting the inline-asm memory barrier before `free(o)` (`13` ELF bytes, matching Lean's non-`LEAN_MIMALLOC` libc deallocation path and LTO-visible allocators) causes Clang `-O3` DSE to **delete all four 64-bit zeroing stores** (`countZeroStores fd = 0`), leaving all 32 secret bytes intact on the allocator freelist!

---

## 7. Upstream Compiler Implementation: `@[secret]` Layered on `@*` Uniqueness (`secret-v1`)

Rather than maintaining fragile post-hoc C regex patches — or supporting reference-counted (`m_rc > 1`) secret heap objects where an unintended alias silently defers `lean_dec_ref` zeroization and triggers cold-path `lean_alloc_ctor` stack spills — [`SECRET_RFC.md`](./SECRET_RFC.md) integrates `@[secret]` directly on top of `uniqueness-v2` (`@* T`):

1. **One-way layering of `@[secret]` on `@*` (`uniqueness-v2`):** `@* T` alone remains pure, zero-overhead aliasing (`m_rc == 1`) for zero-copy arrays and DMA `Region`s, while **`@[secret]` requires and uses `@*` unique ownership (`m_rc == 1`) + `@&` lending (`keepsNothing`)** rather than supporting reference-counted (`m_rc > 1`) secret sharing. Because `Uniqueness/Check.lean` proves `m_rc == 1` on every owned `@[secret]` value (`0` `inc` ever emitted), every drop unconditionally runs `lean_wipe_free_ctor` (`memzero_explicit` + `lean_free_small_object` with zero `lean_dec_ref` / `lock subl` checks or deferred frees), and `ExpandResetReuse` elides `isShared` and slow-path allocation completely.
2. **Zero kernel footprint via side-tables:** Mirroring `uniqueSigExt`, `@[secret]` type layouts (`secretTypeExt`) and `@pub T` parameter exemptions (`secretSigExt`) erase before kernel type-checking. All existing `SecpCt` theorems continue to type-check without modification, and unannotated modules compile to byte-identical C.
3. **Fail-closed LCNF `.mono` taint checker (`LCNF/Secret/Check.lean`):** Running immediately after `saveMono` beside `Uniqueness/Check.lean`, all parameters of a `@[secret]` function default to $\mathsf{Sec}$ (catching raw `UInt64` masks like `Fe.choose`), while literals, `SecretBuffer.size`, `@pub T` parameters, and explicit `declassify% "reason" e` markers evaluate as $\mathsf{Pub}$. Multi-arm `cases` branches, `div`/`mod`, `Nat` bignum ops, secret shift counts, secret array indexing, and unchecked calls on $\mathsf{Sec}$ values fail compilation with source positions.
4. **Impure & `EmitC` three-layer lowering:**
   - `ExplicitRC` / `ExpandResetReuse` / `EmitC` lower every `dec` and `del` on owned `@[secret]` fixed-layout constructors unconditionally to compile-time-sized `lean_wipe_free_ctor`, elide `isShared` on `@*` in-place updates, and hoist fresh scalar-only `lean_alloc_ctor` calls ahead of scalar `sproj` loads;
   - Variable-length secrets use a fixed-capacity `SecretBuffer` (forbidding silent reallocating `ByteArray.push`);
   - `EmitC` emits per-function `__attribute__((zero_call_used_regs("used"), target("no-sse,no-mmx")))` on x86-64 and `target("+nofp+nosimd")` on ARM64 (verified on Lean's bundled Clang 23.1.0), eliminating the 6-function SSE lifter gap *per function* without global compiler flags, plus outer-wrapper `lean_scrub_stack` frame wiping on high-register-pressure kernels (`Fe.mul`).

### 7.1 Worked Source, Theorem, and Diagnostic Examples (`stage1`)

On branch `secret-v1` (`8,655/8,655` targets built with `0` warnings; `1,371/1,371` unannotated `Init`/`Std`/`Lake` C modules byte-identical to `stage0`), `@&` lending allows multi-use reads (`feSqr`) with zero reference-count traffic while kernel types remain plain:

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

Compiling `stage1`'s emitted C with plain `clang -O3` (zero CLI vector-disable flags) produces **0 `lean_is_exclusive` calls**, **0 SSE/XMM instructions**, **0 `lock` instructions**, and **0 stack spills** (`100% CLEAN` under `secrecy-audit --depth 8`):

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
    callq   mi_free@PLT                 # unconditional free: m_rc == 1 proved statically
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
3. **Clean manifest handoff (`--secret-manifest` / `.note.lean.secret`).** The compiler exports a compact per-module JSON manifest (or non-allocated ELF/Mach-O note section) listing every `@[secret]` C symbol (`l_feAddInPlace`, `l_feMulScrub___secret_body`), its `@pub` parameter bitmask, and its `@[secret]` object layouts. The standalone `LeanNative` binary measurement tool ingests the final compiled binary + manifest in CI to:
   - gate release builds on `0` `lean_notify_assert` sites, `0` unexpected SIMD/division instructions, `0` secret branches/addresses, `0` unwiped stack spills, and `≥ N` retained zeroization stores;
   - track instruction/register/spill regressions across Xcode and LLVM upgrades; and
   - optionally emit lifted Lean models for kernel `bv_decide` equivalence and multi-pass round-trip stability checks.

---

## 8. Trusted Computing Base, Limitations, and Reproducibility

### Trusted Computing Base (TCB)

- **Lean 4 Kernel & `bv_decide`:** `SecpCt`'s 605 source theorems and `SiloAsm.SecrecyProofs`'s 10 non-interference/audit theorems use strictly `[propext, Classical.choice, Quot.sound]`. Bit-vector equivalence theorems (`FeAddMatch`, `FeSubMatch`, `RoundTripCMatch`, `RoundTripX64Match`, `HardenedProofs`) additionally use `Lean.ofReduceBool` / `Lean.ofReduceNat` via verified LRAT certificates (`bv_decide`).
- **ISA Decoders & Lifters:** On ARM64, `code-verification`'s model is validated against Sail Armv9.4-A, Unicorn, and LLVM. On x86-64, `machine-checked`'s `X86.Lift` (plus our 18-line `0xF0` `lockOk` extension for single-threaded enclave execution) checks ELF bytes against `Code.lean` in the kernel (`check_elf_input`), while its instruction-to-`Lprog` semantics are tested empirically rather than formally proved against Intel SDM / Sail x86-64.
- **Microarchitectural Scope:** `SiloAsm.Secrecy` proves architectural program-counter, memory-address, and stack-slot non-interference. Silicon-level data-operand timing still relies on hardware DOIT (`IA32_UARCH_MISC_CTL.DOIT`, enabled by `silo-os` at boot; `PSTATE.DIT` still needed on iOS ARM64) and on the physical `tdx2` `dudect` suite.

### Reproducing All Results

From [`LeanAsm/`](./):

```sh
# 1. Reproduce Silo's CI-attested enclave bzImage and lift x86-64 SecpCt (98.6% sym / 100.0% int)
EXPECT_BZIMAGE_SHA256=9f5b2c23382b54065eafef2177b7a988b8e79185b226314cb9cafb965a26fc0a scripts/silo-image --check
scripts/lift-silo-x64

# 2. Run Stage-1 (Lean -> C -> Lean) and Stage-2 (Lean -> C -> x86-64 ELF -> Lprog -> Lean) round-trips
python3 scripts/roundtrip_c.py
python3 scripts/roundtrip_x64.py
python3 scripts/verify_hardened.py

# 3. Check all kernel proofs and build the binary secrecy-audit CLI (zero sorry)
(cd X64 && lake build && .lake/build/bin/secrecy-audit ../obj/silo-x64/secpct-int.lprog --depth 8)
```
