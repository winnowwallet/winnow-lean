# SecpCt x86-64 ELF Hardening & `secret-v1` Migration Map

This document anchors the preparation of `Lean/SecpCt` for whole-call-graph x86-64 ELF verification (`lean-bincheck` + Sail-in-Lean + `secret-v1` + `dudect`), targeting **Silo's bare-metal x86-64 server/enclave co-signer** (`silo` on `silo-os`, replacing Valgrind `ct-check-min` with static binary verification plus silicon `dudect`).

ARM64 / iOS / Mach-O / `PSTATE.DIT` items are deferred and tracked in [Section 6](#6-deferred-todos-arm64--ios--mach-o--pstatedit).

---

## 1. Silo x86-64 Enclave Signing Call Graph & `CtCheck` Entrypoints

In `silo`, all secret-key operations enter `winnow`'s `SecpCt` through five entrypoints, which are also the exact targets exercised by `silo/CtCheck.lean:49-81` (`ct-check-min`):

| Silo caller (`silo/`) | `CtCheck.lean` line | `SecpCt` entrypoint (`Lean/SecpCt/`) | x86-64 ELF symbol (`lp_winnow_…`) | System V AMD64 secret arg regs |
| --- | --- | --- | --- | --- |
| `Signer/Wallet.lean:270` (`signInput` → `SecpCt.sign`) | `CtCheck.lean:61` | `Schnorr.lean:40` `SecpCt.signRaw` | `lp_winnow_SecpCt_signRaw` | `%rdi` (`secret`), `%rdx` (`aux`) |
| `Signer/Wallet.lean:316` (`signSegwitInput` → `SecpCt.Ecdsa.sign`) | `CtCheck.lean:66` | `Ecdsa.lean:42` `SecpCt.Ecdsa.signRaw` | `lp_winnow_SecpCt_Ecdsa_signRaw` | `%rdi` (`secret`), `%rdx` (`aux`) |
| `Signer/Key.lean:29` (`compressedKey` → `SecpCt.publicKey`) | `CtCheck.lean:58,76` | `Schnorr.lean:34` `SecpCt.publicRaw` | `lp_winnow_SecpCt_publicRaw` | `%rdi` (`secret`) |
| `Signer/Key.lean:46` (`Secret.child` → `SecpCt.addKeys`) | `CtCheck.lean:74` | `Schnorr.lean:54` `SecpCt.addRaw` | `lp_winnow_SecpCt_addRaw` | `%rdi` (`a`), `%rsi` (`b` hardened) |
| `Signer/Key.lean:42-45` (`Secret.child` hardened BIP-32) | `CtCheck.lean:71-73` | `Scalar.lean:125` `Sc.isBelowN` + `Winnow.hmacSha512` | `lp_winnow_SecpCt_Sc_isBelowN` | `%rdi` (`tweak` / `secret`) |

Hardware timing mode on x86-64 enclaves:
- `silo-os/boot/early.c:499-508` (`timing_init`) checks CPUID leaf 7 EDX bit 29 + `MSR_ARCH_CAPABILITIES` (`0x10a`) bit 12 (`DOITM`) and enables `MSR_UARCH_MISC_CTL` (`0x1b01`) bit 0 (`DOITM`) with readback before entering Lean `main`.

---

## 2. x86-64 ELF C Build Flags Audit

Reproducible audit command: [`scripts/audit-secpct-x86_64`](../scripts/audit-secpct-x86_64) (cross-compiles all 7 runtime `SecpCt` C modules with Lean's Clang 23.1.0 for `--target=x86_64-unknown-none-elf -ffreestanding -fno-stack-protector -fno-pic`, matching `silo-os/scripts/build-bare:156-158`).

### Measured Before/After Results (All 7 Runtime `SecpCt` Modules)

| Module | `-O2` (no `-DNDEBUG`) `lean_notify_assert` calls | `-O2 -DNDEBUG` (`silo-os/build-bare` today) `%xmm` insns | `-O3 -DNDEBUG` (plain Lake) `%xmm` insns | `-O3 -DNDEBUG -mno-implicit-float -fno-vectorize -fno-slp-vectorize` asserts | Hardened `%xmm` insns |
| --- | ---: | ---: | ---: | ---: | ---: |
| `SecpCt.Word` | 157 | 0 | 0 | **0** | **0** |
| `SecpCt.Field` | 598 | 60 | 92 | **0** | **0** |
| `SecpCt.Scalar` | 821 | 63 | 127 | **0** | **0** |
| `SecpCt.Point` | 176 | 0 | 0 | **0** | **0** |
| `SecpCt.Schnorr` | 144 | 0 | 0 | **0** | **0** |
| `SecpCt.Ecdsa` | 126 | 0 | 0 | **0** | **0** |
| `SecpCt.Keys` | 182 | 0 | 0 | **0** | **0** |
| **TOTAL** | **2,204** | **123** | **219** | **0** | **0** |

Key findings:
1. **`-DNDEBUG` is mandatory on every Lean-generated C compile.** Without `-DNDEBUG`, `lean/lean.h:57-77` disables `LEAN_ALWAYS_INLINE` and expands `assert(expr)` inside every `lean_ctor_get*` / `lean_alloc_*` / `lean_is_*` helper into `if (LEAN_UNLIKELY(!(expr))) lean_notify_assert(...)` — injecting **2,204** live `lean_notify_assert` call sites and conditional branches across x86-64 `SecpCt`.
2. **`-mno-implicit-float -fno-vectorize -fno-slp-vectorize` eliminates 100% of SIMD/XMM emissions.** Without them, Clang SLP-vectorizes `Fe`/`Sc` limb operations into SSE2 `movdqu`, `por`, `pxor`, `pcmpeqd`, `movmskps`, `xorps`, `movups` (**123** `%xmm` instructions at `-O2`, **219** at `-O3`; the baseline bare-metal `silo-signer.elf` binary ships **94** live `%xmm` instructions inside its `SecpCt` symbols). These fall outside the scalar x86-64 DOIT decoder subset.
3. **Applied in `winnow-lean`:** `Lean/lakefile.toml:13-17` now sets `moreLeancArgs = ["-DNDEBUG", "-mno-implicit-float", "-fno-vectorize", "-fno-slp-vectorize"]` on `[[lean_lib]] name = "SecpCt"`.
4. **Follow-up patch for `silo-os` (not modified here):** add `-mno-implicit-float -fno-vectorize -fno-slp-vectorize` to `silo-os/scripts/build-bare:156-158` when cross-compiling Lean C objects for x86-64 bare metal.

---

## 3. Branchless `Fe.ctEq` / `Sc.ctEq` vs Variable-Time `Fe.sameVar` / `Sc.sameVar`

The original `Fe.same` / `Sc.same` (`a.a0 == b.a0 && a.a1 == b.a1 && a.a2 == b.a2 && a.a3 == b.a3`) compiled to 3 short-circuit `jne` branches (`|t| = 160.02` in `dudect`).

Changes landed on `feat/secpct-ndebug-dit-cteq`:
- Added branchless `SecpCt.Fe.ctEq` (`Lean/SecpCt/Field.lean:110-111`) and `SecpCt.Sc.ctEq` (`Lean/SecpCt/Scalar.lean:58-59`), returning `UInt64` (`1` iff equal, `0` otherwise) via `nonzero ((a.a0 ^^^ b.a0) ||| (a.a1 ^^^ b.a1) ||| (a.a2 ^^^ b.a2) ||| (a.a3 ^^^ b.a3)) ^^^ 1`.
- Renamed the public-only short-circuiting comparators to `Fe.sameVar` (`Lean/SecpCt/Field.lean:144`) and `Sc.sameVar` (`Lean/SecpCt/Scalar.lean:164`) and updated all public-path callers (`Field.lean`, `Keys.lean`, `Ecdsa.lean`) and proof modules (`KeySpecs.lean`, `CompleteProofs.lean`).
- Added kernel-checked equivalence proofs (`0` `sorry`, standard `[propext, Classical.choice, Quot.sound]` axioms only, enforced by `Lean/SecpCt/Gate.lean` `#assert_axioms` and `#assert_all_axioms SecpCt`, 714 theorems total):
  - `SecpCt.Fe.ctEq_spec`, `SecpCt.Fe.ctEq_eq_one_iff`, `SecpCt.Fe.ctEq_eq_sameVar` (`Lean/SecpCt/Proofs.lean:708-740`)
  - `SecpCt.Sc.ctEq_spec`, `SecpCt.Sc.ctEq_eq_one_iff`, `SecpCt.Sc.ctEq_eq_sameVar` (`Lean/SecpCt/ScalarProofs.lean:161-193`)

Verified x86-64 ELF disassembly (`-O3 -DNDEBUG -mno-implicit-float -fno-vectorize -fno-slp-vectorize`):

| Symbol | Insns | Cond. branches (`jcc`) | `%xmm` | `%rsp` spills | Calls |
| --- | ---: | ---: | ---: | ---: | ---: |
| `lp_winnow_SecpCt_Fe_ctEq` | 18 | **0** | **0** | **0** | **0** |
| `lp_winnow_SecpCt_Sc_ctEq` | 18 | **0** | **0** | **0** | **0** |
| `lp_winnow_SecpCt_Fe_sameVar` *(public-only negative control)* | 21 | 3 (`jne`) | 0 | 0 | 0 |
| `lp_winnow_SecpCt_Sc_sameVar` *(public-only negative control)* | 21 | 3 (`jne`) | 0 | 0 | 0 |

Both `Fe.ctEq` and `Sc.ctEq` lower to an identical 17-instruction straight-line scalar function (2-instruction frame prologue, 13-instruction `movq`/`xorq`/`orq`/`xorl`/`sete %al` body, 2-instruction `popq`/`retq` epilogue, plus 1 trailing alignment `nopw` for 18 disassembly lines total).

---

## 4. Line-Numbered Hazard Map Blocking Whole-Call-Graph Lifting from `signRaw`

To lift `lp_winnow_SecpCt_signRaw` and `lp_winnow_SecpCt_Ecdsa_signRaw` whole-call-graph in `lean-bincheck` (with zero opaque runtime calls, zero secret-bearing heap aliases, and zero unscrubbed secret stack spills), every hazard below must be eliminated by `secret-v1`.

### 4.1 Baseline x86-64 ELF Metrics Along the Signing Call Graph (`-O3` Hardened)

| x86-64 ELF Symbol | Insns | Stack frame (B) | `%rsp`/`%rbp` spills | `jcc` | Heap alloc/copy calls | `lean_dec_ref` calls | `m_rc == 1` checks | `m_rc == 2` checks |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `lp_winnow_SecpCt_Fe_add` | 134 | 24 | 6 | 3 | 1 | 1 | 1 | 0 |
| `lp_winnow_SecpCt_Fe_sub` | 108 | 24 | 6 | 3 | 1 | 1 | 1 | 0 |
| `lp_winnow_SecpCt_Fe_mul` | 1,051 | 264 | **200** | 3 | 1 | 1 | 1 | 0 |
| `lp_winnow_SecpCt_Fe_choose` | 71 | 40 | 8 | 3 | 1 | 1 | 1 | 0 |
| `lp_winnow_SecpCt_Fe_bytes` | 206 | 0 | 0 | 1 | **32** | 0 | 1 | 0 |
| `lp_winnow_SecpCt_Sc_add` | 115 | 24 | 6 | 3 | 1 | 1 | 1 | 0 |
| `lp_winnow_SecpCt_Sc_neg` | 146 | 0 | 6 | 6 | 1 | 1 | 4 | 0 |
| `lp_winnow_SecpCt_Sc_negIf` | 103 | 56 | 14 | 7 | 1 | 2 | 1 | 1 |
| `lp_winnow_SecpCt_Sc_mul` | 1,520 | 280 | **293** | 3 | 1 | 1 | 1 | 0 |
| `lp_winnow_SecpCt_Sc_isHigh` | 144 | 24 | 6 | 7 | 0 | 0 | 7 | 0 |
| `lp_winnow_SecpCt_Sc_bytes` | 206 | 0 | 0 | 1 | **32** | 0 | 1 | 0 |
| `lp_winnow_SecpCt_Point_add` | 640 | 72 | 43 | 81 | 1 | 20 | 2 | 20 |
| `lp_winnow_SecpCt_Point_double` | 386 | 40 | 17 | 49 | 1 | 11 | 2 | 11 |
| `lp_winnow_SecpCt_Point_choose` | 121 | 40 | 8 | 13 | 1 | 1 | 2 | 1 |
| `…forIn_x27_loop…Point_mul_spec__0___redArg` | 269 | 56 | 21 | 33 | 0 *(256× callees)* | 6 | 0 | **6** |
| `lp_winnow_SecpCt_Point_affine` | 144 | 0 | 0 | 16 | 3 | 4 | 0 | 4 |
| `lp_winnow_SecpCt_publicRaw` | 203 | 24 | 8 | 29 | 3 | 6 | 5 | 6 |
| `lp_winnow_SecpCt_signRaw` | 534 | 56 | 20 | 69 | 7 | 19 | 2 | 19 |
| `lp_winnow_SecpCt_Ecdsa_signRaw` | 378 | 72 | 26 | 32 | 5 | 11 | 4 | 10 |

### 4.2 Hazard Class A — `%rsp` Stack Spills of Secret Limbs (No Epilogue Scrubbing)

1. **`Lean/SecpCt/Field.lean:56-73` (`Fe.mul`)** → `264 B` stack frame, **200** `%rsp` memory loads/stores of 64-bit intermediate products `t0..t7` and partial carries (4×4 32-bit `mulWide` expansion exceeds x86-64's 14 usable GPRs).
2. **`Lean/SecpCt/Scalar.lean:112-114` (`Sc.mul` + `mulWide4`/`fold1`/`fold2`/`reduceWide`)** → `280 B` stack frame, **293** `%rsp` memory loads/stores of secret scalar product limbs (`d * e`, `r * d`, `(z + r*d) * k⁻¹`, and every `Sc.inv` squaring/multiplication).
3. **`Lean/SecpCt/Point.lean:45-84,91-96` (`Point.add`, `Point.double`, `Point.mul` loop)** → `72 B` / `40 B` / `56 B` frames with **43 / 17 / 21** `%rsp` spills of intermediate `Fe*` pointers and masks.
4. **`Lean/SecpCt/Schnorr.lean:40-51` (`signRaw`) & `Lean/SecpCt/Ecdsa.lean:42-52` (`Ecdsa.signRaw`)** → `56 B` / `72 B` frames with **20 / 26** `%rsp` spills holding pointers to `d0`, `d`, `k0`/`k`, `t`, and `s0`.
5. **Migration requirement (`secret-v1`):** either (a) lower `mulWide` to x86-64 `mulq` (single 64×64→128-bit instruction, cutting `Fe.mul`/`Sc.mul` spills drastically) and (b) emit a mandatory epilogue stack scrub (`rep stosq` / zeroize frame) at the `secret-v1` signing boundary so secret limbs never persist below `%rsp`.

### 4.3 Hazard Class B — `Point.mul` `m_rc == 2` Refcount Sharing & Boxed `Nat` Loop

- **Lean source:** `Lean/SecpCt/Point.lean:91-96` (`Point.mul`)
  ```lean
  def mul (k : Sc) (p : Point) : Point := Id.run do
    let mut acc := infinity
    for i in [0:256] do
      acc := double acc
      acc := choose (mask (k.bit (255 - i))) (add acc p) acc
    return acc
  ```
- **Generated C:** `Lean/.lake/build/ir/SecpCt/Point.c:445-531` (`…forIn_x27_loop___at___00SecpCt_Point_mul_spec__0___redArg`):
  1. **`Point.c:518-522` (`m_rc == 2` hazard):**
     ```c
     lean_inc_ref(v_p_130_);
     lean_inc_ref(v___x_138_);                  // bumps acc from m_rc=1 -> m_rc=2
     v___x_151_ = lp_winnow_SecpCt_Point_add(v___x_138_, v_p_130_);
     v___x_152_ = lp_winnow_SecpCt_Point_choose(v___x_150_, v___x_151_, v___x_138_);
     lean_dec_ref(v___x_151_);
     ```
     Because `acc` (`v___x_138_`) is live in both `Point.add` and `Point.choose`, `lean_inc_ref` raises its refcount to **`m_rc == 2`** on every iteration. That defeats `lean_is_exclusive` reuse inside `Point.add`, triggering heap allocation + `lean_dec_ref_cold` across `Point.add` (20 `dec`, 20 `rc2`), `Point.double` (11 `dec`, 11 `rc2`), and `Point.choose` (1 `alloc`, 1 `dec`) **256 times per `mulGenerator`** (>6,000 heap allocations per signature).
  2. **`Point.c:449-524` (boxed `Nat` loop + 7 bignat calls):** `for i in [0:256]` + `k.bit (255 - i)` (`Lean/SecpCt/Scalar.lean:167-169`) emits `lean_nat_dec_lt`, `lean_nat_sub`, `lean_nat_mod`, `lean_uint64_of_nat`, `lean_nat_add` — pulling in external calls to `lean_big_usize_to_nat`, `lean_nat_big_add`, `lean_nat_big_lt`, `lean_nat_big_mod`, `lean_nat_big_sub`, `lean_uint64_of_big_nat` on the slow path of every iteration.
  3. **Same loop pattern in `Fe.power` (`Lean/SecpCt/Field.lean:122-128`) and `Sc.power` (`Lean/SecpCt/Scalar.lean:135-141`):** `for word in [e3, e2, e1, e0]` + `for i in [0:64]` allocates a 4-element `List` on the heap (`8` allocs in `Fe.power`/`Sc.power`) and runs a boxed `Nat` `Range` loop (`29` `jcc`, `6` `dec`, `6` `rc2`).
- **Migration fix (`secret-v1`):** replace `Point` with a linear/unboxed 12-word (`3 × 4 UInt64`) accumulator updated in-place via a fused `addChooseInPlace` step (eliminating `m_rc == 2`), and replace `[0:256]` / `Sc.bit (255 - i)` with an explicit 4-word × 64-bit `UInt64` counter loop (zero `Nat` ops, zero `lean_nat_big_*` calls).

### 4.4 Hazard Class C — `Schnorr.signRaw` Heap Allocations & Secret Byte Copies

- **Lean source:** `Lean/SecpCt/Schnorr.lean:40-51` (`signRaw`) and `:22-25` (`xor32`)
- **Generated C:** `Lean/.lake/build/ir/SecpCt/Schnorr.c:235-350` (`lp_winnow_SecpCt_signRaw`)

| Lean line | Generated C line(s) | Exact allocation / secret-copy hazard |
| --- | --- | --- |
| `Schnorr.lean:41` | `Schnorr.c:239` | `Sc.ofBytes secret` heap-allocates a 40-byte `Sc` ctor (`lean_alloc_ctor(0,0,32)`) holding secret key `d0`. |
| `Schnorr.lean:42-43` | `Schnorr.c:240-252` | `Point.mulGenerator d0` → `Point.affine` allocates nested tuples; `Sc.negIf py.isOdd d0` allocates/updates `d` with `rc1`/`rc2` branches. |
| `Schnorr.lean:45` | `Schnorr.c:255-258` | **`d.bytes`** (`Scalar.lean:128-129`) calls `lean_byte_array_push` **32 times** to serialize secret `d` into a fresh heap `ByteArray`; `Sha256.tagged "BIP0340/aux" aux` hashes secret `aux` into another heap `ByteArray`; **`xor32`** (`Schnorr.lean:22-25`) allocates a third 32-byte heap `ByteArray` `t` via `Array.ofFn`. None of `d.bytes`, `tagged(aux)`, or `t` is zeroized before `lean_dec_ref`. |
| `Schnorr.lean:46` | `Schnorr.c:261-271` | **`t ++ pxBytes ++ message`** executes **two** `lean_byte_array_copy_slice` calls (`Schnorr.c:264,267`) allocating and growing heap buffers containing secret-derived `t`, passes the heap copy into `Secp.Sha256.tagged` (which allocates SHA-256 padding/state buffers on the heap and returns a 32-byte heap `ByteArray` holding raw nonce `k0`), then `Sc.ofBytes` copies `k0` into a heap `Sc` and `lean_dec_ref`s the raw nonce buffer without scrubbing (`Schnorr.c:269,271`). |
| `Schnorr.lean:47-48` | `Schnorr.c:272-304` | `Point.mulGenerator k0` → `Point.affine`; at `Schnorr.c:303`, **`lean_inc_ref(v_k0_81_)`** bumps secret nonce `k0` to **`m_rc == 2`** (because `k0.isZero` is checked later at `Schnorr.lean:51` / `Schnorr.c:328`), forcing `Sc.negIf` to heap-allocate a second copy `k`. |
| `Schnorr.lean:49-51` | `Schnorr.c:280-297, 305-349` | `lean_is_exclusive` reuse branches on tuple `v_snd_84_`; `rxBytes ++ pxBytes ++ message` copies slices; `Sc.mul e d` + `Sc.add k …` allocate temporary `Sc` ctors; `lean_dec_ref(v_k_91_)` and `lean_dec_ref(v_k0_81_)` free secret nonces without zeroization. |

- **Migration fix (`secret-v1`):** stream `Sha256.tagged` directly over stack-allocated / linear 32-byte words `(t, px, message)` with zero `ByteArray` concatenation (`++`), compute `k0.isZero` before consuming `k0` into `Sc.negIf` (eliminating `m_rc == 2`), and keep `d0`/`d`/`k0`/`k`/`t` inside linear `Secret32` buffers scrubbed on drop.

### 4.5 Hazard Class D — `Ecdsa.signRaw` Heap Allocations & Secret Byte Copies

- **Lean source:** `Lean/SecpCt/Ecdsa.lean:42-52` (`Ecdsa.signRaw`)
- **Generated C:** `Lean/.lake/build/ir/SecpCt/Ecdsa.c:62-235` (`lp_winnow_SecpCt_Ecdsa_signRaw`)

| Lean line | Generated C line(s) | Exact allocation / secret-copy hazard |
| --- | --- | --- |
| `Ecdsa.lean:43-44` | `Ecdsa.c:66,126` | `Sc.ofBytes secret` and `Sc.ofBytes digest` heap-allocate `Sc` ctors for `d` and `z`. |
| `Ecdsa.lean:45` | `Ecdsa.c:67-70` | **`d.bytes`** (`32` `lean_byte_array_push` calls) copies secret key `d` to heap `ByteArray`; `Sha256.tagged "winnow/ecdsa/aux" aux` + `xor32` allocate two more secret-bearing heap `ByteArray`s, none scrubbed. |
| `Ecdsa.lean:46` | `Ecdsa.c:73-80` | **`t ++ digest`** calls `lean_byte_array_copy_slice` (`Ecdsa.c:76`) copying secret-derived `t` into a 64-byte heap buffer; `Sha256.tagged` returns a 32-byte heap `ByteArray` of raw nonce `k`; `Sc.ofBytes` copies to heap `Sc` and `lean_dec_ref`s without wiping (`Ecdsa.c:78,80`). |
| `Ecdsa.lean:47-49` | `Ecdsa.c:81-191` | `Point.mulGenerator k` → `Point.affine`; two nested `!lean_is_exclusive` reuse branches (`Ecdsa.c:84-101, 109-122`) and `lean_alloc_ctor(0,0,32)` fallback (`Ecdsa.c:180-191`) for `r`. |
| `Ecdsa.lean:50` | `Ecdsa.c:199-205` | **`lean_inc_ref(v_k_18_)`** (`Ecdsa.c:199`) bumps secret nonce `k` to **`m_rc == 2`** (because `k.isZero` is checked at `Ecdsa.lean:52` / `Ecdsa.c:215`), then passes `k` to `Sc.inv` (256-bit `Sc.power` heap/boxed-`Nat` loop), `Sc.mul r d`, `Sc.add z …`, `Sc.mul k⁻¹ …` — each allocating/freeing secret-bearing `Sc` heap objects without wiping. |
| `Ecdsa.lean:51-52` | `Ecdsa.c:206-225` | `Sc.isHigh s0` + `Sc.negIf` + `r.bytes ++ s.bytes` (`64` pushes + `lean_byte_array_copy_slice`), then `lean_dec_ref(v_k_18_)` without zeroization. |

### 4.6 Hazard Class E — `Winnow/Keys/Secp256k1.lean` (`d.bytes`) & Silo Callers

| File & Line | Symbol / Expression | Exact secret-copy / allocation hazard |
| --- | --- | --- |
| `Lean/Winnow/Keys/Secp256k1.lean:63` | `Secret.bytes (d : Secret) := d.scalar.bytes` | Serializes opaque `Secret` (`Sc` ctor) into a freshly heap-allocated 32-byte `ByteArray` (`32` `lean_byte_array_push` calls); caller cannot wipe it. |
| `Lean/Winnow/Keys/Secp256k1.lean:148-149` (`Secp256k1.c:1844-1846`) | `schnorrSign`: `SecpCt.signVerified d.bytes msg aux` | Unwraps `Secret` via **`d.bytes`**, allocates a plaintext 32-byte heap copy (`v___x_489_`), passes it to `SecpCt.signVerified` (which calls `sign` → `signRaw` **and** `publicKey` → `publicRaw`, running `Sc.ofBytes` + `Point.mulGenerator` twice on raw bytes), then calls `lean_dec_ref(v___x_489_)` without zeroization. |
| `Lean/Winnow/Keys/Secp256k1.lean:58-60,94-110,140-143` | `secretOf`, `privateAdd`, `privateNegate`, `Secret.add`, `Secret.multiply`, `keypairXonlyAdd` | Every operation heap-allocates a boxed `Sc` (`Secret` is a single-field wrapper around boxed `Sc`) and leaves intermediate secret scalars unzeroized on drop. |
| `Lean/SecpCt/Keys.lean:131-133` & `Lean/SecpCt/Ecdsa.lean:94-96` | `signVerified`, `Ecdsa.signVerified` | Takes raw `secret : ByteArray`, calls `sign` then recomputes `publicKey secret` / `publicPoint (Sc.ofBytes secret)` — doubling secret scalar multiplications and holding raw `secret` bytes live across verification. |
| `silo/Signer/Key.lean:19-48` | `Signer.Secret.key : ByteArray`, `Secret.ofSeed`, `Secret.child` | Stores enclave secret key as plain heap `ByteArray`; line `42` copies secret via `ByteArray.mk #[0] ++ s.key` into HMAC-SHA512; line `46` passes raw bytes to `SecpCt.addKeys`. |
| `silo/Signer/Wallet.lean:270,316` | `SecpCt.sign key.key digest fresh`, `SecpCt.Ecdsa.sign key.key digest fresh` | Passes raw heap `ByteArray` secret key and `fresh` aux randomness into `SecpCt` on every signed input. |

### 4.7 Hazard Class F — Per-Operation Boxed `Fe`/`Sc`/`Point` Objects & `lean_is_exclusive`

Every arithmetic primitive (`Fe.add`, `Fe.sub`, `Fe.mul`, `Sc.add`, `Sc.neg`, `Sc.mul`, `Fe.choose`, `Sc.choose`, `Point.add`, `Point.double`, `Point.choose`) accepts and returns heap-allocated `lean_object*` structures (`lean_alloc_ctor(0, 0, 32)` for 4×`UInt64`, `lean_alloc_ctor(0, 3, 0)` for `Point`). Because Lean's RC reuse pass (`RC.lean`) inserts `if (!lean_is_exclusive(x))` (`cmpl $0x1, (%reg)`) and `lean_dec_ref_cold` branches into every arithmetic function, `lean-bincheck` sees runtime allocator/RC calls inside the signing call graph even when the math itself is branchless. Moving `Fe`, `Sc`, and `Point` to unboxed / stack-resident `secret-v1` handles removes every `lean_alloc_*`, `lean_dec_ref_cold`, and `m_rc` check from the lifted kernels.

---

## 5. Phased Migration Plan (`signRaw` → Whole-Call-Graph `lean-bincheck` + `dudect`)

1. **Done (this branch `feat/secpct-ndebug-dit-cteq`):**
   - Branchless `Fe.ctEq` / `Sc.ctEq` + kernel proofs (`SecpCt/Gate.lean`: 714 theorems, `0` `sorry`).
   - Short-circuit helpers renamed to `Fe.sameVar` / `Sc.sameVar` (public-only).
   - `Lean/lakefile.toml` `SecpCt` hardened with `-DNDEBUG -mno-implicit-float -fno-vectorize -fno-slp-vectorize`.
   - Reproducible x86-64 ELF audit script (`scripts/audit-secpct-x86_64`).
2. **Next — `silo-os` build-flag parity:**
   - Add `-mno-implicit-float -fno-vectorize -fno-slp-vectorize` to `silo-os/scripts/build-bare:156-158` so `silo-signer.elf` drops from 94 `%xmm` instructions in `SecpCt` to `0`.
3. **Partly done (branch `leanpp/secret-keys`) — `Nat` loops and the second generator multiplication:**
   - Done: `Point.mul`, `Fe.power` and `Sc.power` loop on a `UInt64` position counted down (`Point.mulFrom`, `Fe.powerFrom`, `Sc.powerFrom`); `Sc.bitAt` takes the position as a word. Each is proved equal to the loop it replaced, which is kept in the proof modules as the reference (`Point.mul_eq_mulRange`, `Fe.power_eq_powerRange`, `Sc.power_eq_powerRange`), so every earlier theorem still applies. In `Point.c` the loop is now `lp_winnow_SecpCt_Point_mulFrom`: 108 instructions and 12 conditional jumps on x86-64 where the `forIn` loop was 269 and 33, with no `lean_nat_*` call (`scripts/audit-secpct-x86_64`). `Point.mulPublic`, which is for scalars that are not secret, still counts in `Nat`.
   - Done: `signVerified` checks the signature under the public key signing computed (`signRawKeyed` returns it beside the signature) instead of multiplying the secret by the generator a second time (`signVerified_eq_twice`; `signRaw_def` says `signRaw` is what it was).
   - Done for BIP 340 (section 9): the zero test is asked of the nonce's cell before the cell is used
     (`SecretSc.isZero`), and `signCellKeyed (raw : @& SecretSc) …` signs with a key lent from its cell, so
     `Winnow.Keys.schnorrSign` no longer passes `d.bytes` through a heap `ByteArray`.
   - Not done: the same for `Ecdsa.signRaw`, which still signs on plain scalars from the key's bytes.
4. **Target — `secret-v1` whole-call-graph lifting** (public key: section 7; BIP 340 signing: section 9;
   ECDSA signing, tweaks and serialisation: not started):
   - Replace boxed `Fe`/`Sc`/`Point` and heap `ByteArray` buffers (`t ++ pxBytes ++ message`, `t ++ digest`, `xor32`, `Sha256.tagged`) with linear stack-allocated `secret-v1` buffers + streaming SHA-256 + epilogue zeroization.
   - Emit `.secret.json` from `lean4` `EmitC` for `lp_winnow_SecpCt_{signRaw,Ecdsa_signRaw,publicRaw,addRaw}` and run `lean-bincheck audit` + `dudect_filter.py` in Silo CI (retiring Valgrind `ct-check-min`).

---

## 6. Deferred TODOs (ARM64 / iOS / Mach-O / `PSTATE.DIT`)

Deferred until x86-64 ELF / Silo enclave verification is complete:

- **TODO (iOS Xcode `-DNDEBUG`):** `LeanApp/WinnowApp/Project.lean` generates `WinnowLean.xcodeproj` via `LeanNativeShell.Manifest` (`LeanNativeShell/Manifest.lean:221-229,255`), which sets `GCC_OPTIMIZATION_LEVEL = "3"` and `compilerFlags = ["-w"]` on `LeanC`, but never defines `NDEBUG=1`. Baseline ARM64 compilation of `SecpCt/*.c` without `-DNDEBUG` leaves **705** live `lean_notify_assert` call sites and `Fe.add` outlining (`1,144 B` vs `336 B` with `-DNDEBUG`). When implementing, ensure `DEBUG=1` remains defined in Debug builds (required by `LeanNativeShell/Capabilities.lean:276` `#if DEBUG` for the `build` capability and `test-mode-check`) while defining `NDEBUG=1` for Lean-generated C in Release (and evaluate adding `NDEBUG=1` on `LeanC` in Debug).
- **TODO (ARM64 `PSTATE.DIT` scope guard):** Add an ARM64 C shim + Lean scope wrapper issuing `msr dit, #1` with `mrs` readback and restore on exit around `SecpCt` signing entrypoints for Apple Silicon / iOS builds (clean no-op on non-ARM64), with a native Apple Silicon test executable verifying `PSTATE.DIT` enable/restore.
- **TODO (Mach-O `lean-bincheck` & Apple Silicon `dudect`):** Extend `lean-bincheck` Sail-subset decoding and `dudect_filter.py` stepping certificates to ARM64 Mach-O once x86-64 ELF lifting of `silo-signer.elf` is green.

---

## 7. Public-key derivation under secret types (branch `leanpp/secret-keys`)

The first whole path a key travels: 32 bytes in, the public point out. It needs no hashing.

### 7.1 The path

| Step | Function | File |
| --- | --- | --- |
| The bytes go into a secret cell as they are read | `SecretSc.load` | `Lean/SecpCt/SecretOps.lean` |
| Whether they are a key (1 to N − 1), asked of the cell | `SecretSc.isKey` | same |
| Reduction modulo N, in the cell | `SecretSc.reduceInPlace` | same |
| Nineteen field cells for the ladder, from public values | `SecretLadder.start` | `Lean/SecpCt/SecretLadder.lean` |
| 256 times: double, add the generator, keep the sum or not by a mask | `SecretLadder.run` over `double1`…`double5`, `add1`…`add12`, `choose` | `SecretLadder.lean`, `SecretLadderSteps.lean` |
| 1/z as z to the power P − 2 (the exponent's bits are public) | `SecretLadder.invert` over `powerSquare`, `powerMultiply` | same |
| x = X/z, y = Y/z | `SecretLadder.affineStep` | `SecretLadderSteps.lean` |
| The two coordinates and "is it the point at infinity" leave | `SecretLadder.revealAffine` | `SecretLadder.lean` |

`SecpCt.publicRaw` is this path (`publicRaw_def`: it is what it was). The wallet's `Winnow.Keys.Secret` is a
secret type holding a `SecretSc`; `secretOf` is the first three steps and `pointOfSecret` the rest
(`SecpCt.publicPointSecret`, proved equal to `publicPoint`).

Every field operation writes into a cell it was handed (`mulInPlace`, `addInPlace`, `subInPlace`,
`chooseInPlace`, `setInPlace`); nothing is allocated or freed between `start` and the end of `mulAffine`.
Each step is proved to leave what the corresponding lines of `Point.double`, `Point.add` and `Point.affine`
compute, and the whole to equal `(Point.mul k p).affine` (`SecretSc.mulAffine_eq`), on the standard three
axioms (`SecpCt/Gate.lean`).

### 7.2 Every `declassify%`, with its reason

| Where | What becomes public | Reason | Path |
| --- | --- | --- | --- |
| `SecretSc.isKey` (`"scIsKey"`) | one bit: the four words are a number from 1 to N − 1 | the caller refuses what is not a key; libsecp256k1's `seckey_verify` answers the same question | public key, signing |
| `SecretFe.isZero` | one bit: the point is the point at infinity | a property of a published point; it is never 1 for a key, and for a signature's R it is 1 only when the number the signature is made with is zero | public key, signing |
| `SecretFe.reveal` (four words, twice per point) | the x and y of a point | the point is published: a public key, or a signature's R. R's x is in the signature; its y as it comes off the ladder says one thing more, whether that number was negated to make y even. BIP 340's reference signing and libsecp256k1 treat R as public in the same way | public key, signing |
| `SecretSc.isZero` | one bit: the number a signature is made with is zero | there is then no signature (probability 2⁻²⁵⁶), and the caller is told | signing |
| `SecretSc.reveal` (four words) | the `s` of a signature | it is published | signing |
| `SecretSc.toBytes` (four words) | 32 key bytes at explicit serialization boundaries (BIP 32 child keys, BIP 86 / BIP 352 tweaked keys) | explicit byte export boundary (replaces the deleted plain-scalar escape hatch) | serialization |
| `SecretFe.ctEq`, `SecretSc.ctEq` | one bit: two cells are equal | the verdict of a comparison | neither (not called yet) |
| `SecretSc.isBelowN` | one bit: four words are below N | the verdict of a range check | neither (not called yet) |

The plain-scalar escape hatch and the unused `consumeWipe` demonstrations have been deleted (section 10):
public key derivation, BIP 340 signing, ECDSA signing, Taproot key-path tweaks, scalar negation/addition/
multiplication, secret-scalar point multiplication, and key-byte serialization all run on `@[secret]` cells.

### 7.3 Where the fork's checks could not express the code

Each of these is a workaround in the source, with a comment beside it saying so.

1. **`@pub` is a token.** `@publicKeyOf` lexes as `@pub` + `licKeyOf`. Three names in the proofs are written
   with their namespaces. Any Lean code that writes `@pub…` for an explicit application breaks the same way.
2. **A proof that unfolds a match on a secret structure makes the compiler refuse the proof.** `simp only
   [double1]` has Lean generate a helper for the match (`double1.match_1.splitter`), the helper is compiled,
   and the secret check rejects it ("`@[secret]` value cannot be passed to an indirect closure call"). The
   ladder proofs go through `…_mk` theorems proved by `rfl` instead.
3. **`if i = 0` on a public counter is a call.** In checked code `instDecidableEqUInt64` is not inlined, and
   the binary audit counts every call's result as secret, so the loop's own exit test is reported as a branch
   on a secret. The loops test `0 < i`, which compiles to a comparison.
4. **A result cannot be built in a fresh cell.** The arm64 audit accepts a secret stored into an object that
   came in as a parameter or into the stack, not into one just allocated. Hence `…InPlace` everywhere and a
   `SecretLadder` of cells made once. The two helpers the port wrote in the other style (`canonInPlace`,
   `reduceOnceInPlace`) are fine where they are inlined and fail the audit as functions of their own
   (section 8).
5. **A step may touch about eight cells.** With more, the C compiler keeps some cell addresses on the stack,
   and the audit counts anything loaded from a secret object as secret, an address included ("unwiped secret
   stack slot at `ret`"). `Point.double` is five steps and `Point.add` twelve for that reason alone.
6. **A caller and the steps it calls must be in different files.** The audit judges each function as
   compiled. Where clang inlines a step into its caller, the caller dereferences a pointer that a call
   returned, which the audit counts as secret. `SecretLadderSteps.lean` and `SecretLadder.lean` are two files
   so that each is its own C file.
7. **Cell reuse breaks the ownership check.** Lean reuses the cell of an `Except` it has taken apart for the
   `Except` it builds next; the "someone else holds it" branch takes a second reference to the payload, which
   the fork's ownership check refuses (E0003) when the payload is a `Secret` or the result is. `set_option
   compiler.reuse false` in `Winnow/Keys/Secp256k1.lean` and on four callers.
8. **An error cannot be handed on into a result that holds a `Secret`.** `| .error e => .error e` is refused
   (E0003 on `e`, a boxed constant). `P256KError.again` makes the same error again and is `@[noinline]`,
   because inlined the compiler sees it is the identity. So `privateAdd` and `keypairXonlyAdd` are a `match`
   (`Secret.sum`), not a `do`.
9. **The ownership check follows calls upward and rejects ordinary code.** Once the wallet's key functions
   use secret types, every function that reaches them is checked, and the check refuses, in code that holds
   no key: an array handed from one turn of a loop to the next (E0003, in `SpendReview`, `PSBTRoles`, the
   card tests), a byte string that is new on one path and shared on another (E0008, `HDKey.child`), a
   constant used twice and a loop variable (E0001, `secpct-test`'s `main`). The check is therefore **off for
   the `winnow` and `winnowapp` packages**, on for all of `SecpCt`, on by a line at the top of the seven
   modules that hold a `Secret`, and off again inside those for three definitions
   (`scripts/check-secret-scope` holds all of this to the code). The fork's checks before reference counting
   (what may be done with a secret, who owns it) are not affected and run everywhere.

10. **A `@[secret]` function in one file with its callers is not there to audit.** clang folds
    `SecretSha256.compress` into the functions beside it and the linker drops the function itself; the audit,
    which finds compiled functions by name, then has none. It is alone in `SecretSha.lean`; its callers are in
    `SecretNonce.lean`. (Item 6 is the same fact from the other side.)
11. **A function that needs every register cannot be audited as one.** Scalar multiplication modulo N as one
    function is correct and fails on arm64: clang keeps the address of the result's cell on the stack, and
    the audit no longer knows the store through it goes to a secret cell ("untracked-secret-store"). It is
    three functions on an eight-word cell (`SecretWide`).

What item 9 costs: outside those seven modules nothing verifies, after reference counting, that a `Secret` is
never given a second reference. No such module holds one (the script checks that by name), and the test
executables, which do, are not shipped.

---

## 8. The compiled code, audited (branch `leanpp/secret-keys`, 2026-12-20)

`scripts/audit-secret-keys` runs everything here; `scripts/audit-secpct-x86_64` is the earlier object-level
count. All of it was run on one Mac (arm64, Xcode's clang for Mach-O, a Lean release's clang and lld for the
x86-64 ELF). Nothing was run on an iPhone or on x86-64 hardware.

### 8.1 What the fork's own integration does on arm64

Lake only ever runs `lean-bincheck sail-audit`, which reads x86-64 ELF and nothing else. On a Mach-O or arm64
binary the default is a warning, and the strict setting does not look at the binary:

    $ LAKE_SECRET_AUDIT=strict lake build secpct-test
    error: @[secret] post-link sail-audit failed closed (LAKE_SECRET_AUDIT=strict / secretAudit = "strict"):
    '…/Lean/.lake/build/bin/secpct-test' is not an x86-64 ELF64 binary

The binary is deleted. So `secretAudit = "strict"` cannot be set in `Lean/lakefile.toml` while anything is
built on a Mac. The arm64 analysis is a second mode, `lean-bincheck audit --isa arm64`, which reads the text of
`objdump -d` and which Lake never calls. It has no soundness theorem (the x86-64 mode has one); it is a
linter. `scripts/audit-secret-keys` calls it.

### 8.2 arm64, strict, on the path

A function is judged alone: after any call, the result and the caller-saved registers count as secret.

| Binary | `@[secret]` functions in it | Clean | The path's 32 |
| --- | ---: | ---: | --- |
| `Lean/.lake/build/bin/secpct-test`, linked by Lake (Mach-O arm64) | 32 | 32 | all present, all clean: **PASS** |
| The app, Release, iOS Simulator (`WinnowLean.app/WinnowLean`) | 32 | 32 | all present, all clean: **PASS** |
| The app, Release, iOS device, unsigned (`Release-iphoneos`) | 32 | 32 | all present, all clean: **PASS** |
| The app, Debug, iOS Simulator, **before** the flags of 8.3 (`WinnowLean.debug.dylib`) | 54 | 10 | 2 clean: **FAIL** |
| The app, Debug, iOS Simulator, with the flags (`WinnowLean.debug.dylib`: a dylib, nothing dropped) | 54 | 52 | all present, all clean; the two that fail are the helpers below, which nothing calls: **FAIL** as a whole binary |

The merged manifest lists 54 functions. In a linked executable 22 are not there: nothing calls them (copies of
`@[inline]` helpers, the port's comparison and wipe demonstrations, `powerFrom`, which clang folds into
`invert`), and the linker drops them. `lean-bincheck --strict` reports each as "symbol not found" and fails;
the script cuts the manifest down to what is in the binary, lists the rest, and requires the 32 functions of
the path by name.

Two of the 22 fail when a binary keeps them (a Debug dylib does): `SecretFe.canonInPlace` and
`SecretSc.reduceOnceInPlace`, the port's helpers that build their result in a fresh cell
("untracked-secret-store"). They are only ever inlined, where the store goes into the caller's cell.

### 8.3 The app is not compiled the way Lake compiles

Lake compiles a module with `@[secret]` functions with `-DNDEBUG -fno-vectorize -fno-slp-vectorize`. Xcode
builds the app from the same C with LeanNative's settings, `-O3 -w`, and none of those. The three secret
modules, built for the Simulator each way:

| Flags | Clean of 54 | What fails |
| --- | ---: | --- |
| `-O3 -w` (the app before) | 10 | assert-call 39, secret-branch 39, outlined-call 41, untracked-secret-store 24, unwiped-stack-spill 21, secret-addr 8, missing-wipe 2 |
| `+ -DNDEBUG` | 52 | the two helpers of 8.2 |
| `+ -DNDEBUG -fno-vectorize -fno-slp-vectorize` (Lake's) | 52 | the same two |

Without `NDEBUG`, every field read in `lean.h` sits behind an assertion: a branch, and a call the compiler
moves out of line. `LeanApp/WinnowApp/Project.lean` now adds Lake's three flags to the app target
(`OTHER_CFLAGS`), for all of Lean's C in the app. The shell's `DEBUG` macro is untouched.

### 8.4 x86-64

`scripts/audit-secpct-x86_64` (object files, counts): PASS, 0 assertion calls and 0 `%xmm` instructions in
the seven plain modules with the hardened flags; `Fe.ctEq` and `Sc.ctEq` branch-free.

`scripts/audit-secret-keys --x86-64` (the three secret modules as an ELF shared object, the fork's
`sail-audit --strict`): **FAIL, 47 of 54 clean, 26 of the path's 32.**

| Function | Finding | What it is |
| --- | --- | --- |
| `SecretFe.mulInPlace` | 208 secret stack bytes not wiped at `ret` | real: a 4×4-word product in 32-bit halves does not fit x86-64's registers, clang spills it, and nothing wipes the frame |
| `double2`, `double4`, `add9`, `choose` | 8 to 24 secret stack bytes at `ret` | the addresses of cells, which the audit counts as secret because they were loaded from a secret object; x86-64 has six callee-saved registers |
| `powerFrom`, `invert` | branch on a secret (`btq %rbx, %r14` then `jae`) | not a secret: the bit of the exponent P − 2, in two callee-saved registers. The audit does not see `bt` set the flag afresh after a call |

`@[secret scrub]` does not help the first: the fork emits the body as `…___secret_body` with a wrapper that
scrubs afterwards, and the audit fails the body at its own `ret` all the same.

So on x86-64 the path is not clean, and one of the three reasons is real. What it would take is in the
compiler (wipe the frame of a `@[secret]` function before `ret`, or a 64×64→128 multiply so that there is no
spill), not in this repository.

### 8.5 A pass means something: the leak

`Lean/SecretLeak/` holds one step written the leaky way, `if bit == 1 then add a b else b`, twice.

    $ scripts/audit-secret-keys --leak
    SecretLeak/Marked.lean:21:4: error: `@[secret]` function `SecpCt.SecretLeak.addIfSet` branches on a secret value
    audit-secret-keys leak, compiler: REFUSED, as it must be
    l_SecpCt_SecretLeak_addIfSetPlain   7  FAIL: secret-branch      (arm64: `b.ne`)
    audit-secret-keys leak, arm64 binary: REFUSED, as it must be (secret-branch)
    l_SecpCt_SecretLeak_addIfSetPlain   7  FAIL: secret-branch      (x86-64: `jne`)
    audit-secret-keys leak, x86-64 binary: REFUSED, as it must be (secret-branch)

The compiler has no switch that turns its secret check off, so "compiled without the check" is the same step
on the plain `Fe` with no `@[secret]`, and the audit is told by a hand-written manifest entry which arguments
are secret.

### 8.6 What the audit does not cover

- **The plain functions at the two ends.** Only `@[secret]` functions are in a manifest. `SecretSc.load`
  (the key's bytes into words into a new cell), `SecretLadder.start`, `SecretSc.mulAffine` (which also drops
  the ladder: the nineteen `lean_wipe_release_ctor` and one `lean_wipe_free_ctor` are in it),
  `SecretLadder.revealAffine`, `publicRaw` (which drops the scalar's cell: `lean_wipe_free_ctor(k, 0, 32)`),
  `publicPointSecret`, and the wallet's `secretOf` and `pointOfSecret` are compiled and not audited. The
  compiler's check before reference counting does apply to them.
- **The bytes before the cell.** The key arrives as a `ByteArray`, from BIP 32, which is not under secret
  types. That array is not wiped.
- **Across calls.** Each function is judged alone, with every call's result taken as secret. Nothing checks
  the whole path as one program.
- **Timing on a processor.** The arm64 list is of instructions whose timing does not depend on their operands
  when `PSTATE.DIT` is set. Nothing here sets it, and nothing was measured.
- **Whether the wipes ran.** That the calls are in the C was read; no memory was inspected after a run.

---

## 9. BIP 340 signing under secret types (branch `leanpp/secret-keys`, 2026-12-20)

The second whole path: a key and a message in, a signature out. Sections 7 and 8 are as they were written for
the public key; where a count there differs from one here, this section is the later one.

### 9.1 The path

| Step of BIP 340's default signing | Function | File |
| --- | --- | --- |
| The key, lent from the wallet's cell, or read from 32 bytes into one | `Winnow.Keys.schnorrSign` → `signVerifiedSecret` → `signCellKeyed`; `signRawKeyed` → `SecretSc.load` | `Winnow/Keys/Secp256k1.lean`, `SecpCt/Keys.lean`, `SecpCt/Schnorr.lean` |
| Whether it is a key | `SecretSc.isKey` | `SecpCt/SecretOps.lean` |
| Its words into a cell of the signing's own, reduced modulo N | `SecretSc.chooseInPlace`, `reduceInPlace` | same |
| P = d·G | the ladder of section 7 (`SecretSc.mulAffine`) | `SecretLadder.lean`, `SecretLadderSteps.lean` |
| d := −d if P's y is odd | `SecretSc.negIfInPlace` | `SecretOps.lean` |
| t = bytes(d) xor hash(aux); rand = hash(t ‖ bytes(P) ‖ m); k′ = rand mod N | `SecretSc.nonce`: `keyBlock`, `compress`, then `setBlock` and `compress` for each later block (`absorb`), `digestInPlace` | `SecretNonce.lean`, `SecretSha.lean`, `SecretShaSteps.lean` |
| Fail if k′ = 0 | `SecretSc.isZero` | `SecretOps.lean` |
| R = k′·G | the ladder again | |
| k := −k′ if R's y is odd | `SecretSc.negIfInPlace` | `SecretOps.lean` |
| e = hash(bytes(R) ‖ bytes(P) ‖ m) mod N | plain code: nothing in it is secret | `Schnorr.lean` |
| e·d | `SecretWide.setLowInPlace`, `SecretWide.mulInPlace`, `SecretSc.reduceWideInPlace` | `SecretOps.lean` |
| s = k + e·d, and out | `SecretSc.addInPlace`, `SecretSc.reveal` | same |
| The signature is checked under P before it is returned | `verify` | `Keys.lean` |

The hash, more closely. The first block of the tagged hash is the tag's own hash twice. It has no secret in
it and is compressed by the plain `Secp.Sha256.compress`. A `SecretSha256` cell (thirty-two 32-bit words:
chaining value, working words, schedule) starts from that. The second block is the key's bytes exclusive-or
the hash of `aux`, then P's x: `keyBlock` writes it into the cell's schedule as words, the key's from its cell
and the other two from a block that is not secret, and `compress` is nine steps on the cell. The message and
the padding follow, sixteen public words at a time into a chaining value that is secret. `digestInPlace`
reads the chaining value as a number modulo N into a scalar cell. The key is never bytes.

`aux`, the fresh randomness, is treated as not secret: its tagged hash is computed in the open. BIP 340 does
not need it secret; it would do more against power analysis if it were kept so, and it is not.

### 9.2 What is proved

All on the standard three axioms, in the gates (628 theorems under `Secp`, 1,139 under `SecpCt`, 3,877 in
all).

- `SecretSc.nonce_toSc` (`SecpCt/NonceProofs.lean`): the scalar the cell ends with is
  `Sc.ofBytes (Sha256.tagged "BIP0340/nonce" (xor32 d.bytes aux ‖ px ‖ message))`, for every key, every 32
  bytes of `aux`'s hash and of `px`, and every message.
- `signRawKeyed_def` (`SecpCt/KeyProofs.lean`): signing on cells is, value for value, the signing on plain
  scalars that every earlier theorem is about (`signRaw_eq`: it is the reference's signature; `verify_sign`:
  it verifies). Nothing was restated; `signRaw_def` and the wallet's proofs go through this one.
- `signVerifiedSecret_eq` and `schnorrSign_def`: lending the key's cell is signing with the key's bytes.

Four things in the proofs are worth knowing.

1. **`Secp.Sha256.pad` is a `while` loop, and it had to be reasoned about.** That the cell's blocks are the
   reference's needs what padding appends. `pad_eq` (`pad m = m ++ padTail m.size`) is proved by unfolding
   the loop one turn at a time, with `Lean.Loop.forIn_eq_of_monadTail`, and induction on the zero bytes
   still to come. Nothing in it is the fork's: that theorem is in Lean 4.35.0 too, which `main` builds with.
   (The loop cannot be *computed* through in a proof, by `decide` or by the kernel: `repeatM` is pinned down
   by a choice, not defined by recursion.)
2. **Sixty-four rounds are checked by the kernel, not the elaborator.** That `Secp.Sha256.compress`, written
   over a vector and three loops, is the sixteen-rounds-at-a-time functions the cell runs is true by
   computation. The elaborator's check of it does not finish; the kernel's takes under a second.
   `kernel_rfl` hands the kernel `Eq.refl` without asking the elaborator first. No axiom is added.
3. **Bytes in words, a bit at a time.** Four facts (a word of two byte strings exclusive-or'd, the two
   halves of a 64-bit word as 32-bit words, two 32-bit words as a 64-bit one, eight bytes back to a word)
   are each proved by comparing the two sides at each of their 32 or 64 bit positions. `bv_decide` would do
   them in a line and brings an axiom the gate refuses.
4. **A pass means something.** Five wrong versions were tried and each is refused by the proofs: a wrong
   round constant, a wrong final addition, the key's first two words swapped in `keyBlock`, one zero byte
   fewer in the padding, and the signature's number negated by the wrong point's parity.

### 9.3 The compiled code

`scripts/audit-secret-keys` now requires, by name, the 50 compiled functions a key passes through to give its
public key or to sign: the 32 of section 8, and `SecretSc.chooseInPlace`, `negIfInPlace`, `isZero`,
`addInPlace`, `reduceWideInPlace`, `SecretWide.setLowInPlace`, `mulInPlace`, and the eleven of
`SecretSha256`.

| Binary | `@[secret]` functions in it | Clean | The path's 50 |
| --- | ---: | ---: | --- |
| `Lean/.lake/build/bin/secpct-test`, linked by Lake (Mach-O arm64) | 50 | 50 | all present, all clean: **PASS** |
| The app, Release, iOS Simulator (`WinnowLean.app/WinnowLean`) | 50 | 50 | all present, all clean: **PASS** |
| The app, Release, iOS device, unsigned (`Release-iphoneos`) | 50 | 50 | all present, all clean: **PASS** |
| The five secret modules as an x86-64 ELF shared object (`--x86-64`, `sail-audit --strict`) | 70 | 60 | 41 clean: **FAIL** |

In the app's Release link three pairs of functions have one address each: `SecretFe.chooseInPlace` and
`SecretSc.chooseInPlace`, `SecretFe.isZero` and `SecretSc.isZero`, `SecretFe.setInPlace` and
`SecretWide.setLowInPlace`. Their machine code is identical and Apple's linker keeps one copy. `objdump`
prints one name at an address, and `lean-bincheck`, which looks a function up by name in the disassembly,
reports the other of each pair as "symbol not found" and fails. The script judges such a function at that
address, under the name printed and with its own manifest entry; all three are clean. Lake's link of
`secpct-test` does not fold them.

On x86-64 three functions join the seven of section 8.4, all for secret words left on the stack at `ret`:
`SecretSc.reduceWideInPlace`, `SecretWide.mulInPlace` and `SecretSha256.schedule`. They are real, for the
reason `SecretFe.mulInPlace` is: the work does not fit x86-64's registers, clang spills it, and nothing wipes
the frame. The four groups of SHA-256 rounds are clean on both.

`scripts/audit-secret-keys --leak` and `scripts/audit-secpct-x86_64` are as in section 8: refused three
ways, and PASS.

Run on this tree with the functions above in use: `lake exe secpct-test 2000` (161,313 passed: 2,000 keys,
and BIP 340 and ECDSA signatures against the references), `lake exe crypto-test` (4,345 passed, BIP 340's
test vectors among them), `lake exe fuzz --iterations 10000` (310,000 cases), `scripts/secp-vectors --check`
(unchanged). The app: `scripts/build-ios Release iossim` and `Release ios` build, and the five Simulator
journeys pass (`scripts/journeys`: 5 passed, 0 failed; iPhone 17 Pro, iOS 26.5).

### 9.4 What remained after PR #185 (resolved in section 10)

- **Plain-scalar operations and ECDSA** (resolved in section 10): ECDSA signing, Taproot key-path tweaks,
  negation, products, secret-scalar point multiplication, and key-byte serialization were moved onto `@[secret]`
  cells and the plain-scalar escape hatch was deleted.
- **The functions between the steps are not audited.** `signCellKeyed`, `Ecdsa.signCell`, `SecretSc.nonce`,
  `SecretSc.ecdsaNonce`, `SecretSc.inv`, `absorb`, `signVerifiedSecret`, and the wallet's `schnorrSign` /
  `ecdsaSign` are not `@[secret]`: they hand cells from one step to the next and read only what a step has let
  out. The compiler's checks before reference counting apply to them; the binary audit does not look at them.
  Section 8.6 holds here too.
- **x86-64 is not clean** (above), and for the same reason as before: it would take the compiler wiping a
  `@[secret]` function's frame.
- **Nothing was timed**, nothing ran on a device, and `PSTATE.DIT` is not set.
- **The tags' hashes are computed again for each signature**, three of them. That is time, not secrecy.

---

## 10. Full `@[secret]` migration & unified `lean-silicon v0.2.2` release path (issues `#186` & `#187`)

### 10.1 Toolchain & pinned `lean-silicon v0.2.2` release path (`#187`)

- **Lean toolchain:** `leanplusplus/lean4:v4.38.0-lnpp.3` (`Lean/lean-toolchain`, `LeanApp/lean-toolchain`).
  Lake now runs built-in `lean-bincheck sail-audit --strict` directly on linked ARM64 Mach-O binaries (zero
  `objdump`, native ICF alias handling). `Lean/lakefile.toml` and `LeanApp/lakefile.toml` set
  `moreLinkArgs = ["-rdynamic"]` so `-Wl,-dead_strip` / `--gc-sections` does not strip exported
  `@[inline, secret]` helpers listed in `.secret.json`.
- **Pinned `lean-silicon` release:** [`leanplusplus/lean-silicon v0.2.2`](https://github.com/leanplusplus/lean-silicon/releases/tag/v0.2.2)
  (`e9cbfec6`), installed and checksum-verified by `scripts/install-lean-silicon`:
  - `lean-silicon-v0.2.2-darwin-arm64.tar.gz` SHA-256: `3fb8d830555fc6b69447d8b8367e57e11b10a8e94bdd5ee7b7e5bcf4d0e8b1c5`
  - `lean-silicon-v0.2.2-linux-x86_64.tar.gz` SHA-256: `504c3e6cb055005553a9054e18ab20eda229856b15aa27b3b90b9454e050c2b7`
  - `darwin-arm64` `bin/lean-silicon` SHA-256: `23e34e5259f6a8e27be0ede714b15bf76db43c2cd8164094ae41fff317687ed3`
  - `linux-x86_64` `bin/lean-silicon` SHA-256: `0489b1ed716e1487caafd2a46586ed8faebb024bee74b0c7ded1cbc99a7650cb`
- **Unified pure `lean-silicon` compilation (zero hybrid C fallback for secret modules):**
  `lean-silicon v0.2.2` natively recognizes cross-module imported `@[secret]` callees and emits ARM64
  barriers, stack/heap wipes, and `.secret.json` manifests on Lean 4.38. `scripts/build-ios` supports
  `LEAN_SILICON=1` (strict mode `LEAN_SILICON_STRICT=1`, `LEAN_SILICON_RT=0` keeping Lean's libuv/GMP/CaDiCaL
  runtime with matching `scripts/ios-toolchain-libs` stamp), and `scripts/audit-secret-keys --silicon` compiles
  all 5 `SecpCt.Secret*` modules purely through `lean-silicon v0.2.2` and audits the linked ARM64 Mach-O binary
  under `lean-bincheck sail-audit --strict`: **69 of 69 `@[secret]` symbols CLEAN, 51 of 51 path functions CLEAN**.
  Full Release iOS Simulator app builds (`LEAN_SILICON=1 LEAN_SILICON_STRICT=1 LEAN_SILICON_RT=0 scripts/build-ios
  Release iossim`) compile `180/180` app modules with `0` Clang fallbacks and pass `scripts/audit-secret-keys
  --binary` on `WinnowLean.app/WinnowLean` (**52 of 52 linked `@[secret]` symbols CLEAN, 51 of 51 path functions
  CLEAN**).

### 10.2 Completion of `@[secret]` migration & side-channel cleanup (`#186`)

- **Zero plain-scalar escape hatch:** `Winnow.Keys.Secp256k1` has zero `declassify%` and zero plain-scalar
  escape hatches (spec-only proofs use erased `noncomputable def Secret.toSc`). All key operations —
  `pointOfSecret`, `schnorrSign`, `ecdsaSign`, `privateAdd`, `privateNegate`, `Secret.add`, `Secret.multiply`,
  `publicMultiply` (`SecpCt.pointMulSecret`), `keypairXonlyAdd` (`SecpCt.evenKeySecret`), and `Secret.bytes`
  (`SecpCt.SecretSc.toBytes`) — run directly on `@[secret]` cells. Unused `consumeWipe` demos were removed.
- **ECDSA signing under secret types:** `SecpCt.Ecdsa.signCell` / `signRaw` / `signSecret` /
  `signVerifiedSecret` derive nonces on `SecretSha256` (`SecretSc.ecdsaNonce`), compute `k·G` on
  `SecretLadder`, invert `k` on `SecretScPow` (`SecretSc.inv`), multiply/add on `SecretWide`/`SecretSc`, and
  normalize low-S branchlessly without declassifying parity (`SecretSc.lowSInPlace`), all kernel-proved against
  `Secp.Ecdsa.signWith` (`SecpCt.Gate`: 1,169 theorems; `Winnow.Proofs.Gate`: 3,915 theorems, 0 `sorry`,
  standard axioms only).
- **Eliminated secret-indexed lookups & extra secret `String` copies:**
  - `Lean/Winnow/Crypto/AES.lean`: algebraic branchless `GF(2⁸)` `SubBytes` (`x²⁵⁴` + affine) and `MixColumns`
    (`xtime`) with zero secret-indexed S-box or T-table lookups.
  - `Lean/Winnow/Keys/BIP39.lean`: constant-time 2048-entry packed-word linear scans for both `indexOf?` and
    `mnemonic` word selection (zero secret-indexed `wordlist[...]` lookups or early exits).
  - `Lean/Winnow/Crypto/Base58.lean`, `Lean/Winnow/Keys/BIP32.lean`, `Lean/Winnow/Keys/KeyStore.lean`:
    byte-level Base58Check (`encodeBytes`/`decodeBytes` with constant-time 58-byte scans), `HDKey.serializedBytes` /
    `deserializeBytes`, byte-level `WalletSecret.serialized` / `parse` (no whole-buffer secret `String` copies),
    redacted `Repr WalletSecret`, and `ByteArray.validateUTF8` in `Shell.lean`.
- **Outdated comments updated:** `Lean/Secp/Signing.lean`, `Lean/SecpCt/EcdsaProofs.lean`, `SECURITY.md`, and
  `Lean/Winnow/Keys/BIP32.lean` now reflect unconditional primality proofs (`Secp/Proofs/Primes.lean`) and
  `SecpCt` `@[secret]` execution.
