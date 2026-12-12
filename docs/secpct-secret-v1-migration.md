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
3. **Next — Eliminate `Nat` loops & `m_rc == 2` in pure Lean (pre-`secret-v1`):**
   - Rewrite `Point.mul`, `Fe.power`, `Sc.power` loops to use `UInt64` loop indices (eliminating all 7 `lean_nat_big_*` external calls and `List` heap allocations).
   - Compute `k0.isZero` / `k.isZero` before consuming `k0`/`k` in `Schnorr.signRaw` and `Ecdsa.signRaw`.
   - Add `signRawSc (d : Sc) ...` so `Winnow/Keys/Secp256k1.lean:149` stops round-tripping `d.bytes` through heap `ByteArray` and `signVerified` reuses the already-computed public point `px` instead of re-running `Point.mulGenerator`.
4. **Target — `secret-v1` whole-call-graph lifting:**
   - Replace boxed `Fe`/`Sc`/`Point` and heap `ByteArray` buffers (`t ++ pxBytes ++ message`, `t ++ digest`, `xor32`, `Sha256.tagged`) with linear stack-allocated `secret-v1` buffers + streaming SHA-256 + epilogue zeroization.
   - Emit `.secret.json` from `lean4` `EmitC` for `lp_winnow_SecpCt_{signRaw,Ecdsa_signRaw,publicRaw,addRaw}` and run `lean-bincheck audit` + `dudect_filter.py` in Silo CI (retiring Valgrind `ct-check-min`).

---

## 6. Deferred TODOs (ARM64 / iOS / Mach-O / `PSTATE.DIT`)

Deferred until x86-64 ELF / Silo enclave verification is complete:

- **TODO (iOS Xcode `-DNDEBUG`):** `LeanApp/WinnowApp/Project.lean` generates `WinnowLean.xcodeproj` via `LeanNativeShell.Manifest` (`LeanNativeShell/Manifest.lean:221-229,255`), which sets `GCC_OPTIMIZATION_LEVEL = "3"` and `compilerFlags = ["-w"]` on `LeanC`, but never defines `NDEBUG=1`. Baseline ARM64 compilation of `SecpCt/*.c` without `-DNDEBUG` leaves **705** live `lean_notify_assert` call sites and `Fe.add` outlining (`1,144 B` vs `336 B` with `-DNDEBUG`). When implementing, ensure `DEBUG=1` remains defined in Debug builds (required by `LeanNativeShell/Capabilities.lean:276` `#if DEBUG` for the `build` capability and `test-mode-check`) while defining `NDEBUG=1` for Lean-generated C in Release (and evaluate adding `NDEBUG=1` on `LeanC` in Debug).
- **TODO (ARM64 `PSTATE.DIT` scope guard):** Add an ARM64 C shim + Lean scope wrapper issuing `msr dit, #1` with `mrs` readback and restore on exit around `SecpCt` signing entrypoints for Apple Silicon / iOS builds (clean no-op on non-ARM64), with a native Apple Silicon test executable verifying `PSTATE.DIT` enable/restore.
- **TODO (Mach-O `lean-bincheck` & Apple Silicon `dudect`):** Extend `lean-bincheck` Sail-subset decoding and `dudect_filter.py` stepping certificates to ARM64 Mach-O once x86-64 ELF lifting of `silo-signer.elf` is green.
