# Real x86-64 Hardware Differential & `dudect` Constant-Time Validation (`tdx2`)

Empirical hardware validation and `lfence; rdtsc` Welch's *t*-test (`dudect`) suite for Silo's `SecpCt` 256-bit `secp256k1` field operations across Stage 0 (`Pass 0`), Stage 1 (`Lean -> C -> Lean` Pass 3 / `C_4`), and Stage 2 (`Lean -> C -> x86-64 ELF -> Lprog -> Lean` Passes 1..3 across `mask-u64`, `ite-u64`, and `naive-bitvec`).

- **Harness source**: [`tdx2_dudect.c`](./tdx2_dudect.c)
- **Machine-readable dataset**: [`tdx2_results.json`](./tdx2_results.json)

## 1. Hardware & Compiler Environment (`tdx2`)

| Parameter | Value |
|---|---|
| Host & Kernel | `tdx2` — `Linux 7.0.0-14-generic #14-Ubuntu SMP PREEMPT_DYNAMIC x86_64` |
| CPU Model | Dual-socket `INTEL(R) XEON(R) GOLD 6526Y` (Emerald Rapids, Family `6`, Model `207`, Stepping `2`) |
| Topology & Pinning | `2` sockets × `16` physical cores × `2` SMT threads = `64` vCPUs; pinned via `sched_setaffinity` to uncontended Socket 1 core `CPU 21` (sibling `CPU 53` idle) |
| Cache Hierarchy | `48 KiB` L1d / core, `32 KiB` L1i / core, `2 MiB` L2 / core, `37.5 MiB` L3 / socket (`75 MiB` total) |
| Timing Counter | `lfence; rdtsc` (`2.80 GHz` invariant TSC, `constant_tsc`, `nonstop_tsc`); steady-state single-core HWP Turbo (~`3.90 GHz`, calibrated empty-pair `rdtsc` overhead = **`26` TSC ticks** across all 28 binaries; `1` TSC tick ≈ `0.357 ns` wall time ≈ `1.39` core cycles at `3.90 GHz`) |
| Target Object Compiler | Lean `4.35.0` bundled `clang version 23.1.0` (`llvm-project ea7d852a70e8bdfaf601d6626a760f9771b2c4b4`), matching byte-for-byte the x86-64 codegen lifted into `Lprog` and audited by `secrecy-audit` |
| Host Linker / Driver | `Ubuntu clang version 21.1.8 (6ubuntu1)` (`gcc 15.2.0` toolchain) |

## 2. Aggregate Verification Summary

- **Suites executed**: **`28`** hardware binaries (`104` compiled function entrypoints × `2` Lean reference-count paths = **`208` `(function, rc)` hardware configurations**).
- **Randomized + boundary differential bit-exactness**: **`20,800,000 / 20,800,000` (`100.0%`)** bit-exact 4-limb matches against `Pass 0` (`100,000` inputs × `2` refcount paths per function: `5,000` carry/limb/$2^{63}$ boundary vectors, `45,000` canonical $< P$ field elements cross-checked against an independent 512-bit `__uint128_t` mod-$P$ oracle, and `50,000` unconstrained `UInt64^4` 256-bit vectors), testing both:
  - **`m_rc = 1` (exclusive in-place path)**: destructive in-place reuse of `b` with zero allocator calls.
  - **`m_rc = 2` (shared allocation path)**: `!lean_is_exclusive(b)` branch, reference-count decrement `2 -> 1`, System V x86-64 caller-saved/stack-spill frame across `callq lean_alloc_small_object_core(40)` (backed by a deterministic 64-slot 64B-aligned L1d ring buffer, or `libleanshared.so` `mimalloc` for `naive-bitvec`).
- **Constant-time `dudect` Welch *t*-test (`N = 50,000` batches × `16` calls, threshold `|t| < 4.5`)**:
  - **`132 / 132` (`100.0%`) `PASS`** across all formally `CLEAN` / mask-lifted functions (`Pass 0`, `C-Pass 3`, and `x64 mask-u64` Passes 1..3 across `-O3`, `-O2`, and `-O0`, on both `m_rc = 1` and `m_rc = 2`), with overall worst-case **`max |t| = 2.79 < 4.5`**.
  - **`36 / 36` (`100.0%`) `LEAK`** on negative control `Fe.same` (`3` short-circuit `jne` branches: `max |t| = 7.88 .. 304.84`).
  - **`36 / 36` (`100.0%`) `LEAK`** on `x64 ite-u64` across **`-O3`, `-O2`, and `-O0` Passes 1..3** (`max |t| = 21.47 .. 477.99`), confirming on silicon that lifting `cmov` into structured `if-then-else` converges **even at `-O3`** to a secret-branching fixed point.
  - **`4 / 4` (`100.0%`) `LEAK`** on `x64 naive-bitvec (-O3) Pass 1` (`Fe.add` `max |t| = 1,921.46 / 2,335.27`, `Fe.choose` `max |t| = 1,645.19 / 1,560.41`).

## 3. Microarchitectural & Distinguished-Input Design Notes

1. **Triggering the `2^-224` `Fe.add` canonicalization carry (`s2 >= P`)**:
   In `SecpCt.Fe.add(a, b)`, the first 256-bit carry (`a + b >= 2^256`) reduces `a + b` to `a + b - P < P`, so the second canonicalization check (`s2 >= P = 2^256 - 4294968273`) fires on canonical inputs $a, b < P$ **only** when $P \le a + b < 2^{256}$ — an event of probability $4294968273 / 2^{256} \approx 2^{-224}$ under naive uniform sampling! In `ite-u64 (-O3)`, Clang if-converts the first carry bit arithmetic, leaving the LCNF constructor join-point branch on the *second* canonicalization check (`v_174 == 0`). Our `Fe.add` Class-1 generator samples 50% uniform canonical pairs and 50% exact canonical boundary pairs $a \in (\delta, P), b = (P + \delta) - a \in (0, P)$ ($\delta \in [0, 4294968272]$), exercising `s2 >= P` 50% of the time with valid canonical inputs. All branchless variants (`Pass 0`, `C-Pass 3`, `x64 mask-u64`) remain invariant (`max |t| <= 2.79`), whereas `x64 ite-u64 (-O3)` immediately leaks (`|t| = 34.17 .. 60.70`).
2. **Eliminating pre-`rdtsc` BHR & STLF driver side-channels on sub-10-tick functions**:
   For `Fe.choose` (`5.1..7.0` TSC ticks/call), executing `if (cls == 0)` or a class-indexed read-modify-write counter `cls_pos[cls]++` *outside* `lfence; rdtsc` in the driver loop perturbs Intel Xeon's Global Branch History Register (BHR) and Store-to-Load Forwarding (STLF) buffer across `lfence`, inducing artificial `|t| = 6..35` harness bias. Pre-populating a 42 KiB L1d-resident dual-class bank (`g_bank[2][256]`) and indexing `g_bank[cls][idx]` branchlessly removes all class-dependent driver state before `lfence; rdtsc`.
3. **Integer-only CT flags (`-mno-implicit-float -fno-vectorize -fno-slp-vectorize`) vs default `-O3` SSE**:
   Disabling SLP/SSE vectorization adds **`0.0` TSC ticks** to `Fe.add` (`18.3` vs `18.3`), `Fe.sub` (`12.0` vs `12.0`), and `Fe.mul` (`156.0` vs `152.8`), and only **`1.8` TSC ticks (`0.64 ns`)** to `Fe.choose` (`7.0` vs `5.2` on `rc=1`; `10.2` vs `8.4` on `rc=2`), while bringing 100% of `SecpCt` into the verified GP integer `Lprog` subset and reducing `Fe.choose`'s shared-path (`rc=2`) stack spills from **8 secret limbs (64B of caller-saved `%xmm1..%xmm4`)** down to **3 secret limbs (24B)**.

## 4. Stage 0 (`Pass 0`) & Stage 1 (`Lean -> C -> Lean` Pass 3) Results

| Configuration | Function | Diff (`rc=1` / `rc=2`) | TSC Ticks `rc=1` | TSC Ticks `rc=2` | Welch `max \|t\|` (`rc=1`) | Welch `max \|t\|` (`rc=2`) | Verdict |
|---|---|---:|---:|---:|---:|---:|:---:|
| `Pass 0 (-O3 no-vec)` | `Fe.add` | `100,000` / `100,000` | `18.3` | `23.3` | `2.15` | `1.33` | **PASS** |
| `Pass 0 (-O3 no-vec)` | `Fe.sub` | `100,000` / `100,000` | `12.0` | `14.9` | `1.19` | `0.87` | **PASS** |
| `Pass 0 (-O3 no-vec)` | `Fe.choose` | `100,000` / `100,000` | `7.0` | `10.2` | `1.01` | `1.49` | **PASS** |
| `Pass 0 (-O3 no-vec)` | `Fe.mul` | `100,000` / `100,000` | `156.0` | `153.1` | `1.12` | `0.99` | **PASS** |
| `Pass 0 (-O3 no-vec)` | `Fe.same` | `100,000` / `100,000` | `2.7` | `1.9` | `111.37` | `160.02` | **LEAK** |
| `Pass 0 (-O3 default SSE)` | `Fe.add` | `100,000` / `100,000` | `18.3` | `20.0` | `1.52` | `1.29` | **PASS** |
| `Pass 0 (-O3 default SSE)` | `Fe.sub` | `100,000` / `100,000` | `12.0` | `14.8` | `0.72` | `1.10` | **PASS** |
| `Pass 0 (-O3 default SSE)` | `Fe.choose` | `100,000` / `100,000` | `5.2` | `8.4` | `2.14` | `2.79` | **PASS** |
| `Pass 0 (-O3 default SSE)` | `Fe.mul` | `100,000` / `100,000` | `152.8` | `153.2` | `1.55` | `1.60` | **PASS** |
| `Pass 0 (-O3 default SSE)` | `Fe.same` | `100,000` / `100,000` | `2.9` | `2.1` | `17.91` | `7.88` | **LEAK** |
| `Pass 0 (-O2 no-vec)` | `Fe.add` | `100,000` / `100,000` | `18.3` | `23.2` | `1.32` | `1.71` | **PASS** |
| `Pass 0 (-O2 no-vec)` | `Fe.sub` | `100,000` / `100,000` | `12.0` | `14.8` | `0.99` | `0.58` | **PASS** |
| `Pass 0 (-O2 no-vec)` | `Fe.choose` | `100,000` / `100,000` | `7.1` | `10.4` | `1.33` | `0.76` | **PASS** |
| `Pass 0 (-O2 no-vec)` | `Fe.mul` | `100,000` / `100,000` | `152.2` | `153.1` | `0.91` | `1.22` | **PASS** |
| `Pass 0 (-O2 no-vec)` | `Fe.same` | `100,000` / `100,000` | `2.4` | `2.4` | `84.49` | `185.88` | **LEAK** |
| `Pass 0 (-O2 default)` | `Fe.add` | `100,000` / `100,000` | `18.2` | `22.6` | `1.06` | `1.23` | **PASS** |
| `Pass 0 (-O2 default)` | `Fe.sub` | `100,000` / `100,000` | `12.0` | `14.8` | `1.92` | `1.05` | **PASS** |
| `Pass 0 (-O2 default)` | `Fe.choose` | `100,000` / `100,000` | `5.8` | `9.8` | `1.75` | `1.07` | **PASS** |
| `Pass 0 (-O2 default)` | `Fe.mul` | `100,000` / `100,000` | `152.1` | `153.6` | `1.81` | `1.59` | **PASS** |
| `Pass 0 (-O2 default)` | `Fe.same` | `100,000` / `100,000` | `2.9` | `2.0` | `14.22` | `107.08` | **LEAK** |
| `Pass 0 (-O0)` | `Fe.add` | `100,000` / `100,000` | `693.0` | `770.7` | `0.46` | `1.19` | **PASS** |
| `Pass 0 (-O0)` | `Fe.sub` | `100,000` / `100,000` | `596.4` | `667.7` | `1.81` | `0.61` | **PASS** |
| `Pass 0 (-O0)` | `Fe.choose` | `100,000` / `100,000` | `482.4` | `535.9` | `1.67` | `1.90` | **PASS** |
| `Pass 0 (-O0)` | `Fe.mul` | `100,000` / `100,000` | `2906.1` | `2983.1` | `2.29` | `0.96` | **PASS** |
| `Pass 0 (-O0)` | `Fe.same` | `100,000` / `100,000` | `282.1` | `270.6` | `225.02` | `198.28` | **LEAK** |
| `C-Pass 3 (-O3 no-vec)` | `Fe.add` | `100,000` / `100,000` | `18.2` | `19.6` | `0.64` | `1.21` | **PASS** |
| `C-Pass 3 (-O3 no-vec)` | `Fe.sub` | `100,000` / `100,000` | `12.0` | `14.8` | `1.31` | `1.23` | **PASS** |
| `C-Pass 3 (-O3 no-vec)` | `Fe.choose` | `100,000` / `100,000` | `7.0` | `10.3` | `1.41` | `1.32` | **PASS** |
| `C-Pass 3 (-O3 no-vec)` | `Fe.mul` | `100,000` / `100,000` | `153.0` | `154.3` | `0.77` | `1.03` | **PASS** |
| `C-Pass 3 (-O3 no-vec)` | `Fe.same` | `100,000` / `100,000` | `2.9` | `2.1` | `35.20` | `76.53` | **LEAK** |
| `C-Pass 3 (-O3 default SSE)` | `Fe.add` | `100,000` / `100,000` | `18.4` | `19.4` | `1.29` | `1.41` | **PASS** |
| `C-Pass 3 (-O3 default SSE)` | `Fe.sub` | `100,000` / `100,000` | `12.1` | `14.7` | `0.73` | `0.96` | **PASS** |
| `C-Pass 3 (-O3 default SSE)` | `Fe.choose` | `100,000` / `100,000` | `5.1` | `8.6` | `1.41` | `1.72` | **PASS** |
| `C-Pass 3 (-O3 default SSE)` | `Fe.mul` | `100,000` / `100,000` | `154.2` | `153.4` | `1.00` | `1.17` | **PASS** |
| `C-Pass 3 (-O3 default SSE)` | `Fe.same` | `100,000` / `100,000` | `3.8` | `2.8` | `67.09` | `171.06` | **LEAK** |
| `C-Pass 3 (-O2 no-vec)` | `Fe.add` | `100,000` / `100,000` | `18.3` | `19.4` | `1.19` | `0.77` | **PASS** |
| `C-Pass 3 (-O2 no-vec)` | `Fe.sub` | `100,000` / `100,000` | `12.0` | `14.8` | `1.42` | `2.38` | **PASS** |
| `C-Pass 3 (-O2 no-vec)` | `Fe.choose` | `100,000` / `100,000` | `7.0` | `10.4` | `1.43` | `0.91` | **PASS** |
| `C-Pass 3 (-O2 no-vec)` | `Fe.mul` | `100,000` / `100,000` | `152.5` | `154.2` | `1.20` | `1.98` | **PASS** |
| `C-Pass 3 (-O2 no-vec)` | `Fe.same` | `100,000` / `100,000` | `2.9` | `2.4` | `60.37` | `50.24` | **LEAK** |
| `C-Pass 3 (-O0)` | `Fe.add` | `100,000` / `100,000` | `711.5` | `718.4` | `1.76` | `1.58` | **PASS** |
| `C-Pass 3 (-O0)` | `Fe.sub` | `100,000` / `100,000` | `578.6` | `661.7` | `1.51` | `1.31` | **PASS** |
| `C-Pass 3 (-O0)` | `Fe.choose` | `100,000` / `100,000` | `469.4` | `543.4` | `1.42` | `0.92` | **PASS** |
| `C-Pass 3 (-O0)` | `Fe.mul` | `100,000` / `100,000` | `2925.6` | `3020.1` | `0.87` | `0.66` | **PASS** |
| `C-Pass 3 (-O0)` | `Fe.same` | `100,000` / `100,000` | `280.4` | `274.2` | `291.21` | `228.95` | **LEAK** |

## 5. Stage 2 (`Lean -> C -> x86-64 ELF -> Lprog -> Lean`) `mask-u64` Results

Across all three x86-64 binary round-trip passes (`Pass 1..3`) and all three optimization tiers (`-O3`, `-O2`, `-O0`), `mask-u64` preserves 100% bit-exactness and constant-time execution (`max |t| <= 2.62`). At `-O3`, `Fe.sub` (`12.0 -> 12.1` ticks) and `Fe.choose` (`7.0 -> 7.1` ticks) have zero overhead, `Fe.add` (`18.3 -> 20.9` ticks) adds `2.6` ticks (`< 1 ns`) from replacing `cmov` with bitwise mask selection, and 256-bit `Fe.mul` (`156.0 -> 141.0..146.1` ticks) is **6–10% faster** than `Pass 0` because lifted x86-64 `mulq` (`rtMulhu`) lowers more directly to hardware 64×64→128 multiplies than `SecpCt.mulWide`'s four 32-bit half-word products. (Note on `Fe.same` at `-O0`: lifting compiler-generated flag/spill checks around its 3 data branches inflates `-O0` `Fe.same` from `282 -> 603 -> 1,141 -> 2,493` ticks across Passes 1..3 while remaining leaky at `|t| = 53.92..187.22`.)

| Configuration | Function | Diff (`rc=1` / `rc=2`) | TSC Ticks `rc=1` | TSC Ticks `rc=2` | Welch `max \|t\|` (`rc=1`) | Welch `max \|t\|` (`rc=2`) | Verdict |
|---|---|---:|---:|---:|---:|---:|:---:|
| `x64 mask-u64 (-O3) Pass 1` | `Fe.add` | `100,000` / `100,000` | `22.1` | `22.6` | `1.24` | `0.99` | **PASS** |
| `x64 mask-u64 (-O3) Pass 1` | `Fe.sub` | `100,000` / `100,000` | `12.0` | `14.8` | `1.10` | `0.66` | **PASS** |
| `x64 mask-u64 (-O3) Pass 1` | `Fe.choose` | `100,000` / `100,000` | `7.1` | `10.3` | `1.84` | `1.69` | **PASS** |
| `x64 mask-u64 (-O3) Pass 1` | `Fe.mul` | `100,000` / `100,000` | `141.9` | `143.4` | `1.02` | `1.27` | **PASS** |
| `x64 mask-u64 (-O3) Pass 1` | `Fe.same` | `100,000` / `100,000` | `2.7` | `2.4` | `79.76` | `77.72` | **LEAK** |
| `x64 mask-u64 (-O3) Pass 2` | `Fe.add` | `100,000` / `100,000` | `21.7` | `21.7` | `2.12` | `1.31` | **PASS** |
| `x64 mask-u64 (-O3) Pass 2` | `Fe.sub` | `100,000` / `100,000` | `13.1` | `14.8` | `1.19` | `1.54` | **PASS** |
| `x64 mask-u64 (-O3) Pass 2` | `Fe.choose` | `100,000` / `100,000` | `7.1` | `10.3` | `1.40` | `1.92` | **PASS** |
| `x64 mask-u64 (-O3) Pass 2` | `Fe.mul` | `100,000` / `100,000` | `141.0` | `141.7` | `1.35` | `1.03` | **PASS** |
| `x64 mask-u64 (-O3) Pass 2` | `Fe.same` | `100,000` / `100,000` | `2.4` | `2.4` | `58.91` | `53.39` | **LEAK** |
| `x64 mask-u64 (-O3) Pass 3` | `Fe.add` | `100,000` / `100,000` | `20.9` | `21.8` | `1.09` | `0.81` | **PASS** |
| `x64 mask-u64 (-O3) Pass 3` | `Fe.sub` | `100,000` / `100,000` | `12.1` | `14.8` | `1.03` | `1.78` | **PASS** |
| `x64 mask-u64 (-O3) Pass 3` | `Fe.choose` | `100,000` / `100,000` | `7.1` | `16.4` | `1.04` | `1.67` | **PASS** |
| `x64 mask-u64 (-O3) Pass 3` | `Fe.mul` | `100,000` / `100,000` | `146.1` | `146.4` | `0.93` | `0.87` | **PASS** |
| `x64 mask-u64 (-O3) Pass 3` | `Fe.same` | `100,000` / `100,000` | `2.4` | `2.0` | `92.92` | `165.93` | **LEAK** |
| `x64 mask-u64 (-O2) Pass 1` | `Fe.add` | `100,000` / `100,000` | `20.9` | `21.5` | `1.08` | `0.82` | **PASS** |
| `x64 mask-u64 (-O2) Pass 1` | `Fe.sub` | `100,000` / `100,000` | `12.1` | `14.8` | `1.90` | `1.47` | **PASS** |
| `x64 mask-u64 (-O2) Pass 1` | `Fe.choose` | `100,000` / `100,000` | `7.0` | `10.3` | `0.40` | `1.96` | **PASS** |
| `x64 mask-u64 (-O2) Pass 1` | `Fe.same` | `100,000` / `100,000` | `2.3` | `1.9` | `118.05` | `69.56` | **LEAK** |
| `x64 mask-u64 (-O2) Pass 2` | `Fe.add` | `100,000` / `100,000` | `20.9` | `21.7` | `1.59` | `1.40` | **PASS** |
| `x64 mask-u64 (-O2) Pass 2` | `Fe.sub` | `100,000` / `100,000` | `12.1` | `14.8` | `2.46` | `1.78` | **PASS** |
| `x64 mask-u64 (-O2) Pass 2` | `Fe.choose` | `100,000` / `100,000` | `7.1` | `10.2` | `1.40` | `1.94` | **PASS** |
| `x64 mask-u64 (-O2) Pass 2` | `Fe.same` | `100,000` / `100,000` | `2.3` | `1.9` | `99.14` | `267.35` | **LEAK** |
| `x64 mask-u64 (-O2) Pass 3` | `Fe.add` | `100,000` / `100,000` | `21.0` | `21.6` | `0.52` | `1.37` | **PASS** |
| `x64 mask-u64 (-O2) Pass 3` | `Fe.sub` | `100,000` / `100,000` | `12.1` | `14.8` | `1.41` | `2.05` | **PASS** |
| `x64 mask-u64 (-O2) Pass 3` | `Fe.choose` | `100,000` / `100,000` | `7.2` | `10.4` | `1.70` | `1.83` | **PASS** |
| `x64 mask-u64 (-O2) Pass 3` | `Fe.same` | `100,000` / `100,000` | `2.7` | `1.9` | `304.84` | `87.06` | **LEAK** |
| `x64 mask-u64 (-O0) Pass 1` | `Fe.add` | `100,000` / `100,000` | `720.1` | `794.9` | `0.27` | `1.30` | **PASS** |
| `x64 mask-u64 (-O0) Pass 1` | `Fe.sub` | `100,000` / `100,000` | `613.2` | `685.7` | `0.84` | `0.80` | **PASS** |
| `x64 mask-u64 (-O0) Pass 1` | `Fe.choose` | `100,000` / `100,000` | `476.9` | `540.4` | `0.39` | `1.42` | **PASS** |
| `x64 mask-u64 (-O0) Pass 1` | `Fe.same` | `100,000` / `100,000` | `603.4` | `587.1` | `157.58` | `187.22` | **LEAK** |
| `x64 mask-u64 (-O0) Pass 2` | `Fe.add` | `100,000` / `100,000` | `747.6` | `825.7` | `1.39` | `1.40` | **PASS** |
| `x64 mask-u64 (-O0) Pass 2` | `Fe.sub` | `100,000` / `100,000` | `606.0` | `672.9` | `0.48` | `0.89` | **PASS** |
| `x64 mask-u64 (-O0) Pass 2` | `Fe.choose` | `100,000` / `100,000` | `466.2` | `542.2` | `1.23` | `1.39` | **PASS** |
| `x64 mask-u64 (-O0) Pass 2` | `Fe.same` | `100,000` / `100,000` | `1140.6` | `1162.3` | `53.92` | `58.27` | **LEAK** |
| `x64 mask-u64 (-O0) Pass 3` | `Fe.add` | `100,000` / `100,000` | `759.2` | `818.6` | `0.99` | `1.59` | **PASS** |
| `x64 mask-u64 (-O0) Pass 3` | `Fe.sub` | `100,000` / `100,000` | `596.6` | `669.1` | `2.62` | `1.44` | **PASS** |
| `x64 mask-u64 (-O0) Pass 3` | `Fe.choose` | `100,000` / `100,000` | `464.2` | `540.6` | `1.25` | `1.29` | **PASS** |
| `x64 mask-u64 (-O0) Pass 3` | `Fe.same` | `100,000` / `100,000` | `2493.0` | `2464.8` | `61.40` | `65.18` | **LEAK** |

## 6. Stage 2 `ite-u64` (`-O3`, `-O2`, `-O0`) & `naive-bitvec` (`-O3`) Leakage Comparison

1. **`ite-u64` leaks even at `-O3` (`|t| = 34.17..91.41`) and `-O2` (`|t| = 21.47..106.93`)**:
   Reconstructing `cmov` as structured `if cond != 0 then t else f` causes Lean 4's LCNF pipeline to emit a multi-word constructor join-point branch in `Fe.add` and eta-reduce `Fe.choose` to a borrowed pointer-return branch (`if cond then inc_ref(a); return a else inc_ref(b); return b`). Clang `-O2`/`-O3` cannot if-convert either pattern back to `cmov`, leaving a hardware-exploitable branch misprediction side channel that converges immediately at Pass 2/3 (`Fe.add` `-O3` Pass 3: `|t| = 34.17 / 48.36 LEAK`; `Fe.choose` `-O3` Pass 3: `|t| = 73.65 / 90.01 LEAK`). At `-O0`, the leak grows to `|t| = 71.00 .. 477.99 LEAK`.
2. **`naive-bitvec` (`BitVec 64` -> `Fin (2^64)` -> `Nat`) collapses both performance (`1,152x` slower) and secrecy (`|t| = 2,335.27 LEAK`)**:
   Because Lean 4 boxes `Nat >= 2^63` as heap-allocated GMP `mpz` bignums while keeping `Nat < 2^63` as unboxed tagged pointers, 64-bit cryptographic limbs with MSB `1` (50% of random limbs, and `m = 0xFFFF...FFFF` in `Fe.choose`) constantly branch into `lean_nat_big_*` heap allocations, inflating `Fe.add` from `18.3` to **`21,093.2` TSC ticks (`1,152x`)** and `Fe.choose` from `7.0` to **`3,051.6` TSC ticks (`436x`)** with massive timing leakage (`|t| > 1,500`).

| Configuration | Function | Diff (`rc=1` / `rc=2`) | TSC Ticks `rc=1` | TSC Ticks `rc=2` | Welch `max \|t\|` (`rc=1`) | Welch `max \|t\|` (`rc=2`) | Verdict |
|---|---|---:|---:|---:|---:|---:|:---:|
| `x64 ite-u64 (-O3) Pass 1` | `Fe.add` | `100,000` / `100,000` | `16.9` | `18.7` | `36.62` | `60.70` | **LEAK** |
| `x64 ite-u64 (-O3) Pass 1` | `Fe.choose` | `100,000` / `100,000` | `12.8` | `12.9` | `83.12` | `74.24` | **LEAK** |
| `x64 ite-u64 (-O3) Pass 2` | `Fe.add` | `100,000` / `100,000` | `16.9` | `18.4` | `37.66` | `34.32` | **LEAK** |
| `x64 ite-u64 (-O3) Pass 2` | `Fe.choose` | `100,000` / `100,000` | `12.9` | `12.8` | `86.69` | `91.41` | **LEAK** |
| `x64 ite-u64 (-O3) Pass 3` | `Fe.add` | `100,000` / `100,000` | `17.1` | `18.6` | `34.17` | `48.36` | **LEAK** |
| `x64 ite-u64 (-O3) Pass 3` | `Fe.choose` | `100,000` / `100,000` | `12.8` | `13.1` | `73.65` | `90.01` | **LEAK** |
| `x64 ite-u64 (-O2) Pass 1` | `Fe.add` | `100,000` / `100,000` | `16.9` | `18.4` | `26.54` | `32.37` | **LEAK** |
| `x64 ite-u64 (-O2) Pass 1` | `Fe.choose` | `100,000` / `100,000` | `12.7` | `13.0` | `78.88` | `79.75` | **LEAK** |
| `x64 ite-u64 (-O2) Pass 2` | `Fe.add` | `100,000` / `100,000` | `16.9` | `18.6` | `21.47` | `28.73` | **LEAK** |
| `x64 ite-u64 (-O2) Pass 2` | `Fe.choose` | `100,000` / `100,000` | `12.8` | `12.9` | `106.93` | `81.68` | **LEAK** |
| `x64 ite-u64 (-O2) Pass 3` | `Fe.add` | `100,000` / `100,000` | `17.1` | `18.6` | `50.94` | `44.80` | **LEAK** |
| `x64 ite-u64 (-O2) Pass 3` | `Fe.choose` | `100,000` / `100,000` | `12.8` | `12.9` | `86.10` | `76.72` | **LEAK** |
| `x64 ite-u64 (-O0) Pass 1` | `Fe.add` | `100,000` / `100,000` | `678.3` | `740.1` | `119.52` | `109.16` | **LEAK** |
| `x64 ite-u64 (-O0) Pass 1` | `Fe.choose` | `100,000` / `100,000` | `33.4` | `34.4` | `268.21` | `235.21` | **LEAK** |
| `x64 ite-u64 (-O0) Pass 2` | `Fe.add` | `100,000` / `100,000` | `762.6` | `825.4` | `138.75` | `108.70` | **LEAK** |
| `x64 ite-u64 (-O0) Pass 2` | `Fe.choose` | `100,000` / `100,000` | `100.0` | `103.5` | `425.25` | `477.99` | **LEAK** |
| `x64 ite-u64 (-O0) Pass 3` | `Fe.add` | `100,000` / `100,000` | `834.7` | `884.7` | `71.00` | `85.22` | **LEAK** |
| `x64 ite-u64 (-O0) Pass 3` | `Fe.choose` | `100,000` / `100,000` | `174.4` | `169.1` | `428.53` | `420.48` | **LEAK** |
| `x64 naive-bitvec (-O3) Pass 1` | `Fe.add` | `100,000` / `100,000` | `21093.2` | `21097.2` | `1921.46` | `2335.27` | **LEAK** |
| `x64 naive-bitvec (-O3) Pass 1` | `Fe.choose` | `100,000` / `100,000` | `3051.6` | `3050.2` | `1645.19` | `1560.41` | **LEAK** |
