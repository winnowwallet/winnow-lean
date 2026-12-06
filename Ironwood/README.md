# Ironwood

A copy, kept here for now, of the first files of what is to be a repository of its own: Zcash's Ironwood pool
in Lean 4 (the Pasta curves, the Orchard protocol and a Halo 2 prover), for Winnow to hold shielded Zcash with
nothing but Lean in what ships. It is its own Lake package and depends on no other; `LeanApp` requires it by
path, and `Lean/` does not know it is here.

What exists is a benchmark. Before a prover and a block scanner are built in Lean, it measures what the
arithmetic under them costs once compiled, on whatever device runs it.

| Path | What it is |
|---|---|
| `PastaCt/Word.lean` | 64-bit limb and little-endian helpers (`Lean/SecpCt/Word.lean`, copied so this package stands alone, with little-endian reads and writes added); keeps branchless `mask`/`select` for modular reduction. |
| `PastaBench/` | Candidate arithmetic, none of it proved and none of it used by the wallet: both Pasta fields in Montgomery form in four layouts (`Field.lean`), Vesta in Jacobian coordinates with a bucket-method multi-scalar multiplication and limb-based double-and-add (`Curve.lean`), a radix-2/4 FFT (`Fft.lean`), and the benchmark (`Run.lean`). |
| `ZcashBench.lean` | `zcash-bench`: the checks, then the timings; `--quick` shortens the timings. |
| `native/`, `PastaBench/Native.lean`, `ZcashBenchNative.lean` | The same routines in C, each held to its Lean counterpart and then timed: `native/build && .lake/build/bin/zcash-bench-native`. For the comparison only; nothing imports it, and no build of the app meets the C. |
| `scripts/pasta-constants` | Every constant the Lean states, derived with the Python standard library and none of the Lean code. |

The multiplication the curve and the FFT use is on the processor's widening multiply. Lean has no operation
for the high word of a product or a 64-bit carry/borrow, so `PastaCt.mulHi`, `PastaCt.mulAddHi`,
`PastaCt.adcHi`, and `PastaCt.sbbHi` give compiled code one C expression each (`@[extern c inline]`, over
`unsigned __int128`), with the four 32-bit products and `carryOf`/`borrowOf` as their definitions; no C file is
involved, and the 32-bit and 64-bit layouts built from Lean's own operations are still timed beside it.

### Why no constant-time ladder

`Ironwood` uses a single Jacobian representation (`Jac.mul`) for scanning, generator folding, and MSM, with no
separate constant-time projective ladder (`Proj.mulCt`):

1. **Threat model (sandboxed iOS GUI wallet).** Winnow is an interactive mobile app, not a signing server or
   multi-tenant host. Spends are triggered by human taps and broadcast over noisy networks, with no remote
   timing oracle, and iOS isolates co-resident apps from high-resolution timing or cache probing.
2. **Compiler reality.** Branchless Lean source (`if`-free `mask`/`select`) compiled through C and Clang/LLVM
   does not guarantee branchless ARM64 machine code without inspecting generated assembly on every compiler and
   target update.
3. **Simplicity and scanning speed.** Dropping the complete projective ladder removes a duplicate curve
   representation and raises scanning throughput on M5 Max from ~12,121 to **18,265** trial decryptions/s on
   one core (**181,172/s** across 18 cores). Branchless selection in `canon`/`subCore` is kept purely for ARM64
   branch-prediction speed on uniform field elements.

If Ironwood is ever extracted for a server/library threat model or prepared for an external side-channel audit,
a constant-time ladder with assembly verification can be added then.

### Benchmarks: 0.9.37 Baselines vs. Post-Optimization

The 0.9.37 Zcash speed test on **iPhone 17 Pro Max (6 cores)** ran close to the **Apple M5 Max** baseline and
confirmed the arithmetic is fast enough to proceed in Lean without native routines. Subsequent Lean
optimizations—128-bit `adcHi`/`sbbHi` carries, `UInt64`-limb exponentiation and Jacobian scalar
multiplication without `Nat` (`Fp.inv`, `Fq.inv`, `Fq.sqrt?`, `Jac.mul`), an in-place radix-2/4 `USize` FFT
(`uget`/`uset`/`uswapAt` with zero per-butterfly cell allocations), and using `Jac.mul` for scanning—closed the
7× FFT gap down to ~1.28× of C, more than doubled single-core scanning throughput vs. 0.9.37, and brought the
projected two-action proof to `0.8 s` on one M5 Max core:

| Operation | 0.9.37 iPhone 17 Pro Max (6 cores) | 0.9.37 M5 Max | Post-opt M5 Max (18 cores) | C (`zcash-bench-native`, M5 Max) |
|---|---|---|---|---|
| Field multiply (32-bit / 64-bit / wide / MontX) | 34.3 / 45.3 / 26.2 / 17.1 ns | 14.0 ns (`MontX`) | 27.8 / 23.0 / 13.6 / 14.8 ns | 9.6 ns (in-loop) |
| Field add (allocating / in place) | 10.3 ns / 7.0 ns | 7.6 ns | 7.8 ns / 4.6 ns | 1.2 ns (in-loop) |
| Scalar mul, 256-bit (scanning) | 87.8 µs (`Proj.mulCt`) | 75 µs (`Proj.mulCt`) | 41.2 µs (`Jac.mul`) | — |
| Double-and-add (255 bits, `Jac.mul`) | 75.8 µs | 71 µs | 40.2 µs | 35.8 µs |
| Trial decryptions/sec (1 core / all cores) | 7,159 / 17,182 | 8,000 (1 core) | 18,265 / 181,172 | — |
| MSM, 2,048 points (1 core) | 15.2 ms | 12.6 ms | 11.3 ms | 9.63 ms (`9632.3 µs`) |
| MSM threads (multi-core wall / speed-up) | 2: 18.1 ms (1.6×), 4: 22.9 ms (2.6×), 6: 28.3 ms (3.2×) | — | 2: 11.8 ms (1.9×), 4: 11.9 ms (3.7×), 18: 22.3 ms (9.1×) | — |
| FFT (2¹⁴ points) | 9.81 ms (9810.5 µs) | 9.7 ms | 1.65 ms (1653.7 µs) | 1.30 ms (1296.7 µs) |
| Projected 2-action proof (1 core) | 1.6 s (55 MSMs 837.1 ms, 4,096 folds 310.7 ms, 50 FFTs 490.5 ms) | 1.5 s | 0.8 s (55 MSMs 622.7 ms, 4,096 folds 164.8 ms, 50 FFTs 82.6 ms) | 0.74 s |

**Verdict (0.9.37):** fast enough on iPhone 17 Pro Max to proceed in Lean without native routines.

Each routine is first checked against a slower, plainer one (products against `Nat`, `Jac.mul` against
`Jac.mulNat`, the bucket method against separate multiplications, the FFT against Horner's rule), and nothing
is timed if a check fails.

The app runs the same function two ways: Settings → About → Zcash speed test, in any build, which shows the
lines and offers them to copy; and a Debug build launched with `WINNOW_ZCASH_BENCH=1`, which writes them to
standard error after `[zcash-bench]`. Neither uses a key or the network.

From this directory:

```bash
lake build && .lake/build/bin/zcash-bench
```
