# Ironwood

A copy, kept here for now, of the first files of what is to be a repository of its own: Zcash's Ironwood pool
in Lean 4 (the Pasta curves, the Orchard protocol and a Halo 2 prover), for Winnow to hold shielded Zcash with
nothing but Lean in what ships. It is its own Lake package and depends on no other; `LeanApp` requires it by
path, and `Lean/` does not know it is here.

What exists is a benchmark. Before a prover and a block scanner are built in Lean, it measures what the
arithmetic under them costs once compiled, on whatever device runs it.

| Path | What it is |
|---|---|
| `PastaCt/Word.lean` | Word arithmetic that does the same work whatever the numbers are: `Lean/SecpCt/Word.lean`, copied so this package stands alone, with little-endian reads and writes added. |
| `PastaBench/` | Candidate arithmetic, none of it proved and none of it used by the wallet: both Pasta fields in Montgomery form in four layouts (`Field.lean`), Vesta with a bucket-method multi-scalar multiplication and a constant-time ladder (`Curve.lean`), a radix-2 FFT (`Fft.lean`), and the benchmark (`Run.lean`). |
| `ZcashBench.lean` | `zcash-bench`: the checks, then the timings; `--quick` shortens the timings. |
| `native/`, `PastaBench/Native.lean`, `ZcashBenchNative.lean` | The same routines in C, each held to its Lean counterpart and then timed: `native/build && .lake/build/bin/zcash-bench-native`. For the comparison only; nothing imports it, and no build of the app meets the C. `native/count-cells` runs the benchmark with a count of the cells its curve code allocates, by function. |
| `scripts/pasta-constants` | Every constant the Lean states, derived with the Python standard library and none of the Lean code. |

The multiplication the curve and the FFT use is on the processor's widening multiply. Lean has no operation
for the high word of a product, so `PastaCt.mulHi` and `PastaCt.mulAddHi` give compiled code one C expression
each (`@[extern c inline]`, over `unsigned __int128`), with the four 32-bit products as their definition; no C
file is involved, and the 32-bit and 64-bit layouts built from Lean's own operations are still timed beside it.
On an Apple M5 Max, one core: a multiplication 26 ns on 32-bit limbs and 14 on the widening multiply; with the
field operations inlined and the running value of each loop kept in place, the ladder 164 µs to 76, a
2,048-point multi-scalar multiplication 26.5 ms to 12.6, and the projection for a two-action proof 2.5 s to
1.5. The same routines in C: 61 µs, 9.8 ms and 0.75 s; and an FFT of 2^14 in 1.3 ms against Lean's 9.7, which
is the widest gap left.

Each routine is first checked against a slower, plainer one (products against `Nat`, the ladder against
double-and-add, the bucket method against separate multiplications, the FFT against Horner's rule), and nothing
is timed if a check fails.

The app runs the same function two ways: Settings → About → Zcash speed test, in any build, which shows the
lines and offers them to copy; and a Debug build launched with `WINNOW_ZCASH_BENCH=1`, which writes them to
standard error after `[zcash-bench]`. Neither uses a key or the network.

From this directory:

```bash
lake build && .lake/build/bin/zcash-bench
```
