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
| `PastaBench/` | Candidate arithmetic, none of it proved and none of it used by the wallet: both Pasta fields in Montgomery form in two limb layouts (`Field.lean`), Vesta with a bucket-method multi-scalar multiplication and a constant-time ladder (`Curve.lean`), a radix-2 FFT (`Fft.lean`), and the benchmark (`Run.lean`). |
| `ZcashBench.lean` | `zcash-bench`: the checks, then the timings; `--quick` shortens the timings. |
| `scripts/pasta-constants` | Every constant the Lean states, derived with the Python standard library and none of the Lean code. |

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
