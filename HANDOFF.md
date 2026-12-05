# Handoff, 2026-12-05

For whoever picks this work up on another computer, person or agent. It says where everything is, what is
waiting on whom, how to build, test and release, what was measured, and what is left. Everything it refers to is
pushed; nothing needed is on the first computer only, except the two things under "Left on the first computer".

This file lives only on the branch `handoff`. Do not merge it into `main`: delete it when you no longer need it.

## Where everything is

| Ref | What it is | State |
|---|---|---|
| tag `v0.9.37`, branch `release/0.9.37` (`8146661`) | The TestFlight build 0.9.37 (45): `v0.9.36` plus four commits, listed below | Shipped to the internal TestFlight group, "Ready for beta testing" |
| branch `handoff` | `release/0.9.37` plus this file and `Ironwood/native/count-cells` | Continue from here, or from `release/0.9.37` |
| branch `pqsb/locks`, PR [#153](https://github.com/winnowwallet/winnow-lean/pull/153) into `main` | Quantum-safe locks, the lock fix, `main` merged in | Open, mergeable. One check fails on a flaky journey (below). Merging is the owner's call |
| `main` (`c2c8333`) | Has the beta-feedback workflow (PR #154, merged). Has neither locks nor Zcash | |
| branch `zcash/integration` | Another session's working branch, and it moves. Has the locks (copies of the first two locks commits) but **not** the lock fix and **not** the faster arithmetic | Not ours: do not push to it without asking |
| branch `ci/beta-feedback` | Merged as #154 | Can be deleted |

`release/0.9.37` is the only branch that has everything together. The four commits on top of `v0.9.36`:

1. `9bfc995` the Zcash speed test on the processor's widening multiply (all of `Ironwood/`'s changes).
2. `dfdc130` the lock fix, from `pqsb/locks` `1f1c82b`.
3. `3e1bccb` the beta-feedback workflow and script, from `main` `c2c8333`.
4. `8146661` the What to Test notes for 0.9.37.

It leaves out what `zcash/integration` gained after `v0.9.36` (a Zcash peer connection, then a gRPC client):
that work had not shipped and belongs to the other session.

## Waiting on

1. **The owner runs the Zcash speed test on a phone** (Settings → About → Zcash speed test, plugged in, not in Low
   Power Mode) and sends a screenshot of its last lines, headed "In short", through TestFlight's Share Beta
   Feedback, with the copied results pasted into the comment. Read it with `scripts/beta-feedback pull` (next
   section). No phone has run this arithmetic yet: every figure below is one Mac.
2. **The owner's stuck lock.** A level-80 lock made in 0.9.34 sat on "Looking through the chain…". With 0.9.37
   it should show its address by itself within seconds once the wallet is synced. Not confirmed on a phone.

## Reading beta feedback on a new computer

`scripts/beta-feedback pull` starts the workflow `.github/workflows/beta-feedback.yml`, waits, downloads the one
sealed file it uploads and opens it under `build/beta-feedback/<time>/` (`index.md` is the page to read). It
needs `gh` signed in with access to the repository, `python3` and `openssl`.

It also needs the passphrase that seals the file. That exists in two places only: the first Mac's Keychain
(service `winnow-beta-feedback`, account `BETA_FEEDBACK_PASSPHRASE`) and the repository's secret of that name,
which cannot be read back. On a new computer, one of:

- `scripts/beta-feedback setup --rotate` makes a new passphrase there (that Mac's Keychain and the repository's
  secret). The first Mac then cannot open files sealed after that. This is the simple way.
- The owner copies the old one across themselves and sets it as `BETA_FEEDBACK_PASSPHRASE` in the environment.

The repository is public. What testers send is not: never commit `build/beta-feedback/`, never paste a tester's
photo, comment or device into an issue, a commit or this file, and never print or write down the passphrase.

So far there has been one submission, from build 42: a screenshot of the stuck lock, no comment. The workflow
reads screenshot feedback only, not crash feedback.

## Building, testing, releasing

Lean 4.35.0 through elan (`lean-toolchain` in each package). Four Lake packages: `Lean/` (the wallet's core and
its tests), `Ironwood/` (the Zcash arithmetic benchmark), `Zcash/` (Zcash's peer protocol), `LeanApp/` (the app,
on LeanNative). A first build of `Lean/` takes minutes.

```bash
cd Ironwood && lake build && .lake/build/bin/zcash-bench            # 24 checks, then timings; --quick is short
cd Ironwood && native/build && .lake/build/bin/zcash-bench-native   # the same routines in C, 15 checks
cd Ironwood && native/count-cells --quick                           # cells the curve code allocates, by function
cd Lean && lake build && .lake/build/bin/pqsb-test && .lake/build/bin/io-test
cd LeanApp && lake build records-test multisig-app-test ledger-transport-test backend-test cloud-backup-test device-sync-test journeys
scripts/check-core && scripts/check-proofs && scripts/check-shell-names
scripts/ci-regtest backend      # needs the pinned Bitcoin Core: scripts/install-bitcoin
scripts/journeys --wire         # all the UI journeys, headless, about seven minutes
python3 -m unittest discover -s scripts/tests
```

On `release/0.9.37` these passed on the first Mac: records-test 2,112, multisig-app-test 871,
ledger-transport-test 23, cloud-backup-test 315, device-sync-test 238, backend-test 514, zcash-test 52, the
scripts' 60 tests, 28 journeys, and the three checkers. CI passed on every job for `8146661`.

To release: push the branch; `gh workflow run ci.yml --ref <branch>` and wait for it to pass (the release
requires a passing CI run that is not a pull request's, on the same commit); then an annotated tag
`vX.Y.Z` with the message `Winnow X.Y.Z` on that commit, pushed. `release.yml` builds, uploads to the internal
TestFlight group and sets What to Test from `docs/testflight-what-to-test.txt`, which must stay under 4,000
characters after the runner adds one line about the peer list. The next free version is 0.9.38.

Tests that fail now and then without a cause in the change, seen on several branches: `device-sync-test`
"looking again changes nothing"; `backend-test` "payment race, Background"; the journey
`ledgerPairVerifySpend`; a simulator timeout launching `createReceiveSendConfirm`. A re-run has passed each time.

## The Zcash arithmetic: what was done and measured

There is no prover or scanner yet. `Ironwood/` is a benchmark of the arithmetic they will rest on, and a
projection from estimated operation counts that leaves out the quotient's arithmetic.

Apple M5 Max, one core, least of three interleaved runs:

| | Lean before | + widening multiply | + field operations inlined, values kept in place | The same in C |
|---|---|---|---|---|
| Field multiplication | 26 ns | 14.2 ns | 14.0 ns | 9.7 ns |
| Field addition | 7.8 ns | 7.7 ns | 7.6 ns | 1.0 ns |
| Constant-time ladder, 256 bits | 164 µs | 94 µs | 75 µs | 61 µs |
| Multi-scalar multiplication, 2,048 points | 26.5 ms | 15.9 ms | 12.6 ms | 9.7 ms |
| FFT, 2^14 points | 11.3 ms | 9.8 ms | 9.7 ms | 1.3 ms |
| Double-and-add, 255 bits | 118 µs | 81 µs | 71 µs | 36 µs |
| Trial decryptions a second | 4,440 | 6,860 | 8,000 | not built |
| Two-action proof, projected | 2.5 s | 1.7 s | 1.5 s | 0.75 s |

What the changes are, all in `9bfc995`:

- **The widening multiply.** Lean has no operation for the high word of a 64-bit product. `PastaCt.mulHi` and
  `PastaCt.mulAddHi` (`Ironwood/PastaCt/Word.lean`) give compiled code one C expression each through
  `@[extern c inline]`, over `unsigned __int128`, with the Lean built from four 32-bit products as their
  definition. No C file is involved, so the app's Xcode build takes them unchanged (CI built Debug and Release
  with them). `MontX` in `PastaBench/Field.lean` is the multiplication on them, and is now the default.
- **Inlining.** `Fp.add`, `sub`, `mul` and the `Fq` ones are `@[inline]`, so a point operation works on words
  and makes its three coordinates at the end.
- **Values kept in place** (`PastaBench/Curve.lean`, see its header). A compiled operation writes into the cells
  of one argument when nothing else holds them and allocates otherwise. The argument that is only read is marked
  `@&`, loops pass their running value in the other place, the ladder uses `Proj.addIf`, and `Jac.addMixed`
  doubles `q`, not `p`, in its same-point branch. The curve code's allocations fell from 1,236,971 cells to
  117,161 over one quick run, and that was worth 2 to 6 percent.
- **The C** (`Ironwood/native/pasta_native.c`, `PastaBench/Native.lean`, `zcash-bench-native`) is for the
  comparison only. Nothing the app imports reaches it.

What this showed:

- Calling a C multiplication once per operation (13.1 ns) is no better than the inline expression (14.2 ns).
- Allocation is not what separates Lean from C: Lean's allocator costs a few nanoseconds a cell.
- On curve work Lean is now within 1.2 to 1.3 times of C. The FFT is 7 times slower and nothing here touched it;
  the cause is in Lean's arrays and loops and has not been found.
- `Fq` inversion (25 µs) and the square root barely moved when the multiplication halved, and double-and-add is
  2 times slower than C. Both loops test bits of a `Nat` exponent or scalar; that is the suspect, unmeasured.
- Whether compiled code stays free of branches on secrets has not been looked at.

The owner's verdict so far: fast enough to go on in Lean without native routines, pending a phone.

### lean-unique

The owner's uniqueness checker, <https://github.com/posix4e/lean-unique>, pinned to Lean 4.36.0. It was run
on a copy of `Ironwood/` with `lean-toolchain` set to 4.36.0, a `[[require]] name = "unique"` by path, `import
Unique` in `Curve.lean`, `@*` on the three coordinates of `Jac` and `Proj`, and `@*` on the parameter each
operation reuses and on its result. `Ironwood/` itself does not depend on it.

It named the ladder (a new point every bit) and the bucket method's running sums. It could not name the
largest one, `Jac.addMixed` (three cells every call): every contract held there, and the reuse failed because
the point was still holding its coordinates when their cells were tested. `native/count-cells` found that.
On the fixed code it still reports the loops that start from the constant identity, a result it cannot promise
is unique, and loop state it cannot follow, so it cannot be a build gate here without `claim%`.

## What is left, in the order I would take it

1. **Read the phone's results** when they come, put them beside the Mac's in `Ironwood/README.md`, and settle
   whether it is fast enough.
2. **Bring the lines together.** `main` needs #153 (the owner's call). `zcash/integration` needs `9bfc995` and
   `dfdc130`, or a merge of `release/0.9.37`; ask the session working there before touching it. Until then every
   build has to be assembled by hand as 0.9.37 was.
3. **The FFT in Lean**, then exponentiation without `Nat`, then carries in `add` and `sub` (Lean rebuilds a
   carry from top bits where C uses the flag). None is needed before a real prover says so.
4. **Locks.** Confirm the fix on a phone; collect "Its search, on this device" for each level, which is still
   unmeasured on a phone; the list under "Open" in `docs/quantum-safe-locks.md`. A kernel on the processor's
   SHA-256 instructions for the search was considered and set aside by the owner.
5. **The flaky tests** above: a release can cost a re-run.
6. **Small things.** Crash feedback is not fetched by the workflow. `ci/beta-feedback` can be deleted.

## What the owner has asked for

- Commit and push only when asked. Never merge a pull request or turn on auto-merge unless asked.
- No attribution lines in commit messages or pull request descriptions.
- Nothing copied from `EspressoSystems/PQSB`: it has no license. Locks stay off mainnet in this version.
- What ships is Lean. The two inline C expressions went into 0.9.37's speed test with the owner's go-ahead to
  ship it; whether they stay is theirs to say.
- No telemetry was added: results come back through TestFlight feedback.
- Do not sign in, enter credentials or create secrets on the owner's behalf without their say.

## Left on the first computer

- The passphrase in its Keychain (see "Reading beta feedback").
- Decrypted copies of the one feedback submission, under a git-ignored `build/beta-feedback/`. Nothing in them
  is needed.

A local branch `zcash/wide-multiply` there has no commits of its own and was never pushed.
