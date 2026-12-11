# The curve code as compiled, lifted back into Lean

`Lean/SecpCt` is proved against the curve as specified, and those proofs are about the source. This package
starts from the other end: it takes the machine code the compiler makes of `SecpCt`, turns it into Lean, and
states, as theorems the kernel checks, that the lifted code computes what the source says. It does so twice:

- **arm64**, for the code as the iOS app's compiler makes it, with DeepMind's arm64 model and verified
  decompiler ([google-deepmind/code-verification](https://github.com/google-deepmind/code-verification),
  `arm64-semantics/`). Everything up to [Silo](#silo) is about this.
- **x86-64**, for the image a Silo enclave attests to, byte for byte, with Verified-zkEVM's
  [machine-checked](https://github.com/Verified-zkEVM/machine-checked). This is `X64/`, a Lake project of
  its own (machine-checked pins Lean 4.36.0-rc2), and the first part of [Silo](#silo).

Nothing here ships, and neither `Lean/` nor `LeanApp/` requires it.

## What you can and cannot reproduce from a clone

From a clone of this repository alone you can read the Lean statements, the scripts, the round-trip outputs
under `roundtrip/` and the timing summaries. You cannot build either Lake project or check a lift certificate
([winnow-lean#167](https://github.com/winnowwallet/winnow-lean/issues/167)):

- the lifted Lean of the attested `Fe.add` and `Fe.sub` and the objects it is checked against are gitignored
  (`obj/`, `census/`, `WinnowAsm/Generated/`, `X64/SiloAsm/FeAdd*`, `X64/SiloAsm/FeSub*`, `*.elf`, `*.o`), so
  they have to be made again with the steps below;
- the x86-64 half needs a checkout of Silo, which is private, machine-checked with the local `lock`-prefix
  patch, and the Linux build of Lean; the arm64 half needs Xcode and code-verification;
- no CI builds this branch.

The census files this page cites (`census/*.md`) are not in the repository either ([winnow-lean#168](https://github.com/winnowwallet/winnow-lean/issues/168)).

## Running it

It needs Xcode, the iOS build's staged C (`PREPARE_ONLY=1 scripts/build-ios Debug` writes
`LeanApp/ios/build/lean-c`), and a checkout of code-verification beside this repository with its Lean
libraries and tools built:

```sh
git clone https://github.com/google-deepmind/code-verification ../code-verification
cd ../code-verification/arm64-semantics
lake -d ProofLib build Iris ProofLibSolvers ProofLibBV ProofLib VDec        # about ten minutes
cargo build --release --locked --manifest-path tools/Cargo.toml \
  --bin rust-obj2lean --bin arm64-decompile --bin bv-smt
```

Then, from `LeanAsm/`:

```sh
scripts/objects   # SecpCt compiled as Xcode compiles it, and as ELF for the lifter (obj/)
scripts/lift      # machine code -> Lean (WinnowAsm/Generated/), and how much of SecpCt lifts (census/)
lake build        # the kernel checks each lift against its bytes, and WinnowAsm/FieldMatch.lean
```

`scripts/asmdiff.py A.o B.o` compares two objects function by function (Mach-O or ELF).

For Silo's image it needs Silo checked out at `e52931f` and built beside this repository (`lake build && lake build mkimage mini-print` in `../silo`, which also fetches silo-os), the x86-64 Linux build of Lean 4.35.0 unpacked at `~/.elan/cross/lean-4.35.0-linux` (off x86-64 Linux, or `SILO_LINUX_TOOLCHAIN`), LLVM's `objdump` and `nm` on `PATH` (for `--x86-asm-syntax=att`), and a checkout of machine-checked at `3163393` beside this repository with its tool built:

```sh
git clone https://github.com/Verified-zkEVM/machine-checked ../machine-checked
(cd ../machine-checked && lake exe cache get && lake build decompile)   # 1.8 GB with its dependencies
```

Then, from `LeanAsm/`:

```sh
EXPECT_BZIMAGE_SHA256=9f5b2c23382b54065eafef2177b7a988b8e79185b226314cb9cafb965a26fc0a scripts/silo-image --check
scripts/lift-silo-x64        # the image -> Lprog and Lean (X64/SiloAsm/Fe{Add,Sub}), and census/silo-x64.md
(cd X64 && lake build)       # the kernel checks each lift, and X64/SiloAsm/Fe{Add,Sub}Match.lean
```

## What is in the Lean

`scripts/lift` writes, for each function it is asked for, a module such as
`WinnowAsm/Generated/FeaddDecomp.lean`:

- the function's bytes, block by block, and its control flow;
- `feadd_decompiled`, checked by the kernel with `decide`: the intermediate form the rest is built on is what
  DeepMind's arm64 model says those bytes do;
- each block as a plain Lean function on `BitVec 64` (`feaddMonadicHighFuelBlk5` is the arithmetic of
  `Fe.add`: 57 instructions as 57 `let`s), with loads, stores and calls as effects, and a proof that this
  readable form is the intermediate form.

`WinnowAsm/FieldMatch.lean` holds that against the source:

- `feadd_block_eq`: for every `a` and `b`, the arithmetic block of the compiled `Fe.add`, given their eight
  words, stores exactly the four words of `SecpCt.Fe.add a b` at offsets 8 to 40 of the result and returns it.
- `fesub_block_eq`: the same for `Fe.sub`.

Changing either statement to something false (`Fe.add b b`) makes the proof fail with a counterexample.

## What was found (8 December 2026)

Xcode 27.2 (Apple clang 21.0.0), Lean 4.35.0, code-verification at `4cdd81c`.

**The app's curve code is not the code the tests run.** Lake compiles Lean's C with `-DNDEBUG`; the Xcode
project does not, so every assertion in `lean.h` (`lean_to_ctor`, `lean_ctor_get_uint64`, ...) is live in
the app, and Apple clang's outliner then cuts the result into shared fragments. `scripts/objects` reproduces
Xcode's simulator objects byte for byte (7 of 7), so its device objects are what Xcode makes.

| SecpCt, arm64, Apple clang -O3 | instructions | conditional branches | assertion call sites |
| --- | ---: | ---: | ---: |
| as the app is built (no `NDEBUG`) | 32,210 | 4,134 | 706 |
| with `-DNDEBUG`, as Lake builds the tests | 16,697 | 1,795 | 0 |

`Fe.add` is 278 instructions with 53 conditional branches and 24 outlined fragments as the app is built, and
84 instructions with 4 branches with `NDEBUG`. The extra branches read an object's header, not its words, so
this is not by itself a leak; it is twice the code, none of it covered by `secpct-test`, and a shape no tool
lifts whole.

**How much lifts.** With `NDEBUG`: 218 of 220 functions, 97.8% of the instructions (`census/ndebug.md`). The
two that do not are `mulRow` and its boxed form, which take arguments on the stack. As the app is built: 678
pieces, 85 of which do not lift, and a function's meaning is spread over fragments that hand each other
flags and registers outside the calling convention (`census/ship.md`).

**What the lifted code shows about timing**, for `Fe.add`, `Fe.sub`, `Fe.choose` and `Fe.mul` with `NDEBUG`:

- Every conditional branch tests the reference count at offset 0 of an argument or the low bit of a pointer.
  None tests a word of a field element. The arithmetic is one straight line.
- `select`'s mask-and-combine became `csel` on flags in `Fe.add` (no branch), and NEON in `Fe.choose`.
- `Fe.choose` keeps the elements' words on the stack across the call to the allocator, and does not clear them.
- No `udiv` or `sdiv` anywhere in SecpCt. Its multiplications are `umull` and `umaddl` (32 x 32 -> 64): the
  compiler did not turn `mulWide` into `mul` and `umulh`.
- Nothing in this repository or in LeanNative sets the processor's data-independent-timing bit (DIT), which is
  what Apple asks of constant-time code before it relies on these instructions' timing.

## Silo

Silo's co-signer is where this matters most: it holds a key inside a Nitro Enclave and signs on request, which
is the use `SECURITY.md` says the timing has to hold for. An attestation's measurements name the bytes that
run, so a statement about those bytes is a statement about the enclave.

### The image an enclave attests to (9 December 2026)

Silo at `e52931f` (silo-os `c05654d`, winnow `f0ada0b`), Lean 4.35.0 (clang 23.1.0), machine-checked at `3163393`.

**Which bytes.** The measurements that count are those of the image Silo's CI builds on x86-64 Linux. There
silo-os's `build-bare` links the objects Lake built: Lean's clang, `-O3 -DNDEBUG -fPIC`, for
`x86_64-unknown-linux-gnu`. On any other host `build-bare` compiles the same C again with other flags (`-O2`,
not position-independent), and that is a different image. `scripts/silo-image` runs `build-bare` with that one
compile replaced by Lake's Linux command, on this Mac, and the result is CI's:

| | this Mac | Silo's CI, run 45054783871 |
| --- | --- | --- |
| `silo-signer.bzImage`, SHA-256 | `9f5b2c23…5a26fc0a` | `9f5b2c23…5a26fc0a` |
| PCR0, regtest | `2e5e2ab2…cc437aa7` | `2e5e2ab2…cc437aa7` |
| PCR0, signet | `7a933fe3…d0754bd0` | `7a933fe3…d0754bd0` |
| PCR0, mainnet | `124ebc70…cc3e2b8e` | `124ebc70…cc3e2b8e` |

(The PCRs are from silo-os's `build-eif` run on `obj/silo-x64/ci`.) `obj/silo-x64/sym` is the same link
without `--strip-all`: its three loaded segments are the stripped image's, byte for byte, and it has the
symbol table a lifter needs.

One thing had to be told to the build to get there. silo-os compiles its own runtime C without `NDEBUG`, so
`lean.h`'s assertions are in seven of its objects, and each names `lean.h` by the path it was read from:
`/home/runner/.elan/toolchains/…/lean.h` is in the image. **The image, and so its measurements, depend on the
home directory of whoever builds it.** Built from this Mac's home directory it came out two bytes longer, with
another hash.
`scripts/silo-image` maps the path (`CI_HOME`); anyone else checking an attestation against a build of their
own has to do the same until silo-os stops the path from getting in.

**What the curve code is.** `SecpCt` in the image is 99 functions (`census/silo-x64.md`):

| SecpCt in the attested image | |
| --- | ---: |
| instructions | 16,021 |
| conditional jumps | 1,990 |
| calls | 1,200 |
| vector (SSE) instructions, in 6 functions | 68 |
| `lock`-prefixed instructions (atomic reference counts) | 125 |
| divisions | 0 |

**How much lifts.** machine-checked lifts the whole image, 6,873 functions, to its Lprog in ten seconds. Its
x86-64 decoder reads a function from the start and stops at the first instruction it does not know. Out of the
box it stopped on `0xF0` (`lock dec` / `lock sub`, Lean's inlined atomic reference-count decrement) in 35 of
the 99 curve functions and on SSE in 6 (58 of 99 read whole, 87.1% of their bytes). With the local `0xF0`
`lock`-prefix support in `MachineChecked/X86/Lift/Instr.lean` (single-threaded memory read-modify-write),
whole-image decode aborts drop from 9,735 to 337 (this reproduces, commands in [winnow-lean#168](https://github.com/winnowwallet/winnow-lean/issues/168); the census files are not in the repository, and the patch has no
tests) and `SecpCt` lifts **93 of 99 functions whole (98.6% of
57,456 bytes)** on the attested `sym` image — leaving only the 6 SSE-vectorized functions (`Fe.ofWord`,
`Fe.isZero`, `Fe.choose`, `Sc.isZero`, `Sc.neg`, `Sc.negIf`). Compiling `SecpCt` without vector instructions
(`obj/silo-x64/int`, `-mno-implicit-float -fno-vectorize -fno-slp-vectorize`) lifts **99 of 99 functions
whole (100.0%, 0 unread bytes of 57,467)**.

**What is proved.** `Fe.add` and `Fe.sub` are read whole. For each, `scripts/lift-silo-x64` cuts the
function's bytes out of the image (`Fe.add` is the 430 bytes at `0x10149b0`), has machine-checked write its
lift as a Lean term, and the kernel checks that the term is what the lift computes from those bytes
(`FeAdd.f0_eq`). Then, in `X64/SiloAsm/`:

- `feadd_unique`: from the function's entry, with `a`'s object at `rdi`, `b`'s at `rsi` with a reference
  count of one, and both objects apart from the stack, the function returns to its caller with `rax` = `b`'s
  object, that object holding the four words of `SecpCt.Fe.add a b`, the six registers it saved as they were,
  and every byte of memory outside the 48 below the return address and the four words written as it was.
- `fesub_unique`: the same for `SecpCt.Fe.sub`.

`SecpCt` here is winnow's source at the commit Silo pins, read from Silo's own checkout of it. These are
statements about the whole function on that path (prologue, loads, arithmetic, stores, epilogue, return), not
about one block as on arm64. The other path, where `b` is shared, calls Lean's allocator and is not covered.
A statement changed to something false (`Fe.add b b`) does not check.

**What the code shows about timing.**

- `Fe.add`, `Fe.sub`, `Fe.mul` and `Fe.choose` have three conditional jumps each, all on `b`'s reference count
  (`cmp $1`, then `jle`, then `test`). None reads a word of a field element.
- `select`'s mask-and-combine became `cmovns` in `Fe.add` and `pand`/`por` in `Fe.choose`: no branch in either.
- `Fe.choose`, on the path where `b` is shared, keeps both elements' words on the stack across the call to the
  allocator and does not clear them. The same was seen on arm64.
- silo-os turns on Intel's data-operand-independent timing mode at boot where the processor offers it
  (`boot/early.c`). The iOS app sets nothing of the kind (above).

### The same source under silo-os's other flags, aimed at arm64 (8 December)

Before the x86-64 lift, the curve code was compiled with the flags `build-bare` uses off Linux (`-O2 -DNDEBUG`,
not position-independent) aimed at arm64, and lifted with the arm64 lifter (`obj/silo`, from this checkout's
`SecpCt`, not the pinned one). No enclave runs that code, on either count. What it showed:

- 216 of 218 functions lift, 97.7% of 17,068 instructions (`census/silo.md`); `mulRow` and its boxed form do
  not, as above.
- `WinnowAsm/SiloFieldMatch.lean`: `Silo.feadd_block_eq` and `Silo.fesub_block_eq`, the two block statements
  above about this code. `Fe.mul` and `Fe.choose` are lifted and their certificates check.

It is kept because the arm64 lift is the proved one: if silo-os ever runs on Graviton, the same steps on that
image give theorems that rest on a checked model instead of a tested lift.

## What this does not say

- **The bytes lifted are not the app's bytes.** The lifter reads ELF, so `obj/ndebug` and `obj/ship` are the
  same compiler and flags aimed at arm64 Linux. Apple clang allocates registers differently for the two
  targets: of the 117 functions `SecpCt.Field` has in both, 2 have the same instructions
  (`scripts/asmdiff.py obj/ios/SecpCt_Field.o obj/ship/SecpCt_Field.o`). The theorems are about what this
  compiler emits for this source, not about the Mach-O in the app. Closing that needs the app's own bytes
  carried into the lifter (an object converted from Mach-O to ELF with its bytes kept, or a Mach-O reader for
  the extractor), and the app built with `NDEBUG` so that there is one code to lift.
- **Two blocks, not two functions.** The theorems cover the arithmetic. What surrounds it (reading the words
  out of two Lean objects, reusing the second when nothing else holds it, allocating otherwise) is lifted and
  can be read, but is not proved against a model of Lean's runtime.
- **`Fe.mul` and `Fe.choose` are lifted, not matched.** Their certificates check. No theorem yet says they
  equal the source.
- **`bv_decide`.** The two theorems rest on Lean's three axioms and on `bv_decide`'s, which trust the compiled
  checker of the SAT proof. `SecpCt`'s own proofs do not. code-verification's `bv_solve` avoids that axiom and
  ran out of heartbeats here at its defaults.
- **What is trusted.** DeepMind's arm64 model (tested against Sail's Armv9.4-A model, Unicorn and LLVM,
  not proved), the part of `rust-obj2lean` that reads the ELF, and Lean's kernel.
- **Timing is read off the lifted code, not proved.** A statement that the sequence of addresses and branches
  is the same for every secret has not been written.

For the x86-64 half:

- **The x86-64 lift is tested, not proved.** machine-checked proves its lift against a machine model for
  RISC-V only. For x86-64 it is checked by running, and not yet compared with Kraken's x64 semantics, so
  `feadd_unique` says what the *lifted program* does. The kernel checks that the term is the lift of the
  bytes; nothing checks that the lift is what the processor does.
- **The machine is this project's.** `X64/SiloAsm/Machine.lean` gives the lifted program its memory: a byte at
  every address, little-endian, and no access faults. It is about twenty lines of definitions, and part of
  what the theorems say.
- **One path, two functions, on the attested image; full round-trip & secrecy suites beside it.** `feadd_unique`
  and `fesub_unique` prove the whole-function `m_rc = 1` path on the attested image bytes; see the round-trip,
  secrecy, and hardening modules below for `Fe.mul` (1,027 instructions; one theorem, Pass 1, about reconstructed
  Lean), `Fe.choose`, `Fe.same`, the whole-library `secrecy-audit` report, and the zero-spill/zeroization checks.
- **Cut out, then lifted.** The Lean modules are written from a small ELF holding one function's bytes at its
  own address (`scripts/elf-extract-functions.py`), because the tool writes a program's whole memory into
  Lean. That the small file's bytes are the image's is checked by the script and by nothing in Lean.
- **Which image.** Silo at `e52931f`, as its CI built it. The runs in Silo's `RUNS.md` were of an earlier
  commit, whose images measure differently.
- **`bv_decide`**, as above: each of the two theorems rests on 122 of its certificates.

## Secrecy audit, multi-pass round-trip study, `tdx2` hardware timing, and `@[secret]` RFC

Full paper: [`PAPER.md`](./PAPER.md). Compiler design specification and `stage1` implementation results (`@[secret]` requiring `@*` unique ownership + `@&` lending on top of `uniqueness-v2`): [`SECRET_RFC.md`](./SECRET_RFC.md). Blog write-up: [`BLOG.md`](./BLOG.md).

- **Binary secrecy & stack-residue checker (`X64/SiloAsm/Secrecy.lean`, `X64/SiloAsm/SecrecyProofs.lean`, `secrecy-audit`):**
  An abstract-interpretation checker with no soundness theorem. Its 10 kernel-checked theorems (under
  `[propext, Classical.choice, Quot.sound]`) state what the checker returns on four lifted functions
  (`feadd_timing_clean`, `fesub_timing_clean`, `feadd_stack_residue`, `fesub_stack_residue`,
  `fechoose_int_timing_and_residue`, `fesame_control_flagged`), and the same composed with the lift certificates
  (`feadd_lift_secrecy`, `fesub_lift_secrecy`, `fechoose_int_lift_secrecy`, `fesame_lift_control_flagged`). Running
  `X64/.lake/build/bin/secrecy-audit obj/silo-x64/secpct-int.lprog --depth 8`, the checker reports all **27/27**
  `[ct]` entrypoints `CLEAN` (that file is the no-vector build, not the attested code; on the attested image,
  `secpct.lprog`, it reports 15 `CLEAN` and 12 `INCOMPLETE`, where the lift stops at SSE instructions) and all **3/3** `[control]` entrypoints `LEAK`, and lists System V x86-64
  shared-path stack-spill residue (`2..32` words; tracked in
  [winnow-lean#157](https://github.com/winnowwallet/winnow-lean/issues/157)). The checker is unproved and known
  to miss some patterns: it reports clean on five small programs that branch on a secret ([winnow-lean#159](https://github.com/winnowwallet/winnow-lean/issues/159)).
  `secrecy-audit` exits `0` whatever it reports ([winnow-lean#166](https://github.com/winnowwallet/winnow-lean/issues/166)). With the fail-closed checker of draft pull request [winnow-lean#170](https://github.com/winnowwallet/winnow-lean/pull/170) (not merged), on the no-vector build, it no longer reports all 27 clean: trusting unresolved calls, 16 clean, 8 leak reports and 3 unknown; not trusting them, 3 clean, 22 leak reports and 2 unknown; whether the 8 are real is not known (table in [winnow-lean#159](https://github.com/winnowwallet/winnow-lean/issues/159)).
- **Stage 1 (`Lean -> C -> Lean` Passes 0..4, `scripts/roundtrip_c.py`, `roundtrip/c/summary.md`):**
  Immediate Pass-1 alpha fixed point and Pass-2 raw byte fixed point across `Fe.add`, `Fe.sub`, `Fe.choose`,
  `Fe.same`, and `Fe.mul`, with **20 theorems** (15 equivalences with the source and 5 `rfl` fixed-point
  statements between reconstructed passes) in
  `X64/SiloAsm/RoundTripCMatch.lean`.
- **Stage 2 (`Lean -> C -> x86-64 ELF -> Lprog -> Lean`, 80 binaries, `scripts/roundtrip_x64.py`, `roundtrip/x64/summary.md`):**
  Classifies five multi-pass dynamical regimes (`mask-u64` branchless fixed points, `Fe.choose` period-2 limit
  cycle, `ite-u64 -O3` LCNF-induced secret-branching fixed points with mask domain narrowing, `-O0` linear spill
  drift, and `Fe.same -O0` $2^k$ branch explosion / `naive-bitvec` `Nat` collapse), with **55 theorems** in
  `X64/SiloAsm/RoundTripX64Match.lean`. They are about Lean text that a Python script (`scripts/lprog_lift_lib.py`)
  reconstructs from the lifted code, not about the kernel-checked lift; the script is trusted
  ([winnow-lean#163](https://github.com/winnowwallet/winnow-lean/issues/163)). One of the 55 is for `Fe.mul`: `feMulMaskO3P1_eq`
  (`-O3`, Pass 1), proved through 16 step lemmas and one reduction lemma. There is none for `Fe.mul` at Passes 2
  and 3 ([winnow-lean#164](https://github.com/winnowwallet/winnow-lean/issues/164)).
- **Emerald Rapids hardware timing measurements (`roundtrip/tdx2_dudect.c`, `roundtrip/tdx2_results.md`):**
  Measured on `tdx2`; the summaries are in `roundtrip/`, the raw data is not yet in the repository
  ([winnow-lean#165](https://github.com/winnowwallet/winnow-lean/issues/165)).
  28 binaries (208 `(function, rc)` pairs on pinned Intel Xeon Gold 6526Y `CPU 21`), `20,800,000 / 20,800,000`
  bit-exact matches across `m_rc = 1` and `m_rc = 2`, `132 / 132 PASS` (`max |t| <= 2.79 < 4.5`) on all `CLEAN`
  variants, `36 / 36 LEAK` (`|t| = 21.47..477.99`) on `ite-u64`, and `0.0` TSC-tick cost for integer-only field ops.
- **`libsecp256k1` hardening prototype (`scripts/verify_hardened.py`, `X64/SiloAsm/HardenedProofs.lean`) & `stage1` `@[secret]` compiler (`SECRET_RFC.md`):**
  `-O3` x86-64 prototypes, lifted and checked: 0-byte inline-asm barrier equality (`HardenedFeCtEq`, proved equal
  to `Fe.same`), alloc-before-load + `zero_call_used_regs("used")` addition (`HardenedFeAdd`, proved equal to
  `Fe.add`; the checker reports `0` stack spills), and
  `memzero_explicit` vs. Clang `-O3` Dead Store Elimination (`HardenedFeWipe` vs. `HardenedFeWipeDse`, zeroing
  stores counted in the lifted code), plus a `stage1` compiler implementation on branch `secret-v1` (on the seven
  test functions of `SECRET_RFC.md` §6: `0` `isShared` branches, `0` `lock` instructions, `0` SSE instructions,
  `0` stack spills reported by the checker, and a `4 x 8B` `movq $0` wipe when a whole owned secret is dropped;
  five defects found on `secret-v1` are listed in `SECRET_RFC.md` §6; all were fixed in [posix4e/lean4#2](https://github.com/posix4e/lean4/pull/2), merged 2026-12-11), and a design for a standalone post-link
  `Lean -> C -> Asm -> Lean` measurement tool for `LeanNative` and `silo-os`.
