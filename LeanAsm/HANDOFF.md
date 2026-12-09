# Picking this up

Notes for whoever continues this work on another machine. Written 9 December 2026, at the end of the session
that made `LeanAsm/`. `README.md` says what was found and what it does not say; this says where things stand,
what is decided, how to get a new machine to the same place, what cost time, and what is next.

## Where it stands

Branch `asm-lift-secpct`, cut from `pqsb/locks` and not from `main`: its two commits of its own are the
last two, and a pull request to `main` carries `pqsb/locks` with it until that branch is merged.
Everything is under `LeanAsm/`; nothing in `Lean/` or `LeanApp/` was touched.

| | lifter | what is proved |
| --- | --- | --- |
| arm64 (`WinnowAsm/`) | DeepMind's `arm64-semantics`, lift proved against its model | the arithmetic blocks of `Fe.add` and `Fe.sub` equal the source, for two builds |
| x86-64 (`X64/SiloAsm/`) | Verified-zkEVM's `machine-checked`, lift tested not proved | `Fe.add` and `Fe.sub` *of Silo's attested image*, whole function on the in-place path, equal the source Silo pins |

Both Lake projects build clean (`lake build` in `LeanAsm/`, and in `LeanAsm/X64/`). Compiled objects, census
output and the modules the lifters write are not committed: the scripts make them.

## What is decided

These came from the owner during the session. They do not need asking again.

- **The target is Silo's attested image**, not the iOS app: x86-64, as Silo's CI builds it, at the winnow
  commit Silo pins. Silo is a closed-source enclave co-signer built on silo-os (which is public); it may be
  named. The iOS findings stand as reported and are secondary.
- **x86-64 was lifted as it is**, in preference to porting silo-os to arm64 for the proved lifter.
- **What to optimize for: bugs that are hard to detect any other way.** A compiler turning branch-free code
  into a secret-dependent branch, a variable-time compare reaching secret data, compiled code that computes
  something other than the source. That is why the first item under [Next](#next) is first.
- **The iOS `NDEBUG` change was not made.** Adding `-DNDEBUG` to the app's Xcode build was approved and then
  set aside in favour of Silo. Do not make it unless asked again.
- **House rules.** No attribution lines in commits or pull requests. Commit and push only when asked. The
  two lifters were cloned with the owner's permission; ask before downloading anything else.

## Getting a new machine to the same place

For the Silo half you need, beside this repository:

1. **Silo**, checked out as `../silo` at `e52931f` and built (`lake build`, Lean 4.35.0). It is private: ask
   the owner for access. silo-os and Silo's pinned winnow come with it as Lake dependencies. Then
   `lake build mkimage mini-print` there, as its CI does.
2. **Off x86-64 Linux only:** the x86-64 Linux release of Lean 4.35.0 unpacked at
   `~/.elan/cross/lean-4.35.0-linux` (or `SILO_LINUX_TOOLCHAIN`), which silo-os's `build-bare` asks for.
3. **machine-checked** as `../machine-checked` at `3163393`:
   `lake exe cache get && lake build decompile`. It installs Lean 4.36.0-rc2 and fetches 1.8 GB of
   dependencies, Mathlib among them. The fetches failed twice on a slow link here; rerun until they finish.
4. **LLVM's `objdump` and `nm`** on the path under those names. The scripts were written on macOS, where
   they are LLVM's, and pass `--x86-asm-syntax=att`, which GNU objdump does not take. On Linux put
   `llvm-objdump` and `llvm-nm` first, or change the scripts. `silo-image` also calls `shasum -a 256`.
5. Optional: AWS's `eif_build` (see the head of silo-os's `scripts/build-eif`), to compute PCRs.

Then, from `LeanAsm/`:

```sh
EXPECT_BZIMAGE_SHA256=9f5b2c23382b54065eafef2177b7a988b8e79185b226314cb9cafb965a26fc0a scripts/silo-image --check
scripts/lift-silo-x64
(cd X64 && lake build)
```

What to expect: `silo-image: the kernel image is CI's, byte for byte`; in `census/silo-x64.md`, 99 curve
functions, 16,021 instructions, 58 read whole; `lake build` ending in the axioms of `feadd_unique` and
`fesub_unique` (Lean's three and `bv_decide`'s). The first build of `SiloAsm.FeAdd.F0` takes about two and a
half minutes: the kernel is evaluating the lift.

**On x86-64 Linux** `build-bare` links the objects Lake built, which is the real route, so `silo-image`'s
replaced compile is never reached and `obj/silo-x64/ci` is simply the image. Two things differ there: the
`int` variant comes out the same as `sym` (nothing is recompiled, so the extra flags are not applied), and
`CI_HOME` still has to name the home directory of the build you compare with.

For the arm64 half you need macOS with Xcode, `PREPARE_ONLY=1 scripts/build-ios Debug` run once, and
code-verification as `../code-verification` at `4cdd81c` (README, "Running it"). None of it is needed for
Silo.

## What cost time

Read these before changing the scripts or the proofs.

**The image**

- **Two routes, two images.** silo-os's `build-bare` uses `-O2`, not position-independent, on a Mac, and
  Lake's `-O3 -fPIC` objects on Linux. Only the second is attested. The arm64 "Silo" lift was made with the
  first route's flags before this was noticed; it is kept and labelled for what it is.
- **The builder's home directory is in the image.** silo-os compiles its runtime C without `NDEBUG`, so
  `lean.h`'s assertions carry `__FILE__`, the path to `lean.h` under `~/.elan`. A build from another home
  directory differs by that string. `silo-image` maps it with `-fmacro-prefix-map` (`CI_HOME`, default
  `/home/runner`).
- **A stale `mkimage`.** `build-bare` prefers `.lake/build/bin/mkimage` of the directory it runs in. Silo's
  build directory can hold an old one. `silo-image` runs in a directory of its own holding only Lake's link
  line, so silo-os's own `mkimage` is used, as in CI.
- **Check against CI before lifting.** The hash above is what Silo's CI printed for `e52931f`. A rebuild that
  does not match it is some other image, and nothing proved about it is about an enclave.
- **No SSE, the hard way.** `-mgeneral-regs-only` and `-mno-sse` are refused by `lean.h`
  (`FLT_EVAL_METHOD`). `-mno-implicit-float -fno-vectorize -fno-slp-vectorize` works.

**The x86-64 lifter**

- **`decompile --to lean` writes the program's whole memory into Lean**, 2.4 MB for this image. Hence
  `scripts/elf-extract-functions.py`: one function's bytes, at its own address, in an ELF of its own. For a
  census, `scripts/elf-keep-symbols.py` keeps the image whole and hides the other symbols.
- **The kernel check grows fast.** 143 s for `Fe.add` (128 instructions), 88 s for `Fe.sub`.
  machine-checked's `Tools/README.md` says large functions do not finish; expect that of `Fe.mul` (1,038).
- **Give `lsym` the memory facts as rewrite rules.** Run bare, it leaves six goals and loads that are terms
  about every earlier store. Given what each load reads (`InPlacePre.reads` in `X64/SiloAsm/Frame.lean`), it
  decides the reference-count branch itself and leaves one goal, in about 25 s. Its cost grows with the
  square of the function's length.
- **Addresses are in `lsym`'s normal form**, `top + 18446744073709551608#64` for `top - 8`. Lemmas it is to
  rewrite with have to be stated that way.
- **`rw` does not see through an `abbrev` at the head of a term** (`stored4 … x`): `unfold` first.
- **`X64/lakefile.toml` borrows machine-checked's packages directory**, so nothing is fetched twice, and
  reads Silo's pinned `SecpCt` in place through `srcDir`, so it is built under Lean 4.36 without writing into
  Silo's or winnow's build directories.

**The arm64 lifter**

- Xcode's objects are reproduced only with `-g` (it moves cold blocks).
- `arm64-decompile` needs `--atom-import` and `--namespace` given, and `--max-block-insns 24` for `Fe.mul`
  or a generated proof times out; `Fe.add` and `Fe.sub` need the default 64 or their arithmetic is split.
- `rust-obj2lean` accepts only the Linux target names, and writes into its own checkout unless given
  `--out-dir`.
- code-verification's axiom-free `bv_solve` ran out of heartbeats on these goals; `bv_decide` is used.

## Next

In the order the owner's priority gives them.

1. **A secrecy check over the lifted code.** Today a secret-dependent branch would be seen only by reading
   the lift or counting jumps. Write a checker over machine-checked's Lprog terms
   (`lprog/Lprog/Syntax.lean`, `Op.lean`, `Expr.lean`) that follows secret words through registers and stack
   slots and reports any that reach the condition of an `Lcond`, the target of an `Ligoto` or an indirect
   call, or the address of a load or store. Secrets are declared per function: which argument registers
   point at an object whose words at offsets 8 to 32 are secret (offset 0 is the header, with the reference
   count, and is public). Make it computable, so a result is checked by evaluation in the build.
   - Expected to pass: `FeAdd.f0`, `FeSub.f0` (their only branches are on `b`'s reference count), then
     `Fe.mul`.
   - A control it must flag: `lp_winnow_SecpCt_Fe_same` at `0x1015f10`, an early-exit compare (three `jne`,
     each on a word). The source documents `same` as for public data and its four uses are in verification
     and the on-curve check, so this is a control and not a finding.
   - Then the other functions read whole, with calls out of the checked set treated conservatively.
   - Stretch: say what the check means (the trace of branch outcomes and addresses in `lprog/Lprog/Sem.lean`
     is the same for two runs that differ only in the secret words) and prove the checker sound for it. Until
     then, describe it as a checker without a soundness proof.
2. **The `lock` prefix.** machine-checked's x86-64 decoder stops at `lock dec` and `lock sub`, Lean's inlined
   atomic reference-count decrement, and that cuts short 35 of the 99 curve functions, `sign`, `verify` and
   `Point.add` among them. Until it reads them, item 1 cannot see the signing path whole. The decoder is
   `MachineChecked/X86/Lift/Instr.lean`; the lift already assumes one thread. machine-checked asks
   contributors to get in touch first, so raise it upstream or keep the change local, and say which.
3. **`Fe.mul` matched** on x86-64: the same in-place shape, so the same statement, if `lsym` and the kernel
   check can be made to finish (machine-checked's `SafeN.block` steps a straight-line piece at once).
   `Fe.choose` is SSE in the attested image and is not lifted at all.
4. **The path where `b` is shared.** It calls `lean_alloc_small_object_core` (`0x1003fb0`) and
   `lean_dec_ref_cold` (`0x1007190`). With contracts for those two, `feadd_unique` becomes a statement about
   every call.
5. **Tell silo-os about the path in the image**, or fix it there: a prefix map in `build-bare`'s flags, or
   `NDEBUG` for the runtime. Either changes the measurements, so Silo's recorded ones change with it.
   Reported to the owner; nothing was changed in silo-os or Silo.
6. **The image that ran.** The theorems are about Silo `e52931f`. The runs recorded in Silo's `RUNS.md` were
   of `4424c0a`. Repeat the three commands for whichever commit is deployed.
7. **Stack residue.** On the shared-`b` path `Fe.choose` leaves both elements' words on the stack across the
   call to the allocator (seen on arm64 and x86-64). Not yet weighed: say whether it matters for Silo.
8. **Left on arm64:** `Fe.mul` and `Fe.choose` matched, whole functions against a model of Lean's runtime,
   and the app's own Mach-O bytes carried into the lifter.

## What is trusted, in one place

- arm64: DeepMind's arm64 model (tested against Sail's, Unicorn and LLVM), the part of `rust-obj2lean` that
  reads the ELF, Lean's kernel, `bv_decide`.
- x86-64: machine-checked's x86-64 lift (tested, not proved, not yet compared with Kraken's semantics), its
  ELF reader, `scripts/elf-extract-functions.py`, the memory model in `X64/SiloAsm/Machine.lean`, Lean's
  kernel, `bv_decide`.
- For both: that the image lifted is the image attested rests on the hash comparison, not on a proof.
