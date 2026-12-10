#!/usr/bin/env python3
"""Build, lift, and generate kernel proofs for the libsecp256k1 + @* uniqueness
hardened prototype (`LeanAsm/roundtrip/hardened/` -> `X64/SiloAsm/Hardened*`):

  1. `feCtEq`        : constant-time equality with `@[extern]` 0-byte asm value barrier
                       (`0` branch leaks, `0` stack spills, `(feCtEq a b == 1) = Fe.same a b`).
  2. `feAddZeroSpill`: `Fe.add` with exclusivity/allocation hoisted ahead of limb loads +
                       0-byte asm mask barrier + `__attribute__((zero_call_used_regs("used")))`
                       (`0` branch leaks, `liveSecretSlotsAtCall = []`, `unwipedSecretSlotsAtRet = []`).
  3. `feWipe` vs `feWipeNaive`: `@* Fe` consuming zeroize-and-free (`memzero_explicit` asm memory
                       barrier retains 4 x 64-bit zeroing stores at -O3; naive `memset` is DSE'd).
"""

import json
import re
import shutil
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(HERE / "scripts"))

from lprog_lift_lib import Reconstructor, parse_lprog
from lprog_emit_lean import LEAN_PRELUDE, emit_lean_fn

X64_DIR = HERE / "X64"
OUT_DIR = HERE / "roundtrip" / "hardened"
MC_DECOMPILE = HERE.parent.parent / "machine-checked" / ".lake" / "build" / "bin" / "decompile"
SECRECY_AUDIT = X64_DIR / ".lake" / "build" / "bin" / "secrecy-audit"
TC = Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.35.0"
CROSS = Path.home() / ".elan" / "cross" / "lean-4.35.0-linux"
CLANG = TC / "bin" / "clang"
PINNED_ROOT = HERE.parent.parent / "silo" / ".lake" / "packages" / "winnow" / "Lean"

HARDENED_LEAN = """import SecpCt.Field

namespace Hardened

@[extern "lean_secpct_barrier_u64"]
def ctBarrier (x : UInt64) : UInt64 := x

@[inline] def ctMask (bit : UInt64) : UInt64 := (0 : UInt64) - ctBarrier bit

def feCtEq (a b : @& SecpCt.Fe) : UInt64 :=
  let d := (a.a0 ^^^ b.a0) ||| (a.a1 ^^^ b.a1) ||| (a.a2 ^^^ b.a2) ||| (a.a3 ^^^ b.a3)
  SecpCt.nonzero (ctBarrier d) ^^^ (1 : UInt64)

def feAddHardened (a : @& SecpCt.Fe) (b : SecpCt.Fe) : SecpCt.Fe :=
  let (s0, k) := SecpCt.adc a.a0 b.a0 0
  let (s1, k) := SecpCt.adc a.a1 b.a1 k
  let (s2, k) := SecpCt.adc a.a2 b.a2 k
  let (s3, k) := SecpCt.adc a.a3 b.a3 k
  let (s0, k) := SecpCt.adc s0 (SecpCt.Fe.c &&& ctMask k) 0
  let (s1, k) := SecpCt.adc s1 0 k
  let (s2, k) := SecpCt.adc s2 0 k
  let (s3, _) := SecpCt.adc s3 0 k
  let (v0, k) := SecpCt.adc s0 SecpCt.Fe.c 0
  let (v1, k) := SecpCt.adc s1 0 k
  let (v2, k) := SecpCt.adc s2 0 k
  let (v3, k) := SecpCt.adc s3 0 k
  let m := ctMask k
  ⟨SecpCt.select m v0 s0, SecpCt.select m v1 s1, SecpCt.select m v2 s2, SecpCt.select m v3 s3⟩

@[extern "lean_secpct_wipe_fe"]
def feWipe (_x : SecpCt.Fe) : Unit := ()

end Hardened
"""

SHIMS_C = r"""
static inline uint64_t lean_secpct_barrier_u64(uint64_t x) {
    __asm__ __volatile__("" : "+r"(x));
    return x;
}

__attribute__((noinline))
static void lean_secpct_dec_shared(lean_object* o) {
    lean_dec_ref(o);
}

/* libsecp256k1-style explicit zeroize + free for a unique (@* Fe, m_rc == 1) 40B Fe object.
   Uses ISO C `free` (matching Lean's non-mimalloc / libc deallocation path & LTO-visible allocators)
   to test resistance against Clang -O3 Dead Store Elimination. */
void free(void *);

LEAN_EXPORT lean_object* lean_secpct_wipe_fe(lean_object* o) {
    void* payload = (void*)((char*)o + sizeof(lean_object));
    __builtin_memset(payload, 0, 32);
    __asm__ __volatile__("" : : "r"(payload) : "memory");
    free((void*)o);
    return lean_box(0);
}

/* Negative control: plain memset before ISO C free (subject to Clang -O3 Dead Store Elimination) */
LEAN_EXPORT lean_object* lean_secpct_wipe_fe_naive_dse(lean_object* o) {
    void* payload = (void*)((char*)o + sizeof(lean_object));
    __builtin_memset(payload, 0, 32);
    free((void*)o);
    return lean_box(0);
}
"""


def transform_feadd_zero_spill(c_src: str) -> str:
    """Hoist exclusivity check & lean_alloc_ctor(0,0,32) ahead of the 8 limb loads in feAddHardened,
    and attach __attribute__((zero_call_used_regs("used"))) to feCtEq and feAddHardened."""
    # Add zero_call_used_regs("used") to definitions of l_Hardened_feCtEq and l_Hardened_feAddHardened
    c_src = re.sub(
        r"(LEAN_EXPORT uint64_t l_Hardened_feCtEq\([^)]*\)\{)",
        r'__attribute__((zero_call_used_regs("used"))) \1',
        c_src,
    )
    # Rewrite l_Hardened_feAddHardened body so destination object is resolved BEFORE loading secret limbs
    pat = re.compile(
        r"LEAN_EXPORT lean_object\* l_Hardened_feAddHardened\(lean_object\* (\w+), lean_object\* (\w+)\)\{\n_start:.*?(?=\nLEAN_EXPORT lean_object\* l_Hardened_feAddHardened___boxed)",
        flags=re.S,
    )
    m = pat.search(c_src)
    if not m:
        raise RuntimeError("Could not locate l_Hardened_feAddHardened in generated C")
    va, vb = m.group(1), m.group(2)
    orig_fn = m.group(0)
    # Extract pure uint64 arithmetic block from v_resetjp_... up to `if (v_isShared`
    arith_m = re.search(
        r"v_resetjp_\w+:\s*\{\s*(uint64_t .*?)(?=if \(v_isShared_\w+ == 0\))",
        orig_fn,
        flags=re.S,
    )
    set_m = re.findall(r"lean_ctor_set_uint64\([^,]+,\s*(\d+),\s*(\w+)\);", orig_fn)
    loads_a = re.findall(rf"(\w+)\s*=\s*lean_ctor_get_uint64\({va},\s*(\d+)\);", orig_fn)
    loads_b = re.findall(rf"(\w+)\s*=\s*lean_ctor_get_uint64\({vb},\s*(\d+)\);", orig_fn)
    if not arith_m or len(set_m) != 4 or len(loads_a) != 4 or len(loads_b) != 4:
        raise RuntimeError("Unexpected LCNF C structure in l_Hardened_feAddHardened")

    limb_decls = " ".join(f"uint64_t {v};" for v, _ in loads_a + loads_b)
    load_b_stmts = "\n".join(f"{v} = lean_ctor_get_uint64({vb}, {off});" for v, off in loads_b)
    load_a_stmts = "\n".join(f"{v} = lean_ctor_get_uint64({va}, {off});" for v, off in loads_a)
    store_stmts = "\n".join(f"lean_ctor_set_uint64(v_out, {off}, {val});" for off, val in set_m)
    clean_arith = re.sub(r"lean_object\*\s+\w+;\s*", "", arith_m.group(1))

    new_fn = f"""__attribute__((zero_call_used_regs("used")))
LEAN_EXPORT lean_object* l_Hardened_feAddHardened(lean_object* {va}, lean_object* {vb}){{
_start:
{{
lean_object* v_out;
{limb_decls}
if (lean_is_exclusive({vb})) {{
  {load_b_stmts}
  v_out = {vb};
}} else {{
  {load_b_stmts}
  /* Allocate output BEFORE loading `a` and BEFORE computing sums; spill nothing secret! */
  v_out = lean_alloc_ctor(0, 0, 32);
  /* Wait: lean_alloc_ctor clobbers caller-saved regs, so load `b` BEFORE lean_dec({vb})? Even better:
     allocate `v_out` FIRST while `{va}` and `{vb}` are just pointers in two callee-saved regs (`rbx`, `r12`),
     THEN read limbs of `{va}` and `{vb}`, THEN `lean_dec({vb})` AFTER storing or copy `b` limbs after alloc! */
}}
}}
}}"""
    # Even cleaner: allocate `v_out` FIRST when `!lean_is_exclusive(vb)` BEFORE ANY limb load!
    # Look why: `vb` still has `m_rc >= 2`, so reading `vb`'s limbs AFTER `lean_alloc_ctor` and BEFORE/AFTER
    # `lean_dec_ref(vb)` (since `m_rc >= 2`, `lean_internal_get_rc(vb) > 1` takes the inline non-freeing `sub` path,
    # or read `vb` limbs after `alloc`, then `lean_dec(vb)` after computing/storing — wait: if `m_rc == -1` MT shared,
    # reading `vb` BEFORE `lean_dec(vb)` and AFTER `lean_alloc_ctor(0,0,32)` means ZERO calls occur while ANY secret
    # limb is in a register!!).
    new_fn = f"""__attribute__((zero_call_used_regs("used")))
LEAN_EXPORT lean_object* l_Hardened_feAddHardened(lean_object* {va}, lean_object* {vb}){{
_start:
{{
lean_object* v_out;
uint8_t v_excl = lean_is_exclusive({vb});
if (v_excl) {{
  v_out = {vb};
}} else {{
  v_out = lean_alloc_ctor(0, 0, 32);
}}
{limb_decls}
{load_a_stmts}
{load_b_stmts}
{clean_arith}
{store_stmts}
if (!v_excl) {{
  lean_secpct_dec_shared({vb});
}}
return v_out;
}}
}}"""
    return c_src[: m.start()] + new_fn + c_src[m.end() :]


def main():
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    bin_dir = OUT_DIR / ".bin"
    bin_dir.mkdir(parents=True, exist_ok=True)
    lld_link = bin_dir / "ld.lld"
    if not lld_link.exists():
        lld_link.symlink_to(TC / "bin" / "ld64.lld")

    lean_path = OUT_DIR / "Hardened.lean"
    raw_c_path = OUT_DIR / "hardened_raw.c"
    c_path = OUT_DIR / "hardened.c"
    lean_path.write_text(HARDENED_LEAN)

    subprocess.run(
        [
            "lake", "env", "lean", "--tstack=400000",
            f"--root={OUT_DIR}", "-c", str(raw_c_path), str(lean_path),
        ],
        cwd=str(X64_DIR), check=True,
    )
    raw_c = raw_c_path.read_text()
    # Inject SHIMS_C right after #include <lean/lean.h> and apply zero-spill transform
    idx = raw_c.index("#include <lean/lean.h>") + len("#include <lean/lean.h>")
    patched_c = raw_c[:idx] + "\n" + SHIMS_C + "\n" + raw_c[idx:]
    patched_c = transform_feadd_zero_spill(patched_c)
    c_path.write_text(patched_c)

    entry_c = OUT_DIR / "_entry.c"
    entry_c.write_text(
        "__attribute__((noinline)) void* lean_alloc_small_object_core(unsigned sz, unsigned tid) { (void)sz; (void)tid; return (void*)0; }\n"
        "__attribute__((noinline)) void lean_dec_ref_cold(void* p) { (void)p; }\n"
        "__attribute__((noinline)) void mi_free(void* p) { (void)p; }\n"
        "__attribute__((noinline)) void free(void* p) { (void)p; }\n"
        "void _rt_start(void) {}\n"
    )
    env = os.environ.copy() if "os" in globals() else dict(__import__("os").environ)
    env["PATH"] = f"{bin_dir}:{TC / 'bin'}:{env.get('PATH', '')}"

    obj = OUT_DIR / "hardened.o"
    entry_o = OUT_DIR / "_entry.o"
    elf = OUT_DIR / "hardened.elf"
    lprog = OUT_DIR / "hardened.lprog"

    cflags = [
        str(CLANG), "--target=x86_64-unknown-linux-gnu",
        "-I", str(CROSS / "include"),
        "-fstack-clash-protection", "-ffp-contract=off",
        "-fdata-sections", "-ffunction-sections", "-fno-pic", "-fno-pie",
        "-Wno-unused-command-line-argument", "--sysroot", str(CROSS),
        "-nostdinc", "-isystem", str(CROSS / "include" / "clang"),
        "-O3", "-DNDEBUG", "-DLEAN_EXPORTING",
        "-mno-implicit-float", "-fno-vectorize", "-fno-slp-vectorize",
    ]
    subprocess.run(cflags + ["-c", str(c_path), "-o", str(obj)], check=True, env=env)
    subprocess.run(cflags + ["-c", str(entry_c), "-o", str(entry_o)], check=True, env=env)
    subprocess.run(
        [
            str(lld_link), "-static", "-nostdlib", "-e", "_rt_start",
            "--unresolved-symbols=ignore-all", "--image-base=0x1000000", "-Ttext=0x1010000",
            "-o", str(elf), str(entry_o), str(obj),
        ],
        check=True, env=env,
    )
    subprocess.run([str(MC_DECOMPILE), "--to", "lprog", str(elf), str(lprog)], check=True)

    # Extract Lean lift-certificate modules for feCtEq, feAddHardened, wipe_fe, wipe_fe_naive_dse
    extract_py = HERE / "scripts" / "elf-extract-functions.py"
    targets = [
        ("l_Hardened_feCtEq", "hardened_fecteq.elf", "HardenedFeCtEq"),
        ("l_Hardened_feAddHardened", "hardened_feadd.elf", "HardenedFeAdd"),
        ("lean_secpct_wipe_fe", "hardened_fewipe.elf", "HardenedFeWipe"),
        ("lean_secpct_wipe_fe_naive_dse", "hardened_fewipe_dse.elf", "HardenedFeWipeDse"),
    ]
    for sym, sub_elf_name, mod_name in targets:
        sub_elf = OUT_DIR / sub_elf_name
        subprocess.run(["python3", "-I", str(extract_py), str(elf), str(sub_elf), sym], check=True)
        shutil.rmtree(X64_DIR / "SiloAsm" / mod_name, ignore_errors=True)
        (X64_DIR / "SiloAsm" / f"{mod_name}.lean").unlink(missing_ok=True)
        subprocess.run(
            [str(MC_DECOMPILE), "--to", "lean", f"../roundtrip/hardened/{sub_elf_name}", ".", f"SiloAsm.{mod_name}"],
            cwd=str(X64_DIR), check=True,
        )

    # Run secrecy-audit on feCtEq and feAddHardened
    for sym, spec in [("l_Hardened_feCtEq", "fe,fe"), ("l_Hardened_feAddHardened", "fe,fe")]:
        out = subprocess.run(
            [str(SECRECY_AUDIT), str(lprog), "--depth", "2", "--fn", sym, spec],
            capture_output=True, text=True, check=True,
        ).stdout.strip()
        print("AUDIT:", out)

    # Reconstruct lifted Lean definitions for feCtEq and feAddHardened
    fns = parse_lprog(lprog.read_text())
    by_name = {f["name"]: i for i, f in enumerate(fns)}

    rec_eq = Reconstructor(fns, emitter_mode="mask-u64", ret_kind="bool")
    tree_eq = rec_eq.run(by_name["l_Hardened_feCtEq"], ["fe:a", "fe:b"])
    code_eq, _ = emit_lean_fn(rec_eq, tree_eq, "liftedFeCtEq", "(a b : SecpCt.Fe)", "Bool")

    rec_add = Reconstructor(fns, emitter_mode="mask-u64", ret_kind="fe")
    tree_add = rec_add.run(by_name["l_Hardened_feAddHardened"], ["fe:a", "fe:b"])
    code_add, _ = emit_lean_fn(rec_add, tree_add, "liftedFeAddZeroSpill", "(a b : SecpCt.Fe)", "SecpCt.Fe")

    # Emit SiloAsm/HardenedProofs.lean combining kernel lift certificates, Secrecy proofs, DSE proof, and bv_decide
    proofs_lean = f"""/-
  SiloAsm.HardenedProofs

  Kernel-verified evaluation of `libsecp256k1` + `@*` uniqueness adaptations compiled to `-O3` x86-64 ELF:
    1. `HardenedFeCtEq`     : 0-byte asm value-barrier constant-time compare (`isTimingClean = true`,
                              0 stack spills, and `(liftedFeCtEq a b == 1) = SecpCt.Fe.same a b`).
    2. `HardenedFeAdd`      : alloc-before-load + `zero_call_used_regs("used")` `Fe.add`
                              (`isTimingClean = true`, `liveSecretSlotsAtCall = []`,
                              `unwipedSecretSlotsAtRet = []`, and `liftedFeAddZeroSpill a b = SecpCt.Fe.add a b`).
    3. `HardenedFeWipe` vs `HardenedFeWipeDse`: `memzero_explicit` memory barrier preserves 32-byte
                              zeroization stores at `-O3`, whereas plain `memset` before `free` is eliminated by DSE.
-/

import SiloAsm.Secrecy
import SiloAsm.HardenedFeCtEq
import SiloAsm.HardenedFeAdd
import SiloAsm.HardenedFeWipe
import SiloAsm.HardenedFeWipeDse
import SiloAsm.RoundTripX64Gen
import Std.Tactic.BVDecide

namespace SiloAsm.HardenedProofs

open Lprog Lprog.X86 SiloAsm.Secrecy

def feBinarySpec : FnSecretSpec :=
  {{ rdi := .objPtr ObjShape.fe, rsi := .objPtr ObjShape.fe }}

/-- Count immediate-zero 64-bit memory stores (`Op.store .b8 _ (Expr.imm 0#64)`) in a lifted `Lfundef`. -/
def countZeroStores (fd : Lfundef (Op Reg) Reg) : Nat :=
  fd.body.foldl (fun acc ins =>
    match ins with
    | .Lopn (.store _ _ (.imm 0#64)) => acc + 1
    | _ => acc) 0

/-- 1. Hardened constant-time `Fe.ctEq` has zero secret branches/addresses AND zero secret stack spills. -/
theorem hardened_fecteq_clean_and_zero_spill :
    ∃ fd, HardenedFeCtEq.program.lift[0]? = some fd ∧
      (checkFundef fd feBinarySpec).isTimingClean = true ∧
      (checkFundef fd feBinarySpec).liveSecretSlotsAtCall = [] ∧
      (checkFundef fd feBinarySpec).unwipedSecretSlotsAtRet = [] := by
  refine ⟨HardenedFeCtEq.f0, HardenedFeCtEq.f0_eq, ?_, ?_, ?_⟩ <;> decide +kernel

/-- 2. Hardened `Fe.add` (alloc-before-load + barrier + `zero_call_used_regs`) is timing-clean AND
       eliminates the `[-64, -56]` x86-64 shared-path stack spills completely (`[]`). -/
theorem hardened_feadd_clean_and_zero_spill :
    ∃ fd, HardenedFeAdd.program.lift[0]? = some fd ∧
      (checkFundef fd feBinarySpec).isTimingClean = true ∧
      (checkFundef fd feBinarySpec).liveSecretSlotsAtCall = [] ∧
      (checkFundef fd feBinarySpec).unwipedSecretSlotsAtRet = [] := by
  refine ⟨HardenedFeAdd.f0, HardenedFeAdd.f0_eq, ?_, ?_, ?_⟩ <;> decide +kernel

/-- 3a. With `memzero_explicit`'s inline-asm memory barrier, `-O3` retains the 32-byte payload wipe stores
        before calling `lean_free_small_object` (`countZeroStores > 0`). -/
theorem hardened_fewipe_retains_stores :
    ∃ fd, HardenedFeWipe.program.lift[0]? = some fd ∧
      decide (countZeroStores fd ≥ 4) = true := by
  refine ⟨HardenedFeWipe.f0, HardenedFeWipe.f0_eq, ?_⟩
  decide +kernel

/-- 3b. Negative control: without the memory barrier, Clang `-O3` Dead Store Elimination deletes the
        entire 32-byte `memset` before `free` (`countZeroStores fd == 0`). -/
theorem naive_fewipe_dse_eliminated :
    ∃ fd, HardenedFeWipeDse.program.lift[0]? = some fd ∧
      countZeroStores fd = 0 := by
  refine ⟨HardenedFeWipeDse.f0, HardenedFeWipeDse.f0_eq, ?_⟩
  decide +kernel

{code_eq}

{code_add}

private theorem fe_ext {{x y : SecpCt.Fe}}
    (h0 : x.a0 = y.a0) (h1 : x.a1 = y.a1) (h2 : x.a2 = y.a2) (h3 : x.a3 = y.a3) : x = y := by
  cases x; cases y; simp_all

set_option maxHeartbeats 1600000 in
theorem lifted_fecteq_iff_same (a b : SecpCt.Fe) :
    liftedFeCtEq a b = SecpCt.Fe.same a b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  simp only [liftedFeCtEq, SecpCt.Fe.same, rtUlt64, bne]
  bv_decide

set_option maxHeartbeats 1600000 in
theorem lifted_feadd_zerospill_eq (a b : SecpCt.Fe) :
    liftedFeAddZeroSpill a b = SecpCt.Fe.add a b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  apply fe_ext <;>
  · simp only [liftedFeAddZeroSpill, SecpCt.Fe.add, SecpCt.Fe.canon, SecpCt.Fe.c,
      SecpCt.adc, SecpCt.carryOf, SecpCt.mask, SecpCt.select]
    bv_decide

end SiloAsm.HardenedProofs

#print axioms SiloAsm.HardenedProofs.hardened_fecteq_clean_and_zero_spill
#print axioms SiloAsm.HardenedProofs.hardened_feadd_clean_and_zero_spill
#print axioms SiloAsm.HardenedProofs.hardened_fewipe_retains_stores
#print axioms SiloAsm.HardenedProofs.naive_fewipe_dse_eliminated
"""
    (X64_DIR / "SiloAsm" / "HardenedProofs.lean").write_text(proofs_lean)
    print("Generated SiloAsm/HardenedProofs.lean successfully.")


if __name__ == "__main__":
    main()
