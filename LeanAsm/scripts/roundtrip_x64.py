#!/usr/bin/env python3
"""Stage 2 multi-pass round-trip driver:
   Lean_0 -> C_1 -> x86-64 ELF_1 -> Lprog_1 -> Lean_1 -> ... -> Lean_3 -> ELF_4

Evaluates across:
  - Optimization tiers: -O0, -O2, -O3 (integer x86-64, plus Pass-1 default -O3 SSE baseline)
  - Emitter modes: mask-u64, ite-u64, naive-bitvec
  - Target functions: Fe.add, Fe.sub, Fe.choose, Fe.same (control), and Fe.mul (-O3)

Runs machine-checked `decompile --to lprog`, `objdump` instruction census, and `secrecy-audit`
at every pass, writes `LeanAsm/roundtrip/x64/{summary.json,summary.md}`, and emits kernel-checked
equivalence theorems in `LeanAsm/X64/SiloAsm/{RoundTripX64Gen,RoundTripX64Match}.lean`.
"""

import hashlib
import json
import os
import re
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(HERE / "scripts"))

from lprog_lift_lib import Reconstructor, parse_lprog
from lprog_emit_lean import LEAN_PRELUDE, emit_lean_fn

X64_DIR = HERE / "X64"
OUT_DIR = HERE / "roundtrip" / "x64"
MC_DECOMPILE = HERE.parent.parent / "machine-checked" / ".lake" / "build" / "bin" / "decompile"
SECRECY_AUDIT = X64_DIR / ".lake" / "build" / "bin" / "secrecy-audit"
TC = Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.35.0"
CROSS = Path.home() / ".elan" / "cross" / "lean-4.35.0-linux"
CLANG = TC / "bin" / "clang"
PINNED_FIELD_LEAN = HERE.parent.parent / "silo" / ".lake" / "packages" / "winnow" / "Lean" / "SecpCt" / "Field.lean"

TARGETS = [
    {
        "key": "feAdd",
        "orig_sym": "SecpCt_Fe_add",
        "args": ["fe:a", "fe:b"],
        "rkind": "fe",
        "sig": "(a b : SecpCt.Fe)",
        "rty": "SecpCt.Fe",
        "audit_spec": "fe,fe",
        "spec_expr": "SecpCt.Fe.add a b",
        "thm_binders": "(a b : SecpCt.Fe)",
    },
    {
        "key": "feSub",
        "orig_sym": "SecpCt_Fe_sub",
        "args": ["fe:a", "fe:b"],
        "rkind": "fe",
        "sig": "(a b : SecpCt.Fe)",
        "rty": "SecpCt.Fe",
        "audit_spec": "fe,fe",
        "spec_expr": "SecpCt.Fe.sub a b",
        "thm_binders": "(a b : SecpCt.Fe)",
    },
    {
        "key": "feChoose",
        "orig_sym": "SecpCt_Fe_choose",
        "args": ["u64:m", "fe:a", "fe:b"],
        "rkind": "fe",
        "sig": "(m : UInt64) (a b : SecpCt.Fe)",
        "rty": "SecpCt.Fe",
        "audit_spec": "sec,fe,fe",
        "spec_expr": "SecpCt.Fe.choose m a b",
        "thm_binders": "(m : UInt64) (a b : SecpCt.Fe)",
    },
    {
        "key": "feSame",
        "orig_sym": "SecpCt_Fe_same",
        "args": ["fe:a", "fe:b"],
        "rkind": "bool",
        "sig": "(a b : SecpCt.Fe)",
        "rty": "Bool",
        "audit_spec": "fe,fe",
        "spec_expr": "SecpCt.Fe.same a b",
        "thm_binders": "(a b : SecpCt.Fe)",
    },
    {
        "key": "feMul",
        "orig_sym": "SecpCt_Fe_mul",
        "args": ["fe:a", "fe:b"],
        "rkind": "fe",
        "sig": "(a b : SecpCt.Fe)",
        "rty": "SecpCt.Fe",
        "audit_spec": "fe,fe",
        "spec_expr": "SecpCt.Fe.mul a b",
        "thm_binders": "(a b : SecpCt.Fe)",
    },
]


def ensure_setup():
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    lld_link = OUT_DIR / "ld.lld"
    if not lld_link.exists():
        lld_link.symlink_to(TC / "bin" / "ld64.lld")
    entry_c = OUT_DIR / "_rt_entry.c"
    entry_o = OUT_DIR / "_rt_entry.o"
    if not entry_o.exists():
        entry_c.write_text("void _rt_entry(void) {}\n")
        subprocess.run(
            [str(CLANG), "-c", "--target=x86_64-unknown-linux-gnu", "-O2", "-o", str(entry_o), str(entry_c)],
            check=True,
        )


def lean_to_c(lean_path: Path, c_path: Path, root_dir: Path | None = None):
    rdir = root_dir if root_dir is not None else lean_path.parent
    cmd = ["lake", "env", "lean", "--tstack=400000", f"--root={rdir}", "-c", str(c_path), str(lean_path)]
    res = subprocess.run(cmd, cwd=str(X64_DIR), capture_output=True, text=True)
    if res.returncode != 0:
        raise RuntimeError(f"lean -c failed on {lean_path}:\n{res.stdout}\n{res.stderr}")


def c_to_elf_and_lprog(c_path: Path, stem: Path, opt: str, no_sse: bool = True):
    o_path = stem.with_suffix(".o")
    elf_path = stem.with_suffix(".elf")
    lprog_path = stem.with_suffix(".lprog")
    cmd = [
        str(CLANG), "-c", "--target=x86_64-unknown-linux-gnu",
        "-o", str(o_path), str(c_path),
        "-I", str(CROSS / "include"),
        "-fstack-clash-protection", "-ffp-contract=off",
        "-fdata-sections", "-ffunction-sections", "-fPIC", "-fvisibility=hidden",
        "-Wno-unused-command-line-argument", "--sysroot", str(CROSS),
        "-nostdinc", "-isystem", str(CROSS / "include" / "clang"),
        f"-{opt}", "-DNDEBUG", "-DLEAN_EXPORTING",
    ]
    if no_sse:
        cmd += ["-mno-implicit-float", "-fno-vectorize", "-fno-slp-vectorize"]
    subprocess.run(cmd, check=True)
    subprocess.run(
        [
            str(OUT_DIR / "ld.lld"), "-static", "-nostdlib", "-e", "_rt_entry",
            "--unresolved-symbols=ignore-all", "--image-base=0x1000000", "-Ttext=0x1010000",
            "-o", str(elf_path), str(OUT_DIR / "_rt_entry.o"), str(o_path),
        ],
        check=True,
    )
    subprocess.run([str(MC_DECOMPILE), "--to", "lprog", str(elf_path), str(lprog_path)], check=True, capture_output=True)
    return elf_path, lprog_path


def find_elf_symbol(elf_path: Path, suffix: str):
    nm_out = subprocess.run(["nm", "-S", "--defined-only", str(elf_path)], capture_output=True, text=True, check=True).stdout
    candidates = []
    for line in nm_out.splitlines():
        parts = line.split()
        if len(parts) == 4 and parts[2] in "tT":
            sym = parts[3]
            if sym == suffix or sym.endswith("_" + suffix):
                candidates.append((int(parts[0], 16), int(parts[1], 16), sym))
    if not candidates:
        raise KeyError(f"symbol *{suffix} not in {elf_path}")
    # Prefer non-boxed exact match
    candidates.sort(key=lambda x: ("boxed" in x[2], len(x[2])))
    return candidates[0]


JCC_SET = {
    "ja", "jae", "jb", "jbe", "jc", "je", "jg", "jge", "jl", "jle",
    "jna", "jnae", "jnb", "jnbe", "jnc", "jne", "jng", "jnge", "jnl", "jnle",
    "jno", "jnp", "jns", "jnz", "jo", "jp", "jpe", "jpo", "js", "jz",
}


def asm_metrics(elf_path: Path, suffix: str) -> dict:
    addr, size, sym = find_elf_symbol(elf_path, suffix)
    dis = subprocess.run(
        [
            "objdump", "-d", "--no-show-raw-insn", "--x86-asm-syntax=att",
            str(elf_path), f"--start-address={addr:#x}", f"--stop-address={addr + size:#x}",
        ],
        capture_output=True, text=True, check=True,
    ).stdout
    insns = jcc = cmov = mul = stack_sub = 0
    norm_lines = []
    for line in dis.splitlines():
        m = re.match(r"^\s*([0-9a-f]+):\s+(\S+)(?:\s+(.*))?$", line)
        if not m:
            continue
        op = m.group(2)
        rest = (m.group(3) or "").strip()
        if op == "lock" and rest:
            parts = rest.split(None, 1)
            op = "lock " + parts[0]
            rest = parts[1] if len(parts) > 1 else ""
        insns += 1
        if op in JCC_SET:
            jcc += 1
        if op.startswith("cmov"):
            cmov += 1
        if op.startswith(("mul", "imul")):
            mul += 1
        sm = re.match(r"^\$(0x[0-9a-f]+|\d+),\s*%rsp$", rest)
        if op in ("sub", "subq") and sm:
            stack_sub += int(sm.group(1), 0)
        # Normalize target addresses/labels for structural assembly fixed-point hash
        rest_norm = re.sub(r"0x[0-9a-f]+\s*<[^>]+>", "<TGT>", rest)
        norm_lines.append(f"{op} {rest_norm}".strip())
    asm_hash = hashlib.sha256("\n".join(norm_lines).encode()).hexdigest()[:16]
    return {
        "symbol": sym,
        "bytes": size,
        "insns": insns,
        "jcc": jcc,
        "cmov": cmov,
        "mul": mul,
        "stack_sub": stack_sub,
        "asm_hash": asm_hash,
    }


def run_secrecy(lprog_path: Path, sym: str, spec: str, opt: str) -> dict:
    # At -O0 inline helpers (`lean_ctor_get_uint64`, `lean_uint64_add`, etc.) are 1-3 calls deep
    depth = "4" if opt == "O0" else "2"
    out = subprocess.run(
        [str(SECRECY_AUDIT), str(lprog_path), "--depth", depth, "--fn", sym, spec],
        capture_output=True, text=True, check=True,
    ).stdout.strip()
    m = re.search(
        r"=>\s*(\S+)\s*\|\s*leaks:\s*(.*?)\s*\|\s*spills:\s*(\d+)\s*\|\s*callStackSec:\s*(\S+)\s*\|\s*retStackSec:\s*(\S+)",
        out,
    )
    if not m:
        return {"raw": out, "verdict": "ERR"}
    leak_cnt = 0 if m.group(2).strip() == "-" else len(m.group(2).split(", "))
    return {
        "verdict": m.group(1),
        "leak_count": leak_cnt,
        "leaks": m.group(2),
        "spills": int(m.group(3)),
        "callStackSec": m.group(4),
        "retStackSec": m.group(5),
    }


def main():
    ensure_setup()
    print("[1/4] Compiling Pass-0 SecpCt/Field.lean -> pass0_field.c ...")
    pass0_c = OUT_DIR / "pass0_field.c"
    lean_to_c(PINNED_FIELD_LEAN, pass0_c, root_dir=PINNED_FIELD_LEAN.parent.parent)

    pass0_lprogs = {}
    records = []

    for opt in ("O0", "O2", "O3"):
        print(f"  Building Pass-1 ELF & Lprog at -{opt} ...")
        elf1, lp1 = c_to_elf_and_lprog(pass0_c, OUT_DIR / f"pass1_{opt}", opt, no_sse=True)
        pass0_lprogs[opt] = (elf1, lp1, parse_lprog(lp1.read_text()))

    # Experiment matrix: (mode, opt, keys, num_passes)
    experiments = [
        ("mask-u64", "O3", ["feAdd", "feSub", "feChoose", "feSame", "feMul"], 3),
        ("mask-u64", "O2", ["feAdd", "feSub", "feChoose", "feSame"], 3),
        ("mask-u64", "O0", ["feAdd", "feSub", "feChoose", "feSame"], 3),
        ("ite-u64",  "O3", ["feAdd", "feChoose"], 3),
        ("ite-u64",  "O2", ["feAdd", "feChoose"], 3),
        ("ite-u64",  "O0", ["feAdd", "feChoose"], 3),
        ("naive-bitvec", "O3", ["feAdd", "feChoose"], 1),
    ]

    tmap = {t["key"]: t for t in TARGETS}
    gen_defs_for_proofs = []  # (fn_name, tdict, mode, opt, pass_k, code)

    mode_camels = {"mask-u64": "Mask", "ite-u64": "Ite", "naive-bitvec": "Bv"}
    print("[2/4] Running multi-pass x86-64 -> Lprog -> Lean -> C -> x86-64 iterations ...")
    for mode, opt, keys, npasses in experiments:
        mode_tag = mode.replace("-", "_")
        mcamel = mode_camels[mode]
        cur_elf, cur_lp, cur_fns = pass0_lprogs[opt]
        cur_sym_map = {k: tmap[k]["orig_sym"] for k in keys}

        # Record ELF_1 (compiled from Lean_0) once per (mode, opt)
        for k in keys:
            t = tmap[k]
            am = asm_metrics(cur_elf, cur_sym_map[k])
            sec = run_secrecy(cur_lp, am["symbol"], t["audit_spec"], opt)
            records.append({
                "mode": mode, "opt": opt, "fn": k, "elf_pass": 1, "from_lean_pass": 0,
                **am, **sec, "lean_lets": None, "lean_ite": None, "lean_branches": None,
            })

        for p in range(1, npasses + 1):
            by_name = {f["name"]: idx for idx, f in enumerate(cur_fns)}
            lean_chunks = [LEAN_PRELUDE, f"namespace RoundTripX64.{mode_tag}_{opt}_p{p}\n"]
            next_sym_map = {}
            lifted_stats = {}

            for k in keys:
                t = tmap[k]
                am_prev = find_elf_symbol(cur_elf, cur_sym_map[k])
                fn_idx = by_name[am_prev[2]]
                rec = Reconstructor(cur_fns, emitter_mode=mode, ret_kind=t["rkind"])
                tree = rec.run(fn_idx, t["args"])
                fn_lean_name = f"{k}{mcamel}{opt}P{p}"
                code, st = emit_lean_fn(rec, tree, fn_lean_name, t["sig"], t["rty"])
                lean_chunks.append(code + "\n")
                next_sym_map[k] = fn_lean_name
                lifted_stats[k] = st
                if mode != "naive-bitvec" and not (k == "feMul" and p > 1):
                    gen_defs_for_proofs.append((fn_lean_name, t, mode, opt, p, code))

            lean_chunks.append(f"end RoundTripX64.{mode_tag}_{opt}_p{p}\n")
            lean_file = OUT_DIR / f"Gen_{mode_tag}_{opt}_p{p}.lean"
            c_file = OUT_DIR / f"gen_{mode_tag}_{opt}_p{p}.c"
            lean_file.write_text("\n".join(lean_chunks))
            lean_to_c(lean_file, c_file)
            stem = OUT_DIR / f"gen_{mode_tag}_{opt}_elf{p + 1}"
            next_elf, next_lp = c_to_elf_and_lprog(c_file, stem, opt, no_sse=True)

            for k in keys:
                t = tmap[k]
                am = asm_metrics(next_elf, next_sym_map[k])
                sec = run_secrecy(next_lp, am["symbol"], t["audit_spec"], opt)
                st = lifted_stats[k]
                records.append({
                    "mode": mode, "opt": opt, "fn": k, "elf_pass": p + 1, "from_lean_pass": p,
                    **am, **sec,
                    "lean_lets": st["lets"], "lean_ite": st["ite_selects"], "lean_branches": st["branches"],
                })
                print(
                    f"  {mode:12s} -{opt} {k:8s} Lean_{p}->ELF_{p+1}: "
                    f"insns={am['insns']:4d} jcc={am['jcc']:2d} cmov={am['cmov']:2d} "
                    f"hash={am['asm_hash']} | {sec['verdict']}(leaks={sec.get('leak_count',0)}) spills={sec['spills']}"
                )

            if p < npasses:
                cur_elf, cur_lp = next_elf, next_lp
                cur_fns = parse_lprog(next_lp.read_text())
                cur_sym_map = next_sym_map

    print("[3/4] Writing summary.json and summary.md ...")
    (OUT_DIR / "summary.json").write_text(json.dumps(records, indent=2))
    md = ["# Stage 2 (`Lean -> C -> x86-64 ELF -> Lprog -> Lean`) Multi-Pass Summary\n"]
    md.append("| Mode | Tier | Function | ELF Pass (Source) | Insns | `jcc` | `cmov` | Stack Sub | Norm Asm Hash | Secrecy Verdict | Spills | `callStackSec` |")
    md.append("|---|---|---|---:|---:|---:|---:|---:|---|---|---:|---|")
    for r in records:
        md.append(
            f"| `{r['mode']}` | `-{r['opt']}` | `{r['fn']}` | `ELF_{r['elf_pass']}` (`Lean_{r['from_lean_pass']}`) "
            f"| {r['insns']} | {r['jcc']} | {r['cmov']} | {r['stack_sub']} | `{r['asm_hash']}` "
            f"| `{r['verdict']}` | {r['spills']} | `{r['callStackSec']}` |"
        )
    (OUT_DIR / "summary.md").write_text("\n".join(md) + "\n")

    print("[4/4] Emitting SiloAsm/RoundTripX64Gen.lean and RoundTripX64Match.lean ...")
    gen_lean = [LEAN_PRELUDE, "namespace SiloAsm.RoundTripX64\n"]
    proof_items = []
    for fn_name, t, mode, opt, p, code in gen_defs_for_proofs:
        gen_lean.append(code + "\n")
        proof_items.append((fn_name, t, mode))
    gen_lean.append("end SiloAsm.RoundTripX64\n")
    (X64_DIR / "SiloAsm" / "RoundTripX64Gen.lean").write_text("\n".join(gen_lean))
    thm_names = emit_match_lean(proof_items)
    olean_out = X64_DIR / ".lake" / "build" / "lib" / "lean" / "SiloAsm" / "RoundTripX64Gen.olean"
    olean_out.parent.mkdir(parents=True, exist_ok=True)
    subprocess.run(
        ["lake", "env", "lean", "--tstack=400000", "-o", str(olean_out), str(X64_DIR / "SiloAsm" / "RoundTripX64Gen.lean")],
        cwd=str(X64_DIR),
        check=True,
    )
    print(f"Done! Generated {len(records)} pass records and {len(thm_names)} kernel theorems.")


def emit_femul_modular_proof(fn_name: str, fn_code: str) -> str:
    """Slice lifted 692-node Fe.mul SSA DAG at its 16 mulAdd nodes + reduce sub-DAG."""
    defs: dict[str, str] = {}
    order: list[str] = []
    for line in fn_code.splitlines():
        m = re.match(r"\s*let (v\d+) : UInt64 := (.*)", line)
        if m:
            defs[m.group(1)] = m.group(2)
            order.append(m.group(1))

    steps = [
        ("00", "v26",  "v348", [("v0", "x"), ("v4", "y")], "x y", "0", "0"),
        ("01", "v82",  "v51",  [("v0", "x"), ("v5", "y"), ("v26", "c")], "x y c", "c", "0"),
        ("02", "v172", "v116", [("v0", "x"), ("v6", "y"), ("v82", "c")], "x y c", "c", "0"),
        ("03", "v296", "v215", [("v0", "x"), ("v7", "y"), ("v172", "c")], "x y c", "c", "0"),
        ("10", "v68",  "v55",  [("v1", "x"), ("v4", "y"), ("v51", "c")], "x y c", "c", "0"),
        ("11", "v158", "v121", [("v1", "x"), ("v5", "y"), ("v116", "c"), ("v68", "d")], "x y c d", "c", "d"),
        ("12", "v282", "v221", [("v1", "x"), ("v6", "y"), ("v215", "c"), ("v158", "d")], "x y c d", "c", "d"),
        ("13", "v424", "v329", [("v1", "x"), ("v7", "y"), ("v296", "c"), ("v282", "d")], "x y c d", "c", "d"),
        ("20", "v137", "v124", [("v2", "x"), ("v4", "y"), ("v121", "c")], "x y c", "c", "0"),
        ("21", "v261", "v224", [("v2", "x"), ("v5", "y"), ("v221", "c"), ("v137", "d")], "x y c d", "c", "d"),
        ("22", "v403", "v333", [("v2", "x"), ("v6", "y"), ("v329", "c"), ("v261", "d")], "x y c d", "c", "d"),
        ("23", "v521", "v448", [("v2", "x"), ("v7", "y"), ("v424", "c"), ("v403", "d")], "x y c d", "c", "d"),
        ("30", "v240", "v227", [("v3", "x"), ("v4", "y"), ("v224", "c")], "x y c", "c", "0"),
        ("31", "v382", "v335", [("v3", "x"), ("v5", "y"), ("v333", "c"), ("v240", "d")], "x y c d", "c", "d"),
        ("32", "v500", "v450", [("v3", "x"), ("v6", "y"), ("v448", "c"), ("v382", "d")], "x y c d", "c", "d"),
        ("33", "v584", "v534", [("v3", "x"), ("v7", "y"), ("v521", "c"), ("v500", "d")], "x y c d", "c", "d"),
    ]

    def emit_subfn(subname: str, params: str, cuts_map: dict[str, str], outs: list[str]) -> str:
        needed: set[str] = set()
        def visit(v: str):
            if v in cuts_map or v in needed:
                return
            for d in re.findall(r"\bv\d+\b", defs[v]):
                visit(d)
            needed.add(v)
        for o in outs:
            visit(o)
        s = [f"private def {subname} ({params} : UInt64) :="]
        for k, expr in cuts_map.items():
            s.append(f"  let {k} : UInt64 := {expr}")
        for v in order:
            if v in needed:
                s.append(f"  let {v} : UInt64 := {defs[v]}")
        if len(outs) == 2:
            s.append(f"  ({outs[0]}, {outs[1]})")
        else:
            s.append(f"  SecpCt.Fe.mk {outs[0]} {outs[1]} {outs[2]} {outs[3]}")
        return "\n".join(s)

    out = [
        "private theorem u64_mul_comm (x y : UInt64) : x * y = y * x := UInt64.eq_of_toBitVec_eq (BitVec.mul_comm _ _)",
        "private theorem mul32_bound (x y : UInt64) (hx : x ≤ 0xffffffff) (hy : y ≤ 0xffffffff) : x * y ≤ 0xfffffffe00000001 := by",
        "  rw [UInt64.le_iff_toNat_le] at *",
        "  change x.toNat ≤ 4294967295 at hx; change y.toNat ≤ 4294967295 at hy; change (x * y).toNat ≤ 18446744065119617025",
        "  have hle : x.toNat * y.toNat ≤ 4294967295 * 4294967295 := Nat.mul_le_mul hx hy",
        "  rw [UInt64.toNat_mul]; omega",
        "private theorem mask32_le (x : UInt64) : (x &&& 0xffffffff) ≤ 0xffffffff := by bv_decide",
        "private theorem shr32_le (x : UInt64) : (x >>> 32) ≤ 0xffffffff := by bv_decide",
        "private theorem hi32_extract (u w : UInt64) : (((u &&& (0xffffffff : UInt64)) ||| (w <<< (0x20 : UInt64))) &&& (0xffffffff00000000 : UInt64)) = (w <<< (0x20 : UInt64)) := by bv_decide",
    ]
    for tag, hi, lo, inp_pairs, params, c_arg, d_arg in steps:
        sub = f"feMulStep{tag}"
        out.append(emit_subfn(sub, params, dict(inp_pairs), [hi, lo]))
        out.append(
            f"private theorem {sub}_eq ({params} : UInt64) : {sub} {params} = SecpCt.mulAdd x y {c_arg} {d_arg} := by\n"
            f"  have hxl := mask32_le x; have hxh := shr32_le x\n"
            f"  have hyl := mask32_le y; have hyh := shr32_le y\n"
            f"  ext <;>\n"
            f"  · simp only [{sub}, SecpCt.mulAdd, SecpCt.mulWide, SecpCt.adc, SecpCt.carryOf, SecpCt.low32,\n"
            f"      u64_mul_comm (y &&& (0xffffffff : UInt64)) (x &&& (0xffffffff : UInt64)),\n"
            f"      u64_mul_comm (y >>> (32 : UInt64)) (x &&& (0xffffffff : UInt64)),\n"
            f"      u64_mul_comm (y &&& (0xffffffff : UInt64)) (x >>> (32 : UInt64)),\n"
            f"      u64_mul_comm (y >>> (32 : UInt64)) (x >>> (32 : UInt64))]\n"
            f"    have hp0 := mul32_bound _ _ hxl hyl; generalize (x &&& (0xffffffff : UInt64)) * (y &&& (0xffffffff : UInt64)) = p0\n"
            f"    have hp1 := mul32_bound _ _ hxl hyh; generalize (x &&& (0xffffffff : UInt64)) * (y >>> (32 : UInt64)) = p1\n"
            f"    have hp2 := mul32_bound _ _ hxh hyl; generalize (x >>> (32 : UInt64)) * (y &&& (0xffffffff : UInt64)) = p2\n"
            f"    have hp3 := mul32_bound _ _ hxh hyh; generalize (x >>> (32 : UInt64)) * (y >>> (32 : UInt64)) = p3\n"
            f"    clear hxl hxh hyl hyh\n"
            f"    bv_decide"
        )
    out.append(
        emit_subfn(
            "feMulRed",
            "t0 t1 t2 t3 t4 t5 t6 t7",
            {
                "v348": "t0", "v346": "(t0 &&& (0xffffffff00000000 : UInt64))",
                "v55": "t1", "v124": "t2", "v227": "t3", "v335": "t4",
                "v450": "t5", "v534": "t6", "v584": "t7",
            },
            ["v691", "v688", "v685", "v682"],
        )
    )
    out.append(
        "private theorem feMulRed_eq (t0 t1 t2 t3 t4 t5 t6 t7 : UInt64) :\n"
        "    feMulRed t0 t1 t2 t3 t4 t5 t6 t7 = SecpCt.Fe.reduce t0 t1 t2 t3 t4 t5 t6 t7 := by\n"
        "  apply fe_ext <;>\n"
        "  · simp only [feMulRed, SecpCt.Fe.reduce, SecpCt.Fe.canon, SecpCt.Fe.c, SecpCt.mulAdd, SecpCt.mulWide,\n"
        "      SecpCt.adc, SecpCt.carryOf, SecpCt.mask, SecpCt.select, SecpCt.low32]\n"
        "    bv_decide\n\n"
        "private def feMulComposed (a b : SecpCt.Fe) : SecpCt.Fe :=\n"
        "  let s00 := feMulStep00 a.a0 b.a0\n"
        "  let s01 := feMulStep01 a.a0 b.a1 s00.1\n"
        "  let s02 := feMulStep02 a.a0 b.a2 s01.1\n"
        "  let s03 := feMulStep03 a.a0 b.a3 s02.1\n"
        "  let s10 := feMulStep10 a.a1 b.a0 s01.2\n"
        "  let s11 := feMulStep11 a.a1 b.a1 s02.2 s10.1\n"
        "  let s12 := feMulStep12 a.a1 b.a2 s03.2 s11.1\n"
        "  let s13 := feMulStep13 a.a1 b.a3 s03.1 s12.1\n"
        "  let s20 := feMulStep20 a.a2 b.a0 s11.2\n"
        "  let s21 := feMulStep21 a.a2 b.a1 s12.2 s20.1\n"
        "  let s22 := feMulStep22 a.a2 b.a2 s13.2 s21.1\n"
        "  let s23 := feMulStep23 a.a2 b.a3 s13.1 s22.1\n"
        "  let s30 := feMulStep30 a.a3 b.a0 s21.2\n"
        "  let s31 := feMulStep31 a.a3 b.a1 s22.2 s30.1\n"
        "  let s32 := feMulStep32 a.a3 b.a2 s23.2 s31.1\n"
        "  let s33 := feMulStep33 a.a3 b.a3 s23.1 s32.1\n"
        "  feMulRed s00.2 s10.2 s20.2 s30.2 s31.2 s32.2 s33.2 s33.1\n\n"
        f"private theorem {fn_name}_eq_composed (a b : SecpCt.Fe) :\n"
        f"    {fn_name} a b = feMulComposed a b := by\n"
        f"  simp only [{fn_name}, feMulComposed,\n"
        "    feMulStep00, feMulStep01, feMulStep02, feMulStep03,\n"
        "    feMulStep10, feMulStep11, feMulStep12, feMulStep13,\n"
        "    feMulStep20, feMulStep21, feMulStep22, feMulStep23,\n"
        "    feMulStep30, feMulStep31, feMulStep32, feMulStep33,\n"
        "    feMulRed, hi32_extract]\n\n"
        f"theorem {fn_name}_eq (a b : SecpCt.Fe) :\n"
        f"    {fn_name} a b = SecpCt.Fe.mul a b := by\n"
        f"  rw [{fn_name}_eq_composed]\n"
        "  simp only [feMulComposed, SecpCt.Fe.mul,\n"
        "    feMulStep00_eq, feMulStep01_eq, feMulStep02_eq, feMulStep03_eq,\n"
        "    feMulStep10_eq, feMulStep11_eq, feMulStep12_eq, feMulStep13_eq,\n"
        "    feMulStep20_eq, feMulStep21_eq, feMulStep22_eq, feMulStep23_eq,\n"
        "    feMulStep30_eq, feMulStep31_eq, feMulStep32_eq, feMulStep33_eq,\n"
        "    feMulRed_eq]\n"
    )
    return "\n\n".join(out)


def emit_match_lean(proof_items: list[tuple[str, dict, str]]) -> list[str]:
    """Build RoundTripX64Match.lean from [(fn_name, target_dict, mode), ...]."""
    match_lean = [
        "import SiloAsm.RoundTripX64Gen\n"
        "import Std.Tactic.BVDecide\n\n"
        "namespace SiloAsm.RoundTripX64\n\n"
        "set_option linter.unusedSimpArgs false\n"
        "set_option maxRecDepth 16384\n"
        "set_option maxHeartbeats 6400000\n\n"
        "private theorem fe_ext {x y : SecpCt.Fe}\n"
        "    (h0 : x.a0 = y.a0) (h1 : x.a1 = y.a1) (h2 : x.a2 = y.a2) (h3 : x.a3 = y.a3) : x = y := by\n"
        "  cases x; cases y; simp_all\n\n"
        "private theorem ite_fe (c : Bool) (x y : SecpCt.Fe) :\n"
        "    @ite SecpCt.Fe (c = true) (instDecidableEqBool c true) x y =\n"
        "      SecpCt.Fe.mk (if c = true then x.a0 else y.a0) (if c = true then x.a1 else y.a1)\n"
        "                   (if c = true then x.a2 else y.a2) (if c = true then x.a3 else y.a3) := by\n"
        "  cases c <;> simp\n\n"
        "private theorem ite_bool (c x y : Bool) :\n"
        "    @ite Bool (c = true) (instDecidableEqBool c true) x y = ((c && x) || (!c && y)) := by\n"
        "  cases c <;> simp\n"
    ]
    simp_set = (
        "SecpCt.Fe.add, SecpCt.Fe.sub, SecpCt.Fe.choose, SecpCt.Fe.same, SecpCt.Fe.mul, "
        "SecpCt.Fe.canon, SecpCt.Fe.reduce, SecpCt.Fe.c, SecpCt.adc, SecpCt.sbb, "
        "SecpCt.carryOf, SecpCt.borrowOf, SecpCt.mask, SecpCt.select, SecpCt.mulWide, SecpCt.mulAdd, "
        "SecpCt.low32, rtUlt64, rtSlt64, rtMulh64, rtAshr64, bne, ite_fe, ite_bool"
    )
    thm_names = []
    for fn_name, t, mode in proof_items:
        thm = f"{fn_name}_eq"
        thm_names.append(thm)
        if t["key"] == "feChoose" and mode == "ite-u64":
            match_lean.append(
                f"theorem {thm} (m : UInt64) (hm : m = 0 ∨ m = 0xffffffffffffffff) (a b : SecpCt.Fe) :\n"
                f"    {fn_name} m a b = SecpCt.Fe.choose m a b := by\n"
                f"  obtain ⟨a0, a1, a2, a3⟩ := a\n"
                f"  obtain ⟨b0, b1, b2, b3⟩ := b\n"
                f"  rcases hm with rfl | rfl <;>\n"
                f"  · apply fe_ext <;>\n"
                f"    · simp only [{fn_name}, {simp_set}]\n"
                f"      try bv_decide\n"
            )
        elif t["key"] == "feMul":
            gen_txt = (X64_DIR / "SiloAsm" / "RoundTripX64Gen.lean").read_text()
            m_body = re.search(rf"def {fn_name}\s+.*?(?=\ndef |\nend )", gen_txt, flags=re.S)
            match_lean.append(emit_femul_modular_proof(fn_name, m_body.group(0) if m_body else ""))
        elif t["key"] == "feSame":
            match_lean.append(
                f"theorem {thm} (a b : SecpCt.Fe) :\n"
                f"    {fn_name} a b = SecpCt.Fe.same a b := by\n"
                f"  obtain ⟨a0, a1, a2, a3⟩ := a\n"
                f"  obtain ⟨b0, b1, b2, b3⟩ := b\n"
                f"  simp only [{fn_name}, {simp_set}]\n"
                f"  try bv_decide\n"
            )
        else:
            args_str = "m a b" if t["key"] == "feChoose" else "a b"
            match_lean.append(
                f"theorem {thm} {t['thm_binders']} :\n"
                f"    {fn_name} {args_str} = {t['spec_expr']} := by\n"
                f"  obtain ⟨a0, a1, a2, a3⟩ := a\n"
                f"  obtain ⟨b0, b1, b2, b3⟩ := b\n"
                f"  apply fe_ext <;>\n"
                f"  · simp only [{fn_name}, {simp_set}]\n"
                f"    try bv_decide\n"
            )
    match_lean.append("end SiloAsm.RoundTripX64\n")
    for tn in thm_names[:8]:
        match_lean.append(f"#print axioms SiloAsm.RoundTripX64.{tn}")
    (X64_DIR / "SiloAsm" / "RoundTripX64Match.lean").write_text("\n".join(match_lean) + "\n")
    return thm_names


def regen_proofs_only():
    tmap = {t["key"]: t for t in TARGETS}
    gen_text = (X64_DIR / "SiloAsm" / "RoundTripX64Gen.lean").read_text()
    fn_names = re.findall(r"^def\s+(fe\w+)\s+", gen_text, flags=re.M)
    items = []
    for fn in fn_names:
        m = re.match(r"^(feAdd|feSub|feChoose|feSame|feMul)(Mask|Ite|Bv)(O[023])P(\d+)$", fn)
        if not m:
            continue
        key, mc, _opt, _p = m.groups()
        mode = {"Mask": "mask-u64", "Ite": "ite-u64", "Bv": "naive-bitvec"}[mc]
        items.append((fn, tmap[key], mode))
    thms = emit_match_lean(items)
    print(f"Regenerated RoundTripX64Match.lean with {len(thms)} theorems.")


if __name__ == "__main__":
    if "--proofs-only" in sys.argv:
        regen_proofs_only()
    else:
        main()
