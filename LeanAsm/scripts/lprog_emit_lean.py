#!/usr/bin/env python3
"""Emit compilable Lean 4 definitions from a Reconstructor's symbolic DAG."""

from lprog_lift_lib import MASK64, Reconstructor


def collect_needed(rec: Reconstructor, tree) -> set:
    needed = set()
    seen_vals = set()

    def visit_val(v):
        if v[0] != "var" or v[1] in seen_vals:
            return
        seen_vals.add(v[1])
        spec = rec.node_defs[v[1]]
        kind = spec[0]
        if kind in ("param", "field"):
            pass
        elif kind == "un":
            visit_val(spec[2])
        elif kind == "bin":
            visit_val(spec[2])
            visit_val(spec[3])
        elif kind == "ite_nz":
            visit_val(spec[1])
            visit_val(spec[2])
            visit_val(spec[3])
        needed.add(v[1])

    def visit_tree(t):
        if t[0] == "fe":
            for w in t[1]:
                visit_val(w)
        elif t[0] == "bool":
            visit_val(t[1])
        elif t[0] == "branch":
            visit_val(t[2])
            visit_val(t[3])
            visit_tree(t[4])
            visit_tree(t[5])

    visit_tree(tree)
    return needed


def fmt_hex(n: int, bv: bool) -> str:
    n &= MASK64
    if bv:
        return f"(0x{n:x}#64)"
    return f"(0x{n:x} : UInt64)"


def emit_lean_fn(
    rec: Reconstructor,
    tree,
    fn_name: str,
    sig_args: str,
    ret_type: str,
) -> tuple[str, dict]:
    bv = rec.mode == "naive-bitvec"
    ty = "BitVec 64" if bv else "UInt64"
    needed = sorted(collect_needed(rec, tree))

    def val_str(v) -> str:
        if v[0] == "const":
            return fmt_hex(v[1], bv)
        assert v[0] == "var", f"unexpected non-var {v}"
        return f"v{v[1]}"

    lines = [f"def {fn_name} {sig_args} : {ret_type} :="]
    ite_selects = 0

    for nid in needed:
        spec = rec.node_defs[nid]
        k = spec[0]
        if k == "param":
            rhs = f"{spec[1]}.toBitVec" if bv else spec[1]
        elif k == "field":
            rhs = f"{spec[1]}.{spec[2]}.toBitVec" if bv else f"{spec[1]}.{spec[2]}"
        elif k == "un":
            op, x = spec[1], val_str(spec[2])
            if op == "zext8": rhs = f"({x} &&& {fmt_hex(0xFF, bv)})"
            elif op == "zext16": rhs = f"({x} &&& {fmt_hex(0xFFFF, bv)})"
            elif op == "zext32": rhs = f"({x} &&& {fmt_hex(0xFFFFFFFF, bv)})"
            elif op == "sext8": rhs = f"((({x} &&& {fmt_hex(0xFF, bv)}) ^^^ {fmt_hex(0x80, bv)}) - {fmt_hex(0x80, bv)})"
            elif op == "sext16": rhs = f"((({x} &&& {fmt_hex(0xFFFF, bv)}) ^^^ {fmt_hex(0x8000, bv)}) - {fmt_hex(0x8000, bv)})"
            elif op == "sext32": rhs = f"((({x} &&& {fmt_hex(0xFFFFFFFF, bv)}) ^^^ {fmt_hex(0x80000000, bv)}) - {fmt_hex(0x80000000, bv)})"
            elif op == "not": rhs = f"(~~~{x})"
            elif op == "neg": rhs = f"({fmt_hex(0, bv)} - {x})"
            else: raise ValueError(op)
        elif k == "ite_nz":
            ite_selects += 1
            c, t, f = val_str(spec[1]), val_str(spec[2]), val_str(spec[3])
            rhs = f"(if {c} != {fmt_hex(0, bv)} then {t} else {f})"
        elif k == "bin":
            op, a, b = spec[1], val_str(spec[2]), val_str(spec[3])
            if op == "add": rhs = f"({a} + {b})"
            elif op == "sub": rhs = f"({a} - {b})"
            elif op == "mul": rhs = f"({a} * {b})"
            elif op == "and": rhs = f"({a} &&& {b})"
            elif op == "or": rhs = f"({a} ||| {b})"
            elif op == "xor": rhs = f"({a} ^^^ {b})"
            elif op == "shl":
                rhs = f"({a} <<< ({b}).toNat)" if bv else f"({a} <<< {b})"
            elif op == "lshr":
                rhs = f"({a} >>> ({b}).toNat)" if bv else f"({a} >>> {b})"
            elif op == "ashr":
                if bv:
                    rhs = f"(BitVec.sshiftRight {a} ({b}).toNat)"
                elif spec[3] == ("const", 63):
                    rhs = f"((0 : UInt64) - ({a} >>> (63 : UInt64)))"
                elif spec[3][0] == "const":
                    sh = spec[3][1] & 63
                    rhs = f"(({a} >>> ({sh} : UInt64)) ||| (((0 : UInt64) - ({a} >>> (63 : UInt64))) <<< ({64 - sh} : UInt64)))"
                else:
                    rhs = f"(rtAshr64 {a} {b})"
            elif op == "ult":
                if bv:
                    rhs = f"(if BitVec.ult {a} {b} then 1#64 else 0#64)"
                else:
                    rhs = f"(rtUlt64 {a} {b})"
            elif op == "slt":
                if bv:
                    rhs = f"(if BitVec.slt {a} {b} then 1#64 else 0#64)"
                else:
                    rhs = f"(rtSlt64 {a} {b})"
            elif op == "mulhu":
                if bv:
                    rhs = f"(((({a}).zeroExtend 128 * ({b}).zeroExtend 128) >>> 64).truncate 64)"
                else:
                    rhs = f"(SecpCt.mulWide {a} {b}).1"
            elif op == "mulh":
                if bv:
                    rhs = f"(((({a}).signExtend 128 * ({b}).signExtend 128) >>> 64).truncate 64)"
                else:
                    rhs = f"(rtMulh64 {a} {b})"
            else:
                raise ValueError(f"unhandled binop {op}")
        else:
            raise ValueError(spec)
        lines.append(f"  let v{nid} : {ty} := {rhs}")

    branch_nodes = 0

    def render_tree(t, indent="  ") -> list[str]:
        nonlocal branch_nodes
        if t[0] == "fe":
            ws = [val_str(w) for w in t[1]]
            if bv:
                ws = [f"(UInt64.ofBitVec {w})" for w in ws]
            return [f"{indent}SecpCt.Fe.mk {' '.join(ws)}"]
        if t[0] == "bool":
            rv = val_str(t[1])
            z = fmt_hex(0, bv)
            return [f"{indent}({rv} &&& {fmt_hex(1, bv)}) != {z}"]
        if t[0] == "branch":
            branch_nodes += 1
            _, cmp_op, va, vb, tr, fr = t
            sa, sb = val_str(va), val_str(vb)
            if cmp_op == "eq": cstr = f"{sa} == {sb}"
            elif cmp_op == "ne": cstr = f"{sa} != {sb}"
            elif cmp_op == "ltu": cstr = f"BitVec.ult {sa} {sb}" if bv else f"{sa} < {sb}"
            elif cmp_op == "geu": cstr = f"!BitVec.ult {sa} {sb}" if bv else f"{sa} ≥ {sb}"
            elif cmp_op == "lt":
                cstr = f"BitVec.slt {sa} {sb}" if bv else f"({sa} ^^^ 0x8000000000000000) < ({sb} ^^^ 0x8000000000000000)"
            elif cmp_op == "ge":
                cstr = f"!BitVec.slt {sa} {sb}" if bv else f"({sa} ^^^ 0x8000000000000000) ≥ ({sb} ^^^ 0x8000000000000000)"
            else:
                raise ValueError(cmp_op)
            out = [f"{indent}if {cstr} then"]
            out.extend(render_tree(tr, indent + "  "))
            out.append(f"{indent}else")
            out.extend(render_tree(fr, indent + "  "))
            return out
        raise ValueError(t)

    lines.extend(render_tree(tree, "  "))
    stats = {"lets": len(needed), "ite_selects": ite_selects, "branches": branch_nodes}
    return "\n".join(lines), stats


LEAN_PRELUDE = """import SecpCt.Field

set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

@[inline] def rtUlt64 (a b : UInt64) : UInt64 :=
  ((((~~~a) &&& b) ||| (((~~~a) ||| b) &&& (a - b))) >>> (63 : UInt64))

@[inline] def rtSlt64 (a b : UInt64) : UInt64 :=
  rtUlt64 (a ^^^ (0x8000000000000000 : UInt64)) (b ^^^ (0x8000000000000000 : UInt64))

@[inline] def rtMulh64 (a b : UInt64) : UInt64 :=
  (SecpCt.mulWide a b).1 - (((0 : UInt64) - (a >>> (63 : UInt64))) &&& b) -
    (((0 : UInt64) - (b >>> (63 : UInt64))) &&& a)

@[inline] def rtAshr64 (a b : UInt64) : UInt64 :=
  let sh := b &&& (63 : UInt64)
  let sgn := (0 : UInt64) - (a >>> (63 : UInt64))
  (a >>> sh) ||| ((sgn <<< ((63 : UInt64) - sh)) <<< (1 : UInt64))
"""
