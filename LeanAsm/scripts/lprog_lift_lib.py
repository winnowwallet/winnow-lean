#!/usr/bin/env python3
"""Symbolic/CFG reconstructor from machine-checked x86-64 Lprog text to Lean 4 functions.

Supports three emitter modes:
  - mask-u64     : pure UInt64 SSA bindings; cmov/mask selects stay bitwise branchless
  - ite-u64      : UInt64 SSA bindings; cmov (`xor f (and (xor t f) (neg c))`) and bitwise
                   mask selects (`(t & m) | (f & ~m)`) lift to `if cond != 0 then t else f`
  - naive-bitvec : BitVec 64 SSA bindings (testing Lean's BitVec 64 -> Fin/Nat lowering)
"""

from dataclasses import dataclass
import sys

sys.setrecursionlimit(20000)

UN_OPS = {"sext8", "sext16", "sext32", "sext64", "zext8", "zext16", "zext32", "zext64", "not", "neg"}
BIN_OPS = {
    "add", "sub", "mul", "and", "or", "xor", "shl", "lshr", "ashr",
    "slt", "ult", "mulh", "mulhsu", "mulhu", "div", "divu", "rem", "remu",
}
MASK64 = (1 << 64) - 1


def s64(x: int) -> int:
    x &= MASK64
    return x - (1 << 64) if (x & (1 << 63)) else x


def parse_tok(w: str):
    if w.startswith("%"):
        return ("reg", w[1:])
    if w.startswith("0x"):
        return ("num", int(w, 16) & MASK64)
    if w.isdigit():
        return ("num", int(w, 10) & MASK64)
    return ("sym", w)


def parse_expr(toks, i=0):
    tk, tv = toks[i]
    if tk == "reg":
        return ("reg", tv), i + 1
    if tk == "num":
        return ("imm", tv), i + 1
    assert tk == "sym", f"unexpected expr token {toks[i]}"
    if tv in UN_OPS:
        a, j = parse_expr(toks, i + 1)
        return ("un", tv, a), j
    if tv in BIN_OPS:
        a, j = parse_expr(toks, i + 1)
        b, k = parse_expr(toks, j)
        return ("bin", tv, a, b), k
    raise ValueError(f"unknown expr op {tv}")


def parse_operand(toks, i=0):
    tk, tv = toks[i]
    if tk == "reg":
        return ("reg", tv), i + 1
    if tk == "num":
        return ("imm", tv), i + 1
    if tk == "sym" and tv == "neg" and i + 1 < len(toks) and toks[i + 1][0] == "num":
        return ("imm", (-toks[i + 1][1]) & MASK64), i + 2
    if tk == "sym" and tv == "cmp":
        _, op = toks[i + 1]
        a, j = parse_operand(toks, i + 2)
        b, k = parse_operand(toks, j)
        return ("cmp", op, a, b), k
    raise ValueError(f"unknown operand {toks[i]}")


def parse_lprog(text: str):
    fns = []
    cur = None
    for raw in text.splitlines():
        line = raw.split("#", 1)[0].strip()
        if not line:
            continue
        words = line.split()
        if words[0] == "lprog":
            continue
        if words[0] == "fn":
            cur = {"name": words[1], "addr": int(words[2], 0), "body": [], "labels": {}}
            fns.append(cur)
            continue
        toks = [parse_tok(w) for w in words]
        head = words[0]
        body = cur["body"]
        if head in ("label", "elabel"):
            lbl = toks[1][1]
            cur["labels"][lbl] = len(body)
            body.append(("label", lbl))
        elif head == "set":
            dst = toks[1][1]
            e, _ = parse_expr(toks, 2)
            body.append(("set", dst, e))
        elif head == "load":
            dst = toks[1][1]
            w = words[2]
            signed = words[3] == "s"
            a, _ = parse_expr(toks, 4)
            body.append(("load", dst, w, signed, a))
        elif head == "store":
            w = words[1]
            a, j = parse_expr(toks, 2)
            s, _ = parse_expr(toks, j)
            body.append(("store", w, a, s))
        elif head == "goto":
            body.append(("goto", toks[1][1]))
        elif head == "if":
            cnd, j = parse_operand(toks, 1)
            body.append(("if", cnd, toks[j][1]))
        elif head == "call":
            ret_addr = toks[1][1]
            if words[2] == "fn":
                body.append(("call", ret_addr, ("direct", toks[3][1])))
            else:
                body.append(("abort",))
        elif head == "tail":
            if words[1] == "fn":
                body.append(("tail", ("direct", toks[2][1])))
            else:
                body.append(("abort",))
        elif head == "ret":
            body.append(("ret",))
        elif head in ("skip", "trap", "abort", "ext", "igoto"):
            body.append((head,))
        else:
            raise ValueError(f"unhandled lprog line: {line}")
    return fns


def eval_concrete_un(op: str, x: int) -> int:
    x &= MASK64
    if op == "zext8": return x & 0xFF
    if op == "zext16": return x & 0xFFFF
    if op == "zext32": return x & 0xFFFFFFFF
    if op == "zext64": return x
    if op == "sext8": return ((x & 0xFF) ^ 0x80) - 0x80 & MASK64
    if op == "sext16": return ((x & 0xFFFF) ^ 0x8000) - 0x8000 & MASK64
    if op == "sext32": return ((x & 0xFFFFFFFF) ^ 0x80000000) - 0x80000000 & MASK64
    if op == "sext64": return x
    if op == "not": return (~x) & MASK64
    if op == "neg": return (-x) & MASK64
    raise ValueError(op)


def eval_concrete_bin(op: str, a: int, b: int) -> int:
    a &= MASK64
    b &= MASK64
    if op == "add": return (a + b) & MASK64
    if op == "sub": return (a - b) & MASK64
    if op == "mul": return (a * b) & MASK64
    if op == "and": return a & b
    if op == "or": return a | b
    if op == "xor": return a ^ b
    if op == "shl": return (a << b) & MASK64 if b < 64 else 0
    if op == "lshr": return (a >> b) & MASK64 if b < 64 else 0
    if op == "ashr": return ((s64(a) >> b) & MASK64) if b < 64 else (MASK64 if s64(a) < 0 else 0)
    if op == "ult": return 1 if a < b else 0
    if op == "slt": return 1 if s64(a) < s64(b) else 0
    if op == "mulhu": return ((a * b) >> 64) & MASK64
    if op == "mulh": return ((s64(a) * s64(b)) >> 64) & MASK64
    if op == "divu": return MASK64 if b == 0 else (a // b) & MASK64
    if op == "remu": return a if b == 0 else (a % b) & MASK64
    if op == "div":
        if b == 0: return MASK64
        sa, sb = s64(a), s64(b)
        q = int(abs(sa) // abs(sb)) * (-1 if (sa < 0) ^ (sb < 0) else 1)
        return q & MASK64
    if op == "rem":
        if b == 0: return a
        sa, sb = s64(a), s64(b)
        q = int(abs(sa) // abs(sb)) * (-1 if (sa < 0) ^ (sb < 0) else 1)
        return (sa - q * sb) & MASK64
    raise ValueError(op)


def eval_cmp_concrete(op: str, a: int, b: int) -> bool:
    a &= MASK64
    b &= MASK64
    if op == "eq": return a == b
    if op == "ne": return a != b
    if op == "ltu": return a < b
    if op == "geu": return a >= b
    if op == "lt": return s64(a) < s64(b)
    if op == "ge": return s64(a) >= s64(b)
    raise ValueError(op)


class Reconstructor:
    """Hash-consed symbolic DAG builder over Lprog."""

    def __init__(self, fns, emitter_mode="mask-u64", ret_kind="fe"):
        self.fns = fns
        self.mode = emitter_mode
        self.ret_kind = ret_kind  # "fe" or "bool"
        self.nodes = {}       # key -> node_id
        self.node_defs = []   # list of node tuples

    def intern(self, spec):
        if spec[0] == "const":
            return spec
        nid = self.nodes.get(spec)
        if nid is None:
            nid = ("var", len(self.node_defs))
            self.nodes[spec] = nid
            self.node_defs.append(spec)
        return nid

    def def_of(self, val):
        if val[0] == "var":
            return self.node_defs[val[1]]
        return val

    def mk_un(self, op: str, v):
        if v[0] == "const":
            return ("const", eval_concrete_un(op, v[1]))
        if op == "zext64" or op == "sext64":
            return v
        zmasks = {"zext8": 0xFF, "zext16": 0xFFFF, "zext32": 0xFFFFFFFF}
        if op in zmasks:
            m = zmasks[op]
            if v[0] == "ptr":
                # Aligned heap/stack pointers have low 3 bits 0, and sub-register masking of
                # setcc clobbered pointers only ever inspects low bits via `& 1` -> handled below.
                pass
            vd = self.def_of(v)
            if vd[0] == "un" and vd[1] == op:
                return v
            if vd[0] == "bin" and vd[1] == "and" and vd[3][0] == "const":
                if (vd[3][1] & m) == 0:
                    return ("const", 0)
                if (vd[3][1] & m) == m:
                    return self.mk_un(op, vd[2])
            if vd[0] == "bin" and vd[1] == "or":
                return self.mk_bin("or", self.mk_un(op, vd[2]), self.mk_un(op, vd[3]))
        return self.intern(("un", op, v))

    def mk_bin(self, op: str, a, b):
        if (op in ("xor", "sub")) and a == b:
            return ("const", 0)
        if op in ("and", "mul") and (a == ("const", 0) or b == ("const", 0)):
            return ("const", 0)
        if op in ("add", "or", "xor", "sub", "shl", "lshr", "ashr") and b == ("const", 0):
            return a
        if op in ("add", "or", "xor") and a == ("const", 0):
            return b
        if op == "xor" and b == ("const", MASK64):
            return self.mk_un("not", a)
        if op == "xor" and a == ("const", MASK64):
            return self.mk_un("not", b)
        if op == "and" and b == ("const", MASK64):
            return a
        if op == "and" and a == ("const", MASK64):
            return b
        # Pointer arithmetic: ('ptr', base, off) +/- const
        if a[0] == "ptr" and b[0] == "const":
            if op == "add":
                return ("ptr", a[1], a[2] + s64(b[1]))
            if op == "sub":
                return ("ptr", a[1], a[2] - s64(b[1]))
            if op == "and" and b[1] == 1:
                # lean_is_scalar on aligned heap pointer is always 0
                return ("const", 0)
        if b[0] == "ptr" and a[0] == "const" and op == "add":
            return ("ptr", b[1], b[2] + s64(a[1]))
        if a[0] == "const" and b[0] == "const":
            return ("const", eval_concrete_bin(op, a[1], b[1]))

        # Detect select idioms in `ite-u64` mode:
        if self.mode == "ite-u64":
            sel = self._match_select(op, a, b)
            if sel is not None:
                return sel

        return self.intern(("bin", op, a, b))

    def _match_select(self, op: str, a, b):
        # Pattern 1 (x86 cmov in machine-checked): xor F (and (xor T F) (neg C))
        if op == "xor":
            for f_side, other in ((a, b), (b, a)):
                od = self.def_of(other)
                if od[0] == "bin" and od[1] == "and":
                    x1, x2 = od[2], od[3]
                    for xtf, msk in ((x1, x2), (x2, x1)):
                        xtf_d = self.def_of(xtf)
                        msk_d = self.def_of(msk)
                        if xtf_d[0] == "bin" and xtf_d[1] == "xor":
                            u, v = xtf_d[2], xtf_d[3]
                            t_side = v if u == f_side else (u if v == f_side else None)
                            if t_side is not None:
                                if msk_d[0] == "un" and msk_d[1] == "neg":
                                    return self.intern(("ite_nz", msk_d[2], t_side, f_side))
                                if msk_d[0] == "bin" and msk_d[1] == "sub" and msk_d[2] == ("const", 0):
                                    return self.intern(("ite_nz", msk_d[3], t_side, f_side))
        # Pattern 2 (bitwise mask choose): or (and T M) (and F (not M))
        if op == "or":
            ad, bd = self.def_of(a), self.def_of(b)
            if ad[0] == "bin" and ad[1] == "and" and bd[0] == "bin" and bd[1] == "and":
                for m_cand, t_cand in ((ad[2], ad[3]), (ad[3], ad[2])):
                    for nm_cand, f_cand in ((bd[2], bd[3]), (bd[3], bd[2])):
                        nmd = self.def_of(nm_cand)
                        if nmd == ("un", "not", m_cand):
                            return self.intern(("ite_nz", m_cand, t_cand, f_cand))
        return None

    def eval_expr(self, regs: dict, e):
        k = e[0]
        if k == "reg":
            return regs.get(e[1], ("const", 0))
        if k == "imm":
            return ("const", e[1])
        if k == "un":
            return self.mk_un(e[1], self.eval_expr(regs, e[2]))
        if k == "bin":
            return self.mk_bin(e[1], self.eval_expr(regs, e[2]), self.eval_expr(regs, e[3]))
        raise ValueError(e)

    def eval_operand_val(self, regs: dict, opnd):
        if opnd[0] == "reg":
            return regs.get(opnd[1], ("const", 0))
        if opnd[0] == "imm":
            return ("const", opnd[1])
        raise ValueError(opnd)

    def run(self, fn_idx: int, arg_specs: list):
        regs = {"rsp": ("ptr", ("stack",), 0), "df": ("const", 0)}
        reg_names = ["rdi", "rsi", "rdx", "rcx", "r8", "r9"]
        for rname, spec in zip(reg_names, arg_specs):
            if spec.startswith("fe:"):
                oname = spec.split(":")[1]
                regs[rname] = ("ptr", ("obj", oname), 0)
            elif spec.startswith("u64:"):
                pname = spec.split(":")[1]
                regs[rname] = self.intern(("param", pname))
            else:
                raise ValueError(spec)
        mem = {("stack", 0): ("const", 0xDEADBEEF)}
        # Pre-populate input Fe limbs and exclusive refcounts (m_rc = 1)
        for spec in arg_specs:
            if spec.startswith("fe:"):
                oname = spec.split(":")[1]
                mem[("obj", oname, 0)] = ("const", 1)
                for idx, off in enumerate((8, 16, 24, 32)):
                    mem[("obj", oname, off)] = self.intern(("field", oname, f"a{idx}"))
        return self._step(fn_idx, 0, [], regs, mem, 0)

    def _load(self, mem: dict, w: str, signed: bool, addr):
        assert addr[0] == "ptr", f"symbolic/non-ptr load address: {addr}"
        base, off = addr[1], addr[2]
        key = base + (off,)
        if base[0] == "obj" and 0 <= off < 8:
            # Header bytes: offset 0..3 holds m_rc = 1, offset 4..7 holds tag/cs_sz = 0
            return ("const", 1 if off == 0 else 0)
        val = mem.get(key, ("const", 0))
        if w == "b1": val = self.mk_un("sext8" if signed else "zext8", val)
        elif w == "b2": val = self.mk_un("sext16" if signed else "zext16", val)
        elif w == "b4": val = self.mk_un("sext32" if signed else "zext32", val)
        return val

    def _store(self, mem: dict, w: str, addr, val):
        assert addr[0] == "ptr", f"symbolic/non-ptr store address: {addr}"
        base, off = addr[1], addr[2]
        if w == "b1": val = self.mk_un("zext8", val)
        elif w == "b2": val = self.mk_un("zext16", val)
        elif w == "b4": val = self.mk_un("zext32", val)
        mem[base + (off,)] = val

    def _step(self, fn_idx: int, pc: int, callstack: list, regs: dict, mem: dict, steps: int):
        while True:
            steps += 1
            if steps > 120000:
                raise RuntimeError("step limit exceeded")
            fn = self.fns[fn_idx]
            ins = fn["body"][pc]
            op = ins[0]
            if op == "label" or op == "skip":
                pc += 1
            elif op == "set":
                regs[ins[1]] = self.eval_expr(regs, ins[2])
                pc += 1
            elif op == "load":
                av = self.eval_expr(regs, ins[4])
                regs[ins[1]] = self._load(mem, ins[2], ins[3], av)
                pc += 1
            elif op == "store":
                av = self.eval_expr(regs, ins[2])
                sv = self.eval_expr(regs, ins[3])
                self._store(mem, ins[1], av, sv)
                pc += 1
            elif op == "goto":
                pc = fn["labels"][ins[1]]
            elif op == "if":
                _, cmp_op, oa, ob = ins[1]
                va = self.eval_operand_val(regs, oa)
                vb = self.eval_operand_val(regs, ob)
                # Pointer tag / null comparisons against 0
                if va[0] == "ptr" and vb == ("const", 0) and cmp_op in ("eq", "ne"):
                    taken = (cmp_op == "ne")
                    pc = fn["labels"][ins[2]] if taken else pc + 1
                    continue
                if va[0] == "const" and vb[0] == "const":
                    taken = eval_cmp_concrete(cmp_op, va[1], vb[1])
                    pc = fn["labels"][ins[2]] if taken else pc + 1
                    continue
                # Data-dependent branch! Fork both paths cleanly
                t_res = self._step(fn_idx, fn["labels"][ins[2]], list(callstack), dict(regs), dict(mem), steps)
                f_res = self._step(fn_idx, pc + 1, list(callstack), dict(regs), dict(mem), steps)
                return ("branch", cmp_op, va, vb, t_res, f_res)
            elif op == "call":
                tgt_fn = ins[2][1]
                # Lift pushed return address (`rsp - 8`) before `call`, and adds `+ 8` at `pc + 1`
                callstack.append((fn_idx, pc + 1, regs.get("rsp"), regs.get("rbp")))
                fn_idx, pc = tgt_fn, 0
            elif op == "tail":
                fn_idx, pc = ins[1][1], 0
            elif op == "ret":
                if callstack:
                    fn_idx, pc, _, _ = callstack.pop()
                else:
                    return self._extract_return(regs, mem)
            elif op == "abort":
                if pc + 1 < len(fn["body"]) and fn["body"][pc + 1][0] != "abort":
                    alloc_base = ("alloc", steps)
                    mem[alloc_base + (0,)] = ("const", 1)
                    regs["rax"] = ("ptr", alloc_base, 0)
                    pc += 1
                elif callstack:
                    alloc_base = ("alloc", steps)
                    mem[alloc_base + (0,)] = ("const", 1)
                    regs["rax"] = ("ptr", alloc_base, 0)
                    fn_idx, pc, saved_rsp, saved_rbp = callstack.pop()
                    if saved_rsp is not None:
                        regs["rsp"] = saved_rsp
                    if saved_rbp is not None:
                        regs["rbp"] = saved_rbp
                else:
                    raise RuntimeError(f"reached terminal abort in {fn['name']} at pc={pc}")
            else:
                raise RuntimeError(f"unexpected op {ins}")

    def _extract_return(self, regs: dict, mem: dict):
        rax = regs["rax"]
        if self.ret_kind == "fe":
            assert rax[0] == "ptr", f"expected Fe pointer in rax, got {rax}"
            base, off = rax[1], rax[2]
            assert off == 0
            words = [mem[base + (o,)] for o in (8, 16, 24, 32)]
            return ("fe", words)
        elif self.ret_kind == "bool":
            return ("bool", rax)
        raise ValueError(self.ret_kind)
