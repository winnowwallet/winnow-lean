#!/usr/bin/env python3
"""What an x86-64 ELF's functions are made of, for the functions whose names match a pattern.

  scripts/x64census.py IMAGE.elf [PATTERN] [--functions]

For each matching function: its instructions, conditional jumps, calls, vector (SSE/AVX) instructions,
divisions, multiplies and conditional moves, as objdump disassembles them. The totals answer what a lifter
that reads integer instructions only will meet, and what a timing review has to look at.
"""
import collections, re, subprocess, sys

image = sys.argv[1]
pattern = re.compile(sys.argv[2] if len(sys.argv) > 2 and not sys.argv[2].startswith("--") else "SecpCt")
per_function = "--functions" in sys.argv

text = subprocess.run(["objdump", "-d", "--no-show-raw-insn", "--x86-asm-syntax=att", image],
                      capture_output=True, text=True, check=True).stdout
# A function ends where its symbol's size says, not at the next label: the linker fills the gap between
# two functions with int3, which is not code of either.
ends = {}
for line in subprocess.run(["nm", "-S", "--defined-only", image], capture_output=True, text=True,
                           check=True).stdout.splitlines():
    parts = line.split()
    if len(parts) == 4 and parts[2] in "tT":
        ends[parts[3]] = int(parts[0], 16) + int(parts[1], 16)
JCC = re.compile(r"^j(?!mp)[a-z]+$")
counts = collections.OrderedDict()
vector_kinds = collections.Counter()
name = None
for line in text.splitlines():
    m = re.match(r"^[0-9a-f]+ <(.+)>:$", line)
    if m:
        name = m.group(1) if pattern.search(m.group(1)) else None
        if name:
            counts[name] = collections.Counter()
        continue
    if not name:
        continue
    m = re.match(r"^\s*([0-9a-f]+):\s+(\S+)\s*(.*)$", line)
    if not m or int(m.group(1), 16) >= ends.get(name, 1 << 64):
        continue
    op, args = m.group(2), m.group(3)
    c = counts[name]
    c["insns"] += 1
    if JCC.match(op):
        c["jcc"] += 1
    elif op.startswith("call"):
        c["call"] += 1
        if "*" in args:
            c["call*"] += 1
    elif op.startswith("jmp") and "*" in args:
        c["jmp*"] += 1
    if "%xmm" in args or "%ymm" in args or "%zmm" in args:
        c["vector"] += 1
        vector_kinds[op] += 1
    if re.match(r"^i?div[bwlq]?$", op):
        c["div"] += 1
    if re.match(r"^i?mul[bwlqx]?$", op):
        c["mul"] += 1
    if op.startswith("cmov"):
        c["cmov"] += 1
    if op.startswith("set"):
        c["setcc"] += 1
    if op in ("ud2", "int3"):
        c["trap"] += 1
    if op == "lock" or args.startswith("lock"):
        c["lock"] += 1

keys = ["insns", "jcc", "call", "call*", "jmp*", "vector", "div", "mul", "cmov", "setcc", "trap", "lock"]
if per_function:
    print("function\t" + "\t".join(keys))
    for f, c in counts.items():
        print(f + "\t" + "\t".join(str(c[k]) for k in keys))
total = collections.Counter()
for c in counts.values():
    total.update(c)
with_vector = sum(1 for c in counts.values() if c["vector"])
print(f"functions: {len(counts)}")
print(f"functions with a vector instruction: {with_vector}")
for k in keys:
    print(f"{k}: {total[k]}")
print("vector instructions by kind: " + ", ".join(f"{k} {v}" for k, v in vector_kinds.most_common()))
