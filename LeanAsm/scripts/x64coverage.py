#!/usr/bin/env python3
"""How much of an x86-64 ELF's functions machine-checked's decoder reads.

  scripts/x64coverage.py IMAGE.elf LISTING [PATTERN]

LISTING is `decompile --listing` of the image (or of a copy with fewer symbols): each instruction's address,
length and kind, with "(bytes the decoder does not read)" where it stops. A function is decoded from its
start, so the first such place is where the lift of that function ends. For the functions whose names match
PATTERN (SecpCt by default): how many are read whole, and what instruction stops each of the others.
"""
import bisect, collections, re, subprocess, sys

image, listing = sys.argv[1], sys.argv[2]
pattern = re.compile(sys.argv[3] if len(sys.argv) > 3 else "SecpCt")

functions = []
for line in subprocess.run(["nm", "-S", "--defined-only", image], capture_output=True, text=True,
                           check=True).stdout.splitlines():
    parts = line.split()
    if len(parts) == 4 and parts[2] in "tT" and pattern.search(parts[3]):
        functions.append((int(parts[0], 16), int(parts[1], 16), parts[3]))
functions.sort()

rows = []
for line in open(listing):
    m = re.match(r"^([0-9a-f]+) (\d+) (.*)$", line.rstrip())
    if m:
        rows.append((int(m.group(1), 16), m.group(3)))
addresses = [r[0] for r in rows]

lo, hi = functions[0][0], functions[-1][0] + functions[-1][1]
disassembly = {}
for line in subprocess.run(["objdump", "-d", "--no-show-raw-insn", "--x86-asm-syntax=att", image,
                            f"--start-address={lo:#x}", f"--stop-address={hi:#x}"],
                           capture_output=True, text=True, check=True).stdout.splitlines():
    m = re.match(r"^\s*([0-9a-f]+):\s+(\S+)", line)
    if m:
        disassembly[int(m.group(1), 16)] = m.group(2)

whole = read = unread = total = 0
stops = collections.Counter()
cut = []
for addr, size, name in functions:
    i = bisect.bisect_left(addresses, addr)
    stop = None
    while i < len(rows) and rows[i][0] < addr + size:
        if rows[i][1].startswith("(bytes"):
            stop = rows[i][0]
            break
        read += 1
        i += 1
    total += size
    if stop is None:
        whole += 1
    else:
        unread += addr + size - stop
        op = disassembly.get(stop, "?")
        if op == "lock":
            op = "lock " + disassembly.get(stop + 1, "?")
        stops[op] += 1
        cut.append(f"  {name} at +{stop - addr} of {size}: {op}")
print(f"functions: {len(functions)}")
print(f"read whole: {whole}")
print(f"cut short: {len(functions) - whole}")
print(f"instructions read: {read}")
print(f"bytes not read: {unread} of {total} ({100 * unread / total:.1f}%)")
print("what stops the decoder: " + ", ".join(f"{k} {v}" for k, v in stops.most_common()))
print("the functions cut short:")
print("\n".join(cut))
