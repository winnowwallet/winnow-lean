#!/usr/bin/env python3
"""Compare, function by function, the instructions of two arm64 objects (Mach-O or ELF).

  asmdiff.py A.o B.o [--show NAME]

Each function's instructions are normalized: addresses dropped, branch targets made relative to the
function's start, relocation targets named (without Mach-O's leading underscore). Prints how many functions
have the same instruction stream, and for the others how far apart they are.
"""
import difflib
import re
import subprocess
import sys

INS = re.compile(r'^\s*([0-9a-f]+):\s+(?:[0-9a-f]{2} ){4}\s*(\S+)\s*(.*)$')
INS2 = re.compile(r'^\s*([0-9a-f]+):\s+([a-z][a-z0-9.]*)\s*(.*)$')
LABEL = re.compile(r'^([0-9a-f]+) <(.+)>:$')
RELOC = re.compile(r'^\s*([0-9a-f]+):\s+(ARM64_RELOC_\S+|R_AARCH64_\S+)\s+(\S+)')
TARGET = re.compile(r'0x([0-9a-f]+) <([^>+]+)(?:\+0x([0-9a-f]+))?>')


def norm_sym(s):
    s = s.split('+')[0].split('-')[0]
    if s.startswith('_'):
        s = s[1:]
    # local labels: Mach-O `l_.str.3` / `ltmp4`, ELF `.L.str.3` / `.rodata.str1.1`
    if re.match(r'^(l_?\.str|ltmp|\.L|\.rodata|l_)', s):
        return 'LOCAL'
    return s


def load(path):
    out = subprocess.run(['objdump', '-d', '-r', '--no-show-raw-insn', path],
                         capture_output=True, text=True, check=True).stdout
    funcs, cur, base = {}, None, 0
    for line in out.splitlines():
        m = LABEL.match(line)
        if m:
            name = norm_sym(m.group(2)) if not m.group(2).startswith(('ltmp', '$')) else None
            if name and name != 'LOCAL':
                cur, base = name, int(m.group(1), 16)
                funcs[cur] = []
            continue
        if cur is None:
            continue
        m = RELOC.match(line)
        if m:
            if funcs[cur]:
                kind = m.group(2)
                kind = {'ARM64_RELOC_BRANCH26': 'CALL', 'R_AARCH64_CALL26': 'CALL', 'R_AARCH64_JUMP26': 'CALL',
                        'ARM64_RELOC_PAGE21': 'PAGE', 'R_AARCH64_ADR_PREL_PG_HI21': 'PAGE',
                        'ARM64_RELOC_PAGEOFF12': 'OFF', 'R_AARCH64_ADD_ABS_LO12_NC': 'OFF',
                        'ARM64_RELOC_GOT_LOAD_PAGE21': 'GOTPAGE', 'R_AARCH64_ADR_GOT_PAGE': 'GOTPAGE',
                        'ARM64_RELOC_GOT_LOAD_PAGEOFF12': 'GOTOFF', 'R_AARCH64_LD64_GOT_LO12_NC': 'GOTOFF',
                        }.get(kind, kind)
                mn = funcs[cur][-1][0]
                funcs[cur][-1] = (mn, '%s(%s)' % (kind, norm_sym(m.group(3))))
            continue
        m = INS2.match(line)
        if m:
            mn, ops = m.group(2), m.group(3).split(';')[0].strip()

            def rel(t):
                return '@%+d' % (int(t.group(1), 16) - base)
            ops = TARGET.sub(rel, ops)
            funcs[cur].append((mn, re.sub(r'\s+', ' ', ops)))
    return funcs


def main():
    a, b = load(sys.argv[1]), load(sys.argv[2])
    show = sys.argv[sys.argv.index('--show') + 1] if '--show' in sys.argv else None
    same, rows = 0, []
    for name in sorted(set(a) & set(b)):
        fa = ['%s %s' % x for x in a[name]]
        fb = ['%s %s' % x for x in b[name]]
        if fa == fb:
            same += 1
            continue
        ratio = difflib.SequenceMatcher(None, fa, fb, autojunk=False).ratio()
        rows.append((ratio, name, len(fa), len(fb)))
        if show and show in name:
            for d in difflib.unified_diff(fa, fb, 'A:' + name, 'B:' + name, lineterm='', n=1):
                print(d)
    only_a, only_b = sorted(set(a) - set(b)), sorted(set(b) - set(a))
    print('functions: A=%d B=%d common=%d identical=%d' % (len(a), len(b), len(set(a) & set(b)), same))
    for ratio, name, la, lb in sorted(rows):
        print('  %.3f  %5d %5d  %s' % (ratio, la, lb, name))
    if only_a:
        print('only in A:', ' '.join(only_a)[:400])
    if only_b:
        print('only in B:', ' '.join(only_b)[:400])


if __name__ == '__main__':
    main()
