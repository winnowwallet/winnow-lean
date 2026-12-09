#!/usr/bin/env python3
"""Writes a small ELF64 executable that holds some functions of a larger one: the same bytes at the same
addresses, and nothing else.

  scripts/elf-extract-functions.py IN.elf OUT.elf NAME [NAME ...]

`decompile --to lean` writes a program's whole memory into a Lean module, which for Silo's image is 2.4 MB of
it. The functions asked about here are a few hundred bytes each. The output has one loaded segment, from the
first named function's first byte to the last one's last, copied from IN.elf; a symbol for each named
function; and the first named function as its entry (the lifter wants an entry that is a function).

What this adds to what has to be trusted is small and checkable: that the bytes written are the image's.
The script checks it by reading the output back, and prints each function's address, size and SHA-256 so
that anyone can compare them with the image by other means (objdump, dd).
"""
import hashlib, struct, sys

src, dst, names = sys.argv[1], sys.argv[2], sys.argv[3:]
image = open(src, "rb").read()
assert image[:6] == b"\x7fELF\x02\x01" and struct.unpack_from("<HH", image, 0x10) == (2, 62), \
    "not an x86-64 ELF64 executable"
phoff, shoff = struct.unpack_from("<QQ", image, 0x20)
phentsize, phnum, shentsize, shnum = struct.unpack_from("<HHHH", image, 0x36)

segments = []
for i in range(phnum):
    kind, _, off, vaddr, _, filesz, _, _ = struct.unpack_from("<IIQQQQQQ", image, phoff + i * phentsize)
    if kind == 1:
        segments.append((vaddr, off, filesz))

def bytes_at(addr, size):
    for vaddr, off, filesz in segments:
        if vaddr <= addr and addr + size <= vaddr + filesz:
            return image[off + addr - vaddr: off + addr - vaddr + size]
    raise SystemExit(f"{addr:#x}+{size} is not in one loaded segment")

found = {}
for i in range(shnum):
    _, kind, _, _, off, size, link = struct.unpack_from("<IIQQQQI", image, shoff + i * shentsize)
    if kind != 2:
        continue
    strings = struct.unpack_from("<Q", image, shoff + link * shentsize + 0x18)[0]
    for e in range(off, off + size, 24):
        st_name, info, _, shndx, value, st_size = struct.unpack_from("<IBBHQQ", image, e)
        name = image[strings + st_name: image.index(b"\0", strings + st_name)].decode()
        if name in names and info % 16 == 2 and st_size > 0:
            found[name] = (value, st_size)
missing = [n for n in names if n not in found]
assert not missing, f"no sized function symbol: {missing}"

lo = min(a for a, _ in found.values())
hi = max(a + s for a, s in found.values())
text = bytes_at(lo, hi - lo)

strtab = b"\0"
symtab = b"\0" * 24
for name in names:
    addr, size = found[name]
    symtab += struct.pack("<IBBHQQ", len(strtab), 0x12, 0, 1, addr, size)  # GLOBAL FUNC in section 1
    strtab += name.encode() + b"\0"
shstrtab = b"\0.text\0.symtab\0.strtab\0.shstrtab\0"

text_off = 0x1000 + (lo & 0xFFF)
sym_off = (text_off + len(text) + 7) & ~7
str_off = sym_off + len(symtab)
shstr_off = str_off + len(strtab)
sh_off = (shstr_off + len(shstrtab) + 7) & ~7

def shdr(name, kind, flags, addr, off, size, link=0, info=0, align=1, entsize=0):
    return struct.pack("<IIQQQQIIQQ", name, kind, flags, addr, off, size, link, info, align, entsize)

out = bytearray(sh_off + 5 * 64)
out[0:16] = b"\x7fELF\x02\x01\x01" + b"\0" * 9
struct.pack_into("<HHIQQQIHHHHHH", out, 16, 2, 62, 1, found[names[0]][0], 64, sh_off, 0, 64, 56, 1, 64, 5, 4)
struct.pack_into("<IIQQQQQQ", out, 64, 1, 5, text_off, lo, lo, len(text), len(text), 0x1000)
out[text_off:text_off + len(text)] = text
out[sym_off:sym_off + len(symtab)] = symtab
out[str_off:str_off + len(strtab)] = strtab
out[shstr_off:shstr_off + len(shstrtab)] = shstrtab
out[sh_off:] = (shdr(0, 0, 0, 0, 0, 0) +
                shdr(1, 1, 6, lo, text_off, len(text), align=16) +
                shdr(7, 2, 0, 0, sym_off, len(symtab), link=3, info=1, align=8, entsize=24) +
                shdr(15, 3, 0, 0, str_off, len(strtab)) +
                shdr(23, 3, 0, 0, shstr_off, len(shstrtab)))
open(dst, "wb").write(out)

back = open(dst, "rb").read()
print(f"{dst}: {len(text)} bytes of {src} at {lo:#x}")
for name in names:
    addr, size = found[name]
    mine = back[text_off + addr - lo: text_off + addr - lo + size]
    assert mine == bytes_at(addr, size)
    print(f"  {name}  {addr:#x}  {size} bytes  sha256 {hashlib.sha256(mine).hexdigest()}")
