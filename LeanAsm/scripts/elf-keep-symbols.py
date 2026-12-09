#!/usr/bin/env python3
"""Copies an ELF64 file, keeping as symbols of code only those whose names match a pattern.

  scripts/elf-keep-symbols.py IN.elf OUT.elf PATTERN

A lifter that takes "the functions of an ELF" from its symbol table lifts all of them. Silo's image has
about 5,000 functions, and the question here is about a hundred of them. This marks every other symbol of
code as absolute (st_shndx = SHN_ABS), which such a lifter passes over. Nothing else in the file changes:
not a byte of any loaded segment, which is checked, so the copy is the same program in memory.
"""
import hashlib, re, struct, sys

src, dst, pattern = sys.argv[1], sys.argv[2], re.compile(sys.argv[3])
data = bytearray(open(src, "rb").read())
assert data[:6] == b"\x7fELF\x02\x01", "not a little-endian ELF64 file"
phoff, shoff = struct.unpack_from("<QQ", data, 0x20)
phentsize, phnum, shentsize, shnum = struct.unpack_from("<HHHH", data, 0x36)

def loaded(buf):
    out = []
    for i in range(phnum):
        kind, _, off, vaddr, _, filesz, _, _ = struct.unpack_from("<IIQQQQQQ", buf, phoff + i * phentsize)
        if kind == 1:
            out.append((vaddr, off, filesz, hashlib.sha256(bytes(buf[off:off + filesz])).hexdigest()))
    return out

def section(i):
    name, kind, flags, addr, off, size, link, info, align, entsize = struct.unpack_from(
        "<IIQQQQIIQQ", data, shoff + i * shentsize)
    return kind, flags, addr, off, size, link

before = loaded(data)
kept = dropped = 0
for i in range(shnum):
    kind, _, _, off, size, link = section(i)
    if kind != 2:  # SHT_SYMTAB
        continue
    for vaddr, loff, filesz, _ in before:
        assert off + size <= loff or loff + filesz <= off, "the symbol table is in a loaded segment"
    strings = section(link)[3]
    for e in range(off, off + size, 24):
        st_name, info, _, shndx = struct.unpack_from("<IBBH", data, e)
        if info % 16 not in (0, 2) or shndx == 0 or shndx >= shnum:
            continue
        if not section(shndx)[1] & 4:  # SHF_EXECINSTR
            continue
        end = data.index(b"\0", strings + st_name)
        name = data[strings + st_name:end].decode()
        if pattern.search(name):
            kept += 1
        else:
            struct.pack_into("<H", data, e + 6, 0xFFF1)
            dropped += 1
assert loaded(data) == before
open(dst, "wb").write(data)
print(f"{dst}: {kept} symbols of code kept, {dropped} set aside; loaded segments unchanged:")
for vaddr, _, filesz, digest in before:
    print(f"  {vaddr:#x} {filesz} bytes sha256 {digest}")
