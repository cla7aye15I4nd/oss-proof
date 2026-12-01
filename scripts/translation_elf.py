"""Localize byte differences in regular ELF64 little-endian relocatable objects."""
from collections import Counter
import struct

SECTION = struct.Struct("<IIQQQQIIQQ")


def sections(data):
    if len(data) < 64 or data[:6] != b"\x7fELF\x02\x01":
        return None
    table, = struct.unpack_from("<Q", data, 40)
    stride, count, strings = struct.unpack_from("<HHH", data, 58)
    if not count or strings >= count or stride < SECTION.size or table + count * stride > len(data):
        return None
    entries = [SECTION.unpack_from(data, table + i * stride) for i in range(count)]
    off, size = entries[strings][4:6]
    if off + size > len(data):
        return None
    names = data[off:off + size]
    numbered = Counter()
    result = {}
    for index, (start, kind, flags, address, offset, size, link, info, align, entry_size) in enumerate(entries):
        if not index:
            continue
        end = names.find(b"\0", start)
        if end < 0 or (kind != 8 and offset + size > len(data)):
            return None
        name = names[start:end].decode("ascii", "backslashreplace")
        number = numbered[name]
        numbered[name] += 1
        contents = data[offset:offset + size] if kind != 8 else b""
        result[name, number] = (kind, flags, address, size, link, info, align, entry_size, contents)
    return result


def difference(reference, candidate):
    if reference == candidate:
        return None
    left, right = sections(reference), sections(candidate)
    if left is None or right is None:
        return None
    names = sorted({k[0] for k in left.keys() | right.keys() if left.get(k) != right.get(k)})
    categories = (("code", (".text",)), ("data", (".rodata", ".data", ".bss", ".tdata", ".tbss")),
                  ("relocations", (".rela", ".rel")), ("symbols or strings", (".symtab", ".strtab")),
                  ("debug information", (".debug", ".zdebug", ".BTF")))
    for label, prefixes in categories:
        if any(n.startswith(prefixes) for n in names):
            return dict(category=label, sections=names)
    return dict(category="other sections" if names else "ELF layout or header", sections=names)
