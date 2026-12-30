from struct import Struct

ELF = Struct("<16sHHIQQQIHHHHHH")
SECTION = Struct("<IIQQQQIIQQ")
SYMBOL = Struct("<IBBHQQ")
MAGIC = b"\x7fELF\x02\x01\x01"
HEADER = b"before\tafter\tname\n"


def functions(path):
    def require(ok, field):
        if not ok:
            raise ValueError(f"{path} has an invalid ELF {field}")

    raw = path.read_bytes()
    require(len(raw) >= ELF.size, "header")
    ident, kind, arch, version, _, _, pos, _, eh, _, _, sh, count, _ = ELF.unpack_from(raw)
    require((ident[:7], kind, arch, version, eh, sh) == (MAGIC, 1, 183, 1, 64, 64), "header")
    require(count and 64 <= pos <= len(raw) - count * sh, "section table")
    sections = list(SECTION.iter_unpack(raw[pos:pos + count * sh]))

    def data(section, kind):
        start, length = section[4:6]
        require(section[1] == kind and start + length <= len(raw), "section")
        return memoryview(raw)[start:start + length]

    for table in sections:
        if table[1] != 2:
            continue
        require(table[9] == SYMBOL.size and table[5] % SYMBOL.size == 0 and table[6] < count, "symbol table")
        names = bytes(data(sections[table[6]], 3))
        for name, info, _, index, at, size in SYMBOL.iter_unpack(data(table, 2)):
            if info % 16 != 2 or not 0 < index < 0xff00:
                continue
            require(index < count, "symbol section")
            section = sections[index]
            if section[2] & 4:
                require(at + size <= len(data(section, 1)), "symbol extent")
                end = names.find(b"\0", name)
                require(end > name, "symbol name")
                key = names[name:end]
                require(key.isascii() and key.decode().isprintable(), "symbol name")
                yield key, size


def report(pair):
    rows = {}
    count = 0
    for side, path in enumerate(pair):
        for name, size in functions(path):
            count += 1
            sizes = rows.setdefault(name, [0, 0])
            sizes[side] += size
            if sizes[side] >= 2**64:
                raise ValueError("symbol size overflow")
    output = bytearray(HEADER)
    for name in sorted(rows, key=lambda k: -abs(rows[k][0] - rows[k][1])):
        output += b"%d\t%d\t%s\n" % (*rows[name], name)
    return bytes(output), count


def emit(path, code, symbols):
    names = bytearray(b"\0")
    entries = bytearray(SYMBOL.size)
    for name, size, at, info, index in symbols:
        entries += SYMBOL.pack(len(names), info, 0, index, at, size)
        names += name + b"\0"
    body = bytearray(ELF.size)
    sections = bytearray(SECTION.size)
    labels = b"\0.text\0.strtab\0.symtab\0.shstrtab\0"
    for name, kind, flags, content, link, info, alignment, width in [
        (b".text", 1, 6, code, 0, 0, 4, 0),
        (b".strtab", 3, 0, names, 0, 0, 1, 0),
        (b".symtab", 2, 0, entries, 2, 1, 8, 24),
        (b".shstrtab", 3, 0, labels, 0, 0, 1, 0),
    ]:
        body += bytes(-len(body) % alignment)
        sections += SECTION.pack(labels.index(name), kind, flags, 0, len(body), len(content),
                                 link, info, alignment, width)
        body += content
    body += bytes(-len(body) % 8)
    body[:ELF.size] = ELF.pack(MAGIC, 1, 183, 1, 0, 0, len(body), 0, 64, 0, 0, 64, 5, 4)
    path.write_bytes(body + sections)


def large_pair(folder):
    pair = folder / "before.o", folder / "after.o"
    for side, path in enumerate(pair):
        code = bytearray()
        symbols = []
        first = side * 8192
        for i in range(first, first + 65536):
            size = 4 * (1 + ((i * (17 + side * 4) + side * 5) % 11))
            symbols.append((b"item_%08x" % i, size, len(code), 18, 1))
            code += b"\x1f\x20\x03\xd5" * (size // 4 - 1) + b"\xc0\x03\x5f\xd6"
        emit(path, code, symbols)
        if list(functions(path)) != [(name, n) for name, n, *_ in symbols]:
            raise ValueError("generated object disagrees with ELF reader")
    return pair
