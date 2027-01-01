import re
from struct import Struct


def require(condition, error):
    if not condition:
        raise ValueError(error)


def extent(file, start, size):
    require(start + size <= len(file), "invalid file extent")


def table(file, start, count, layout):
    record = Struct("<" + layout)
    extent(file, start, count * record.size)
    for i in range(count):
        yield record.unpack_from(file, start + i * record.size)


def read(file, start, layout):
    return next(table(file, start, 1, layout))


def single(items, message):
    first = None
    for item in items:
        require(first is None, message)
        first = item
    require(first is not None, message)
    return first


def name(file, start, size, index, wanted):
    return index + len(wanted) < size and file.startswith(wanted + b"\0", start + index)


def overlaps(addr, length, base, size):
    require(base + size <= 1 << 64, "invalid mapped address range")
    return size and base < addr + length and addr < base + size


def position(file, address, length, section):
    base, size, offset = section
    extent(file, offset, size)
    require(
        address % 4 == 0
        and base <= address
        and address + length <= base + size <= 1 << 64,
        "symbol is outside text",
    )
    return offset + address - base


def elf_location(file, wanted, length):
    header = read(file, 0, "16sHHIQQQIHHHHHH")
    magic, kind, cpu, version, _, ph, sh, _, size, ps, pn, ss, sn, _ = header
    require(
        magic[:7] == b"\x7fELF\x02\x01\x01"
        and kind in (2, 3)
        and cpu == 183
        and version == 1
        and (size, ps, ss) == (64, 56, 64)
        and pn
        and sn,
        "expected a linked Linux ARM64 image",
    )
    sections = list(table(file, sh, sn, "IIQQQQIIQQ"))
    symbols = single(
        (s for s in sections if s[1] == 2),
        "expected one ELF symbol table",
    )
    _, _, _, _, start, size, link, _, _, stride = symbols
    require(
        stride == 24 and size % stride == 0 and link < sn, "invalid ELF symbol table"
    )
    strings = sections[link]
    require(strings[1] == 3, "invalid ELF string table")
    extent(file, strings[4], strings[5])
    _, info, _, section, addr, n = single(
        (
            s
            for s in table(file, start, size // stride, "IBBHQQ")
            if s[3] and name(file, strings[4], strings[5], s[0], wanted)
        ),
        "missing or ambiguous linked symbol",
    )
    require(
        info & 15 == 2 and n == length and section < sn,
        "expected an ELF function of the proved size",
    )
    _, kind, flags, base, offset, count, *_ = sections[section]
    require(kind == 1 and flags & 7 == 6, "expected executable ELF text")
    location = position(file, addr, length, (base, count, offset))
    _, mode, start, base, _, size, memory, _ = single(
        (
            p
            for p in table(file, ph, pn, "IIQQQQQQ")
            if p[0] == 1 and overlaps(addr, length, p[3], p[6])
        ),
        "missing or ambiguous ELF load address",
    )
    require(mode & 3 == 1 and size <= memory, "expected executable ELF load segment")
    require(
        location == position(file, addr, length, (base, size, start)),
        "ELF load address differs",
    )
    return addr, location


def macho_location(file, wanted, length):
    magic, cpu, _, kind, count, size, _, _ = read(file, 0, "8I")
    require(
        (magic, cpu, kind) == (0xFEEDFACF, 0x100000C, 2),
        "expected a macOS ARM64 executable",
    )
    extent(file, 32, size)
    cursor = 32
    sections = []
    segments = []
    text = None
    symbols = None
    for _ in range(count):
        cmd, n = read(file, cursor, "II")
        require(
            n >= 8 and n % 8 == 0 and cursor + n <= 32 + size,
            "invalid Mach-O load command",
        )
        if cmd == 0x19:
            segment, base, memory, offset, filesz, _, prot, total, _ = read(
                file, cursor + 8, "16sQQQQIIII"
            )
            require(n == 72 + total * 80, "invalid Mach-O segment")
            if segment.rstrip(b"\0") == b"__TEXT":
                require(
                    text is None and prot & 6 == 4 and filesz <= memory,
                    "expected executable Mach-O text",
                )
                text = (base, filesz, offset)
                before = len(sections)
                after = before + total
            segments.append((base, memory))
            sections.extend(table(file, cursor + 72, total, "16s16sQQI28x"))
        if cmd == 2:
            require(symbols is None and n == 24, "invalid Mach-O symbol table")
            symbols = read(file, cursor + 8, "4I")
        cursor += n
    require(
        cursor == 32 + size and symbols is not None,
        "expected an unstripped Mach-O executable",
    )
    require(text is not None, "expected one Mach-O text segment")
    start, count, strings, size = symbols
    extent(file, strings, size)
    _, _, index, _, addr = single(
        (
            s
            for s in table(file, start, count, "IBBHQ")
            if s[1] & 14 == 14 and name(file, strings, size, s[0], b"_" + wanted)
        ),
        "missing or ambiguous linked symbol",
    )
    require(before < index <= after, "missing Mach-O function section")
    single(
        ((base, size) for base, size in segments if overlaps(addr, length, base, size)),
        "missing or ambiguous Mach-O load address",
    )
    section, segment, base, size, offset = sections[index - 1]
    require(
        segment.rstrip(b"\0") == b"__TEXT" and section.rstrip(b"\0") == b"__text",
        "expected Mach-O function in __text",
    )
    location = position(file, addr, length, (base, size, offset))
    require(
        location == position(file, addr, length, text), "Mach-O load address differs"
    )
    return addr, location


def elf(file, wanted, length):
    return elf_location(file, wanted, length)[1]


def macho(file, wanted, length):
    return macho_location(file, wanted, length)[1]


def valid_symbol(symbol):
    return len(symbol) <= 255 and re.fullmatch(
        r"[a-zA-Z_][a-zA-Z_0-9]*(?:\.[a-zA-Z_0-9]+)*", symbol
    ) is not None


def locate(file, symbol, image):
    require(valid_symbol(symbol), "invalid symbol name")
    wanted = symbol.encode("ascii")
    if file.startswith(b"\x7fELF"):
        address, location = elf_location(file, wanted, len(image))
        platform = "linux-arm64"
    else:
        address, location = macho_location(file, wanted, len(image))
        platform = "macos-arm64"
    require(file.startswith(image, location), "linked bytes differ for " + symbol)
    return platform, address, location


def check(file, symbol, image):
    return locate(file, symbol, image)[0]


def check_interval(file, first, second, split, image):
    require(first != second, "expected distinct symbols")
    require(
        0 < split < len(image) and split % 4 == 0,
        "interval split must be aligned and inside the proved image",
    )
    platform, start, where = locate(file, first, image[:split])
    _, address, offset = locate(file, second, image[split:])
    require(
        address == start + split and offset == where + split,
        "linked symbols do not form the selected interval",
    )
    return platform


def region_bodies(names, image):
    require(
        1 <= len(names) <= 32 and len(set(names)) == len(names) and all(map(valid_symbol, names)),
        "expected one to 32 distinct valid symbols",
    )
    bodies = []
    cursor = end = 0
    for name in names:
        require(cursor + 8 <= len(image), "missing region header")
        offset, size = read(image, cursor, "II")
        cursor += 8
        require(bodies or offset == 0, "first region must start at zero")
        require(
            offset % 4 == 0 and offset >= end,
            "expected aligned, ordered, nonoverlapping regions",
        )
        require(size and size % 4 == 0 and cursor + size <= len(image), "invalid region length")
        bodies.append((name, offset, image[cursor:cursor + size]))
        end = offset + size
        cursor += size
    require(cursor == len(image), "unexpected bytes after selected regions")
    return bodies


def check_regions(file, names, image, objection=None):
    records = []
    for name, offset, body in region_bodies(names, image):
        if objection:
            error = objection(body)
            require(not error, error)
        platform, address, _ = locate(file, name, body)
        if not records:
            base = address
        require(address - base == offset, "linked region offset differs for " + name)
        records.append(dict(Symbol=name, Offset=offset, Bytes=len(body)))
    return platform, records


BASE = 0x400000
START = 4096
TEXT = START + 24
ROOM = 0x10000000
SEGMENT = Struct("<IIQQQQQQ")
HEADER = Struct("<16sHHIQQQIHHHHHH")


def process_layout(data):
    if len(data) < TEXT + 4:
        raise ValueError("the Linux entry and body are incomplete")
    rx, stack, rw = (SEGMENT.unpack_from(data, HEADER.size + i * SEGMENT.size) for i in range(3))
    end = rx[5]
    size = rw[6]
    if end < TEXT + 4 or end % 4 or end > len(data) or BASE + end > ROOM:
        raise ValueError("the program text must fit below the fixed room")
    if not 0 < size < 1 << 32:
        raise ValueError("the fixed room needs a nonzero 32-bit size")
    if rx != (1, 5, 0, BASE, BASE, end, end, 65536):
        raise ValueError("expected one read-only executable segment")
    if stack != (0x6474E551, 6, 0, 0, 0, 0, 0, 16):
        raise ValueError("expected a non-executable stack")
    if rw != (1, 6, 0, ROOM, ROOM, 0, size, 65536):
        raise ValueError("expected one zero-filled writable room")
    table = (end + 7) & ~7
    ident = b"\x7fELF\x02\x01\x01".ljust(16, b"\0")
    expected = (ident, 2, 183, 1, BASE + START, HEADER.size, table, 0,
                HEADER.size, SEGMENT.size, 3, 64, 5, 4)
    if HEADER.unpack_from(data) != expected or any(data[HEADER.size + 3 * SEGMENT.size:START]):
        raise ValueError("unexpected ELF header or entry address")
    return size, end
