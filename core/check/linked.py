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


def data_mapping(file, address, length, index, sections, segments):
    base, size, start, _ = sections[index]
    location = position(file, address, length, (base, size, start))

    def intersects(base, size, start, count):
        return overlaps(address, length, base, size) or overlaps(location, length, start, count)

    for i, section in enumerate(sections):
        if i != index:
            require(not intersects(*section), "overlapping data sections")
    base, memory, start, size, readonly = single(
        (s for s in segments if intersects(*s[:4])), "missing or ambiguous data mapping"
    )
    require(readonly and size <= memory, "expected read-only data mapping")
    require(
        location == position(file, address, length, (base, size, start)),
        "data load address differs",
    )
    return address, location


def elf_location(file, wanted, length, *, data=False):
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
    entries = table(file, start, size // stride, "IBBHQQ")
    if data:
        require(size >= stride and file[start:start + stride] == bytes(stride), "invalid ELF symbol table")
        entries = list(entries)
    symbol = single(
        (
            s
            for s in entries
            if s[3] and name(file, strings[4], strings[5], s[0], wanted)
        ),
        "missing or ambiguous linked symbol",
    )
    _, info, _, section, addr, n = symbol
    if data:
        require(
            info & 15 == 1 and n == length and section < sn,
            "expected an ELF object of the proved size",
        )
        require(0 < header[-1] < sn, "invalid section name table")
        labels = sections[header[-1]]
        require(labels[1] == 3, "invalid section name table")
        extent(file, labels[4], labels[5])
        label, kind, flags, *_ = sections[section]
        require(
            name(file, labels[4], labels[5], label, b".rodata")
            and kind == 1 and flags & 0xC07 == 2,
            "expected read-only ELF .rodata",
        )
        for other in entries:
            if (
                other is symbol or not 0 < other[3] < sn
                or not sections[other[3]][2] & 2 or other[1] & 15 in (3, 4, 6)
            ):
                continue
            key, info, _, _, value, size = other
            if not size and not info and key + 3 <= strings[5]:
                marker = file[strings[4] + key:strings[4] + key + 3]
                if marker in (b"$d\0", b"$d."):
                    continue
            require(not overlaps(addr, length, value, max(1, size)), "overlapping data symbols")
        ranges = [
            (s[3], s[5], s[4], 0 if s[1] == 8 else s[5]) if s[2] & 2 else (0, 0, 0, 0)
            for s in sections
        ]
        segments = (
            (p[3], p[6], p[2], p[5], p[1] & 6 == 4)
            for p in table(file, ph, pn, "IIQQQQQQ") if p[0] == 1
        )
        return data_mapping(file, addr, length, section, ranges, segments)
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


def macho_location(file, wanted, length, *, data=False):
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
            segment, base, memory, offset, filesz, maximum, prot, total, _ = read(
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
            readonly = segment.rstrip(b"\0") == b"__TEXT" and prot & 3 == 1 and maximum & 3 == 1
            segments.append((base, memory, offset, filesz, readonly))
            sections.extend(table(file, cursor + 72, total, "16s16sQQI12xI12x"))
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
    entries = table(file, start, count, "IBBHQ")
    if data:
        entries = list(entries)
    symbol = single(
        (
            s
            for s in entries
            if s[1] & 14 == 14 and name(file, strings, size, s[0], b"_" + wanted)
        ),
        "missing or ambiguous linked symbol",
    )
    _, kind, index, _, addr = symbol
    if data:
        require(not kind & 0xE0 and before < index <= after, "missing Mach-O constant section")
        section, segment, _, _, _, flags = sections[index - 1]
        require(
            segment.rstrip(b"\0") == b"__TEXT" and section.rstrip(b"\0") == b"__const"
            and not flags & 0x800004FF,
            "expected regular Mach-O __TEXT,__const data",
        )
        for other in entries:
            if other is symbol or other[1] & 0xEE != 14:
                continue
            require(other[0] < size, "invalid Mach-O symbol name")
            if file[strings + other[0]]:
                require(not overlaps(addr, length, other[4], 1), "overlapping data symbols")
        ranges = [
            (base, n, off, 0 if flags & 255 in (1, 12, 18) else n)
            for _, _, base, n, off, flags in sections
        ]
        return data_mapping(file, addr, length, index - 1, ranges, segments)
    require(before < index <= after, "missing Mach-O function section")
    single(
        (s for s in segments if overlaps(addr, length, s[0], s[1])),
        "missing or ambiguous Mach-O load address",
    )
    section, segment, base, size, offset, _ = sections[index - 1]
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


def data_location(file, symbol, length):
    require(valid_symbol(symbol), "invalid symbol name")
    require(length > 0, "invalid data length")
    wanted = symbol.encode("ascii")
    if file.startswith(b"\x7fELF"):
        address, location = elf_location(file, wanted, length, data=True)
        return "linux-arm64", address, location
    address, location = macho_location(file, wanted, length, data=True)
    return "macos-arm64", address, location


def locate_data(file, symbol, image):
    platform, address, location = data_location(file, symbol, len(image))
    require(file.startswith(image, location), "linked bytes differ for " + symbol)
    return platform, address, location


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
    symbols = [name.removeprefix("@") for name in names]
    require(
        1 <= len(names) <= 32 and not names[0].startswith("@")
        and len(set(symbols)) == len(names) and all(map(valid_symbol, symbols)),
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
        if name.startswith("@"):
            platform, address, _ = locate_data(file, name[1:], body)
        else:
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
