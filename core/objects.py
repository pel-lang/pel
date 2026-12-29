from bisect import bisect_left
import contextlib
import struct

NOP = bytes.fromhex("1f2003d5")
ELF = b"\x7fELF\x02\x01\x01"
MACHO = bytes.fromhex("cffaedfe0c000001")
FAT, ARCHIVE, THIN = bytes.fromhex("cafebabe"), b"!<arch>\n", b"!<thin>\n"
ARM = 0x0100000C
BITCODE = (b"BC\xc0\xde", bytes.fromhex("dec0170b"))
LATER = "the compiler left the machine code to the linker (link time optimisation): give the finished program, or build without -flto"
OUTSIDE = "the function '{}' uses something outside of its own code at byte {}: a call, a constant or another object. Only a function that stands alone can be proved. If it is a constant, link the file and give the library or the program"


class Unread(Exception):
    pass


def word(text):
    return text.split(b"\0", 1)[0].decode("ascii", "replace")


def table(data, at, form, count):
    return [struct.unpack_from(form, data, at + k * struct.calcsize(form)) for k in range(count)]


def relative(marks, start, end):
    return [m - start for m in marks[bisect_left(marks, start):bisect_left(marks, end)]]


def linux(data, mirrors=False):
    machine = struct.unpack_from("<H", data, 18)[0]
    if machine != 183:
        raise Unread("the file is not for ARM64")
    at, count = struct.unpack_from("<Q", data, 40)[0], struct.unpack_from("<H", data, 60)[0]
    rows = table(data, at, "<IIQQQQIIQQ", count)
    moved = struct.unpack_from("<H", data, 16)[0] != 1
    marks = {}
    for row in rows:
        if row[1] == 4:
            marks.setdefault(row[7], []).extend(r[0] for r in table(data, row[4], "<QQq", row[5] // 24))
    for entries in marks.values():
        entries.sort()
    found, tables = [], {}
    for kind, place, size, link in ((r[1], r[4], r[5], r[6]) for r in rows if r[1] in (2, 11)):
        names = rows[link][4]
        for name, info, _, section, value, length in table(data, place, "<IBBHQQ", size // 24):
            if info & 15 == 2 and 0 < section < count and rows[section][2] & 4:
                label = word(data[names + name :])
                if mirrors:
                    symbol = label, section, value, length
                    if symbol in tables and tables[symbol] != kind:
                        del tables[symbol]
                        continue
                    tables[symbol] = kind
                own = rows[section]
                begin = value - own[3] if moved else value
                spots = relative(marks.get(section, ()), value, value + length)
                found.append((label, own[4] + begin, own[4] + begin + length, spots))
    return found


def apple_symbols(data):
    count = struct.unpack_from("<I", data, 16)[0]
    at, sections, symbols = 32, [], None
    for _ in range(count):
        kind, size = struct.unpack_from("<II", data, at)
        if kind == 0x19:
            total = struct.unpack_from("<I", data, at + 64)[0]
            sections += table(data, at + 72, "<16s16sQQIIIIIIII", total)
        if kind == 2:
            symbols = struct.unpack_from("<IIII", data, at + 8)
        at += size
    if symbols is None:
        raise Unread("the file has no table of names")
    place, total, names, _ = symbols
    rows = [r for r in table(data, place, "<IBBHQ", total) if r[1] & 0xEE == 0x0E and 0 < r[2] <= len(sections)]
    return sections, names, rows


def apple(data, *, retained=False):
    sections, names, rows = apple_symbols(data)
    starts = sorted({(r[2], r[4]) for r in rows})
    ends = {left: right[1] for left, right in zip(starts, starts[1:]) if left[0] == right[0]}
    limits = {}
    if retained:
        for label, _, section, _, value in rows:
            text = word(data[names + label:])
            if text.startswith("pel.span."):
                key = text.removeprefix("pel.span.")
                if key in limits:
                    raise Unread("ambiguous retained span")
                limits[key] = section, value
    relocations = {}
    found = []
    for name, _, section, _, value in rows:
        own = sections[section - 1]
        if not own[8] & 0x80000400:
            continue
        end = ends.get((section, value), own[2] + own[3])
        label = word(data[names + name:])
        if label.startswith("_") and label[1:] in limits:
            index, limit = limits[label[1:]]
            if index != section or not end < limit <= own[2] + own[3]:
                raise Unread("invalid retained span")
            end = limit
        if section not in relocations:
            relocations[section] = sorted(own[2] + r[0] for r in table(data, own[6], "<iI", own[7]))
        begin = own[4] + value - own[2]
        spots = relative(relocations[section], value, end)
        found.append((label.removeprefix("_"), begin, begin + end - value, spots))
    return found


def follows(word, at):
    def by(low, bits):
        far = word >> low & (1 << bits) - 1
        return at + far - (far >> bits - 1 << bits)

    if word >> 26 == 0b000101:
        return [by(0, 26)]
    if word >> 24 == 0x54 or word >> 25 & 63 == 0b011010:
        return [at + 1, by(5, 19)]
    if word >> 25 & 63 == 0b011011:
        return [at + 1, by(5, 14)]
    return [at + 1]


def front(code):
    words = [word for (word,) in struct.iter_unpack("<I", code)]
    before = {}
    for at, word in enumerate(words):
        for to in follows(word, at):
            before.setdefault(to, []).append(at)
    open, back = [at for at, word in enumerate(words) if word & 0xFFFFFC1F == 0xD65F0000], set()
    while open:
        at = open.pop()
        if at not in back:
            back.add(at)
            open += before.get(at, [])
    return code[: 4 * max(back) + 4] if back else code


def native(data):
    """The bytes of a program or library for ARM64, also out of a file for several processors."""
    try:
        if data.startswith(FAT):
            if sum(row[0] == ARM for row in table(data, 8, ">IIIII", struct.unpack_from(">I", data, 4)[0])) > 1:
                raise Unread("the file has several parts for ARM64, and the system chooses one of them: give a file with one")
            data = fitting(data)
    except struct.error:
        raise Unread("the file is damaged") from None
    if not data.startswith((ELF, MACHO)):
        raise Unread("the file is no program or library for 64-bit ARM (ELF or Mach-O)")
    return data


def linked(data):
    kind = struct.unpack_from("<I", data, 12)[0] if data.startswith(MACHO) else struct.unpack_from("<H", data, 16)[0]
    return kind != 1


def areas(data):
    """The parts of a linked file as the loader places them: address, size, place in the file, writable, alignment."""
    if data.startswith(ELF):
        at, count = struct.unpack_from("<Q", data, 32)[0], struct.unpack_from("<H", data, 56)[0]
        rows = table(data, at, "<IIQQQQQQ", count)
        dynamic = [tag for r in rows if r[0] == 2 for tag in table(data, r[2], "<QQ", r[5] // 16)]
        if any(tag == 22 or tag == 30 and value & 4 for tag, value in dynamic):
            raise Unread("the loader changes the code of this file (DT_TEXTREL), so its constants cannot be used")
        return [(r[3], r[5], r[2], bool(r[1] & 2), r[7]) for r in rows if r[0] == 1]
    out, at = [], 32
    for _ in range(struct.unpack_from("<I", data, 16)[0]):
        kind, size = struct.unpack_from("<II", data, at)
        if kind == 0x19:
            begin, _, place, length, most, now = struct.unpack_from("<QQQQII", data, at + 24)
            out.append((begin, length, place, bool((most | now) & 2), begin & -begin if begin else 1 << 14))
        at += size
    return out


def marks(data):
    """The addresses at which a name or a section begins or ends."""
    out = set()
    if data.startswith(ELF):
        at, count = struct.unpack_from("<Q", data, 40)[0], struct.unpack_from("<H", data, 60)[0]
        rows = table(data, at, "<IIQQQQIIQQ", count)
        for r in rows:
            out |= {r[3], r[3] + r[5]}
            if r[1] in (2, 11):
                for _, _, _, _, value, length in table(data, r[4], "<IBBHQQ", r[5] // 24):
                    out |= {value, value + length}
        return sorted(out)
    at = 32
    for _ in range(struct.unpack_from("<I", data, 16)[0]):
        kind, size = struct.unpack_from("<II", data, at)
        if kind == 0x19:
            for r in table(data, at + 72, "<16s16sQQIIIIIIII", struct.unpack_from("<I", data, at + 64)[0]):
                out |= {r[2], r[2] + r[3]}
        if kind == 2:
            place, count, _, _ = struct.unpack_from("<IIII", data, at + 8)
            out |= {r[4] for r in table(data, place, "<IBBHQ", count) if r[2]}
        at += size
    return sorted(out)


def address(data, place):
    found = [begin + place - at for begin, size, at, _, _ in areas(data) if at <= place < at + size]
    if len(found) != 1:
        raise Unread("the file does not say where the code is placed")
    return found[0]


def held(data, begin, size):
    """The bytes at an address, if nothing can change them and they keep their place within a page."""
    found = [r for r in areas(data) if r[0] < begin + size and begin < r[0] + r[1]]
    if len(found) != 1 or begin < found[0][0] or begin + size > found[0][0] + found[0][1]:
        raise Unread(f"the code uses {size} bytes at the address {begin:#x}, which are no constant of this file")
    first, _, at, writable, align = found[0]
    if writable:
        raise Unread(f"the code uses {size} bytes at the address {begin:#x}, in a part of the file that can be written: only constants that nothing can write can be used")
    if align < 4096 or align % 4096:
        raise Unread(f"the part of the file with the address {begin:#x} is aligned to {align} bytes, at least 4096 are needed")
    return data[at + begin - first : at + begin - first + size]


def reached(code, place):
    """The addresses outside of the code that it computes: address, number of bytes if one access tells it."""
    words, out, pages = [word for (word,) in struct.iter_unpack("<I", code)], [], False
    for at, word in enumerate(words):
        if word & 0x1F000000 != 0x10000000:
            continue
        far = (word >> 5 & (1 << 19) - 1) << 2 | word >> 29 & 3
        far -= far >> 20 << 21
        base, own, whole, sizes = place + 4 * at + far, word & 31, not word >> 31, []
        if word >> 31:
            pages, base = True, (place + 4 * at & ~4095) + (far << 12)
        for next in words[at + 1 :]:
            to, by, low = next & 31, next >> 5 & 31, next >> 10 & 4095
            near = next & 0x3B000000 == 0x39000000
            if near and by == own:
                scale = next >> 30 | (4 if next >> 26 & 1 and next >> 23 & 1 else 0)
                sizes.append((base + (low << scale), 1 << scale))
            if next & 0xFFC00000 == 0x91000000 and by == own and to == own and not whole:
                base, whole = base + low, True
            elif next & 0xFFC00000 == 0x91000000 and by == own:
                sizes.append((base + low, None))
            elif to == own and (next & 0x1F000000 == 0x10000000 or near and not next >> 26 & 1 and next >> 22 & 3):
                break
        out += sizes or [(base, None)] * whole
    return pages, out


def beside(path, name, code, known):
    """The constants that the code uses: the place of the code in its page, and (distance, name, unit, bytes) for each."""
    row = next(row for row in rows(path) if row[2] == name)
    data = row[1]
    if not linked(data):
        return None, []
    place = address(data, data.index(code, row[3]))
    pages, spots = reached(code, place)
    borders, named, loose = marks(data), {}, []
    for to, width in spots:
        if place <= to < place + len(code):
            raise Unread(f"the function '{name}' reads its own code as a constant at byte {to - place}")
        for own, value in known.items():
            for first, size, at, _, _ in areas(data):
                low = max(at, at + to - first - len(value) + 1)
                found = data.find(value, low, min(at + size, at + to - first + len(value)))
                if first <= to < first + size and found >= 0:
                    named.setdefault(first + found - at, (own, None, held(data, first + found - at, len(value))))
            if any(begin <= to < begin + len(each[2]) for begin, each in named.items()):
                break
        else:
            end = next((b for b in borders if b > to), to + 1)
            loose.append((to, to + (width or min(end - to, 65536)), width or 1))
    joined = []
    for begin, end, unit in sorted(loose):
        if joined and begin <= joined[-1][1]:
            first, last, other = joined[-1]
            joined[-1] = first, max(last, end), unit if unit == other else 1
        else:
            joined.append((begin, end, unit))
    for k, (begin, end, unit) in enumerate(joined):
        named[begin] = f"beside_{k}", unit if unit < 16 else 1, held(data, begin, end - begin)
    return place % 4096 if pages else None, [((begin - place) % (1 << 64), *named[begin]) for begin in sorted(named)]


def macos(path, name=None):
    """Whether a program is for macOS, or the function lies in a file for macOS, also inside of an archive."""
    if name:
        return any(row[2] == name and row[1].startswith(MACHO) for row in rows(path))
    data = path.read_bytes()
    with contextlib.suppress(Unread, struct.error):
        data = fitting(data) if data.startswith(FAT) else data
    return data.startswith(MACHO)


def code(path, name):
    out, spots = whole(path, name)
    while out.endswith(NOP):
        out = out[:-4]
    if not out:
        raise Unread("the file is damaged")
    if len(out) % 4 == 0:
        out = front(out)
    for spot in sorted(spots):
        if 0 <= spot < len(out):
            raise Unread(OUTSIDE.format(name, spot))
    return out


def members(data):
    """The object files in an archive, as ar writes them on macOS and on Linux."""
    at, long, found = len(ARCHIVE), b"", []
    while at + 60 <= len(data):
        name, size = data[at : at + 16].rstrip(), data[at + 48 : at + 58].strip()
        if data[at + 58 : at + 60] != b"`\n" or not size.isdigit():
            raise Unread("the file is damaged")
        begin, end = at + 60, at + 60 + int(size)
        if end > len(data):
            raise Unread("the file is damaged")
        at = end + end % 2
        if name == b"//":
            long = data[begin:end]
        elif name.startswith(b"#1/"):
            length = int(name[3:])
            name, begin = data[begin : begin + length].rstrip(b"\0"), begin + length
            if not name.startswith(b"__.SYMDEF"):
                found.append((name, data[begin:end]))
        elif name not in (b"/", b"/SYM64/") and not name.startswith(b"__.SYMDEF"):
            if name[:1] == b"/":
                name = long[int(name[1:]) :].split(b"/\n", 1)[0]
            found.append((name.rstrip(b"/"), data[begin:end]))
    return [(name.decode("utf-8", "replace"), part) for name, part in found]


def fitting(data):
    """The part for ARM64 of a file for several processors."""
    for kind, _, at, size, _ in table(data, 8, ">IIIII", struct.unpack_from(">I", data, 4)[0]):
        if kind == ARM:
            return data[at : at + size]
    raise Unread("the file is not for ARM64")


def functions(data, *, mirrors=False, retained=False):
    object = data[16:18] == b"\1\0" if data.startswith(ELF) else data[12:16] == b"\1\0\0\0"
    if data.startswith(BITCODE) or object and any(mark in data for mark in (b".gnu.lto_", b".llvm.lto", b"__GNU_LTO")):
        raise Unread(LATER)
    if data.startswith(ELF):
        return linux(data, mirrors)
    if data.startswith(MACHO):
        return apple(data, retained=retained)
    if data.startswith(MACHO[:4]):
        raise Unread("the file is not for ARM64")
    raise Unread("the file is no object file, archive or program for 64-bit ARM (ELF or Mach-O)")


def rows(path):
    """All functions of a file: the member of the archive, its bytes, and name, begin, end and marks of the function."""
    data = path.read_bytes()
    try:
        if data.startswith(FAT):
            data = fitting(data)
        if data.startswith(THIN):
            raise Unread("the archive only names its files (a thin archive): give one of the object files")
        if not data.startswith(ARCHIVE):
            return [("", data, *row) for row in functions(data)]
        found, later = [], []
        for name, part in members(data):
            try:
                found += [(name, part, *row) for row in functions(part)]
            except Unread as e:
                later.append(e)
    except (struct.error, IndexError, ValueError):
        raise Unread("the file is damaged") from None
    if later and not found:
        raise later[0]
    return found


def whole(path, name):
    found = rows(path)
    own = [row for row in found if row[2] == name]
    if not own:
        names = sorted({row[2] for row in found if row[2].isidentifier() and not row[2].startswith("ltmp")})
        few = ", ".join(names[:8]) + (", ..." if len(names) > 8 else "")
        raise Unread(f"there is no function '{name}' in it" + (f", only {few}" if few else ""))
    if len({(row[0], row[3]) for row in own}) > 1:
        places = sorted({row[0] for row in own if row[0]})
        raise Unread(f"it has several functions '{name}'" + (f", in {' and '.join(places)}" if len(places) > 1 else ""))
    _, data, _, begin, end, spots = own[0]
    if end > len(data):
        raise Unread("the file is damaged")
    return data[begin:end], spots
