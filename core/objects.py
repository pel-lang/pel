import struct

NOP = bytes.fromhex("1f2003d5")
ELF = b"\x7fELF\x02\x01\x01"
MACHO = bytes.fromhex("cffaedfe0c000001")
OUTSIDE = "the function '{}' uses something outside of its own code at byte {}: a call, a constant or another object. Only a function that stands alone can be proved"


class Unread(Exception):
    pass


def word(text):
    return text.split(b"\0", 1)[0].decode("ascii", "replace")


def table(data, at, form, count):
    return [struct.unpack_from(form, data, at + k * struct.calcsize(form)) for k in range(count)]


def linux(data):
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
    found = []
    for kind, place, size, link in ((r[1], r[4], r[5], r[6]) for r in rows if r[1] in (2, 11)):
        names = rows[link][4]
        for name, info, _, section, value, length in table(data, place, "<IBBHQQ", size // 24):
            if info & 15 == 2 and 0 < section < count and rows[section][2] & 4:
                own = rows[section]
                begin = value - own[3] if moved else value
                spots = [m - value for m in marks.get(section, ())]
                found.append((word(data[names + name :]), own[4] + begin, own[4] + begin + length, spots))
    return found


def apple(data):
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
    starts = sorted({(r[2], r[4]) for r in rows})
    found = []
    for name, _, section, _, value in rows:
        own = sections[section - 1]
        if not own[8] & 0x80000400:
            continue
        end = min((v for s, v in starts if s == section and v > value), default=own[2] + own[3])
        marks = [r[0] for r in table(data, own[6], "<iI", own[7])] if own[7] else []
        begin = own[4] + value - own[2]
        spots = [own[2] + m - value for m in marks]
        found.append((word(data[names + name :]).removeprefix("_"), begin, begin + end - value, spots))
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


def behind(path, name, begins):
    rest = whole(path, name)[0].removeprefix(begins)
    while rest.endswith((NOP, bytes(4))):
        rest = rest[:-4]
    return len(rest)


def whole(path, name):
    data = path.read_bytes()
    try:
        if data.startswith(ELF):
            found = linux(data)
        elif data.startswith(MACHO):
            found = apple(data)
        else:
            raise Unread("the file is no object file or program for 64-bit ARM (ELF or Mach-O)")
    except (struct.error, IndexError):
        raise Unread("the file is damaged") from None
    own = [row for row in found if row[0] == name]
    if not own:
        names = sorted({row[0] for row in found if row[0].isidentifier() and not row[0].startswith("ltmp")})
        few = ", ".join(names[:8]) + (", ..." if len(names) > 8 else "")
        raise Unread(f"there is no function '{name}' in it" + (f", only {few}" if few else ""))
    if len({row[1] for row in own}) > 1:
        raise Unread(f"it has several functions '{name}'")
    _, begin, end, spots = own[0]
    if end > len(data):
        raise Unread("the file is damaged")
    return data[begin:end], spots
