"""The line of the C source for a byte of a function, from the table that '-g' puts into an object file."""

import struct

from objects import ELF, Unread, rows, table, word

STANDARD = {2: "advance", 3: "line", 4: "file", 9: "fixed"}


class Reader:
    def __init__(self, data, at=0, moved=None):
        self.data, self.at, self.moved = data, at, moved or {}

    def fixed(self, size):
        at = self.at
        self.at += size
        found = self.moved.get(at)
        return found if found is not None else int.from_bytes(self.data[at : at + size], "little")

    def leb(self, signed=False):
        value = shift = 0
        while True:
            byte = self.data[self.at]
            self.at += 1
            value |= (byte & 127) << shift
            shift += 7
            if byte < 128:
                return value - (1 << shift) if signed and byte & 64 else value

    def text(self):
        end = self.data.index(b"\0", self.at)
        found = self.data[self.at : end].decode("utf-8", "replace")
        self.at = end + 1
        return found


def linux(data):
    """The sections with the lines and their texts, and what the linker would put into the first."""
    at, count, names = struct.unpack_from("<Q", data, 40)[0], *struct.unpack_from("<HH", data, 60)
    heads = table(data, at, "<IIQQQQIIQQ", count)
    own = {word(data[heads[names][4] + h[0] :]): (k, h) for k, h in enumerate(heads)}
    if ".debug_line" not in own:
        return {}, {}, {}
    parts = {name: data[h[4] : h[4] + h[5]] for name, (_, h) in own.items() if name.startswith(".debug")}
    moved = {}
    for _, h in own.values():
        if h[1] == 4 and h[7] == own[".debug_line"][0]:
            symbols = table(data, heads[h[6]][4], "<IBBHQQ", heads[h[6]][5] // 24)
            for spot, info, more in table(data, h[4], "<QQq", h[5] // 24):
                symbol = symbols[info >> 32]
                moved[spot] = (symbol[3], symbol[4] + more) if info & 0xFFFFFFFF == 257 else symbol[4] + more
    places = {k: h[4] for k, h in enumerate(heads)}
    return parts, moved, places if struct.unpack_from("<H", data, 16)[0] == 1 else {k: h[4] - h[3] for k, h in enumerate(heads) if h[2] & 4}


def apple(data):
    at, sections, symbols = 32, [], []
    for _ in range(struct.unpack_from("<I", data, 16)[0]):
        kind, size = struct.unpack_from("<II", data, at)
        if kind == 0x19:
            sections += table(data, at + 72, "<16s16sQQIIIIIIII", struct.unpack_from("<I", data, at + 64)[0])
        if kind == 2:
            place, total = struct.unpack_from("<II", data, at + 8)
            symbols = table(data, place, "<IBBHQ", total)
        at += size
    parts, moved = {}, {}
    for own in sections:
        name = word(own[0])
        if name.startswith("__debug"):
            parts["." + name[2:]] = data[own[4] : own[4] + own[3]]
        if name == "__debug_line":
            for spot, info in table(data, own[6], "<iI", own[7]):
                value = int.from_bytes(data[own[4] + spot : own[4] + spot + (1 << (info >> 25 & 3))], "little")
                if info >> 27 & 1:
                    value += symbols[info & 0xFFFFFF][4]
                moved[spot] = value
    code = [(s[2], s[2] + s[3], s[4] - s[2]) for s in sections if s[8] & 0x80000400]
    return parts, moved, code


def entries(r, parts, wide):
    """Folders or files of a table in the form of DWARF 5."""
    forms = [(r.leb(), r.leb()) for _ in range(r.fixed(1))]
    out = []
    for _ in range(r.leb()):
        name = folder = None
        for what, form in forms:
            if form == 8:
                value = r.text()
            elif form in (0x0E, 0x1F):
                at = r.fixed(8 if wide else 4)
                value = Reader(parts[".debug_line_str" if form == 0x1F else ".debug_str"], at).text()
            elif form in (0x0B, 0x05, 0x06, 0x07):
                value = r.fixed({0x0B: 1, 0x05: 2, 0x06: 4, 0x07: 8}[form])
            elif form == 0x0F:
                value = r.leb()
            elif form == 0x1E:
                r.at += 16
                value = None
            elif form == 0x09:
                r.at += r.leb()
                value = None
            else:
                raise Unread(f"unknown form {form} in the table of lines")
            name, folder = value if what == 1 else name, value if what == 2 else folder
        out.append((name, folder))
    return out


def programs(parts, moved):
    """All rows of all tables: address, file, line."""
    text, at = parts[".debug_line"], 0
    while at < len(text):
        r = Reader(text, at, moved)
        size, wide = r.fixed(4), False
        if size == 0xFFFFFFFF:
            size, wide = r.fixed(8), True
        end = r.at + size
        version = r.fixed(2)
        if version >= 5:
            r.fixed(2)
        start = r.fixed(8 if wide else 4)
        start += r.at
        least = r.fixed(1)
        if version >= 4:
            r.fixed(1)
        r.fixed(1)
        base, spread, first = r.fixed(1), r.fixed(1), r.fixed(1)
        base -= 256 * (base > 127)
        lengths = [r.fixed(1) for _ in range(first - 1)]
        if version >= 5:
            folders = [name for name, _ in entries(r, parts, wide)]
            files = [(name, folders[folder or 0] if folders else "") for name, folder in entries(r, parts, wide)]
        else:
            folders, files = [""], [("", "")]
            while folder := r.text():
                folders.append(folder)
            while name := r.text():
                folder = r.leb()
                r.leb(), r.leb()
                files.append((name, folders[folder]))
        r.at = start
        yield from run(r, end, files, (least, base, spread, first, lengths))
        at = end


def run(r, end, files, shape):
    least, base, spread, first, lengths = shape
    begin = section, address, file, line = None, 0, 1, 1

    def row(over=False):
        name, folder = files[file] if file < len(files) else ("", "")
        path = name if name.startswith("/") or not folder else f"{folder}/{name}"
        return section, address, path, 0 if over else line

    while r.at < end:
        code = r.fixed(1)
        if code >= first:
            address += (code - first) // spread * least
            line += base + (code - first) % spread
            yield row()
        elif code == 0:
            size = r.leb()
            after = r.at + size
            what = r.fixed(1)
            if what == 1:
                yield row(True)
                section, address, file, line = begin
            elif what == 2:
                found = r.fixed(size - 1)
                section, address = found if isinstance(found, tuple) else (None, found)
            r.at = after
        elif code == 1:
            yield row()
        elif code == 2:
            address += r.leb() * least
        elif code == 3:
            line += r.leb(True)
        elif code == 4:
            file = r.leb()
        elif code == 8:
            address += (255 - first) // spread * least
        elif code == 9:
            address += r.fixed(2)
        else:
            for _ in range(lengths[code - 1]):
                r.leb()


def lines(path, name):
    """The rows for one function, as byte in the function, file and line. Empty without '-g'."""
    own = next((row for row in rows(path) if row[2] == name), None)
    if own is None:
        return []
    _, data, _, begin, end, _ = own
    try:
        parts, moved, places = (linux if data.startswith(ELF) else apple)(data)
        if ".debug_line" not in parts:
            return []
        found = []
        for section, address, file, line in programs(parts, moved):
            if isinstance(places, dict):
                shift = [places[section]] if section in places else set(places.values()) if section is None else []
            else:
                shift = [far for low, high, far in places if low <= address <= high]
            found += [(address + far - begin, file, line) for far in shift if begin <= address + far < end]
        return sorted(found)
    except (struct.error, IndexError, ValueError, KeyError, Unread):
        return []


def place(rows, byte):
    """The file and line of the instruction at this byte, or nothing."""
    found = [row for row in rows if row[0] <= byte]
    return next(((file, line) for _, file, line in reversed(found) if line), None)
