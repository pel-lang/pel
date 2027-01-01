import re
import struct
from dataclasses import dataclass

import component
import objects
from author import discover
from check import linked
from verify import Rejected


REGISTERS = {*range(16), *range(19, 29)}


def _require(test):
    if not test:
        raise Rejected("expected a bounded 32-bit key lookup with eight-byte entries")


def _d(word):
    return word & 31


def _n(word):
    return word >> 5 & 31


def _m(word):
    return word >> 16 & 31


def _constant(words):
    _require(1 <= len(words) <= 2)
    first = words[0]
    _require(first & 0xFFC00000 == 0xD2800000)
    reg = _d(first)
    value = (first >> 5 & 65535) << ((first >> 21 & 1) * 16)
    if len(words) == 2:
        last = words[1]
        _require(first & (1 << 21) == 0 and last & 0xFFE0001F == (0xF2A00000 | reg))
        value |= (last >> 5 & 65535) << 16
    return reg, value


@dataclass(frozen=True)
class _Lookup:
    key: int
    base: int
    length: int
    output: int
    factor: int
    shift: int


def _decode(words):
    _require(6 <= len(words) <= 12)
    at = next((i for i, w in enumerate(words) if w & 0xFFE0FC00 == 0xF8607800), 0)
    _require(1 <= at <= len(words) - 5)
    load, low, high, compare, *fallback, select = words[at:]
    _require(low & 0xFFFFFC00 == 0x92407C00 and high & 0xFFFFFC00 == 0xD360FC00)
    _require(_n(low) == _n(high) == _d(load) and _d(low) not in (_d(load), _d(high)))
    _require(compare & 0xFFE0FC1F == 0xEB00001F and _m(compare) == _d(low))
    key, base = _n(compare), _n(load)
    _require(key != base and key not in (_d(load), _d(low), _d(high)))
    other = _constant(fallback)[0] if fallback else 31
    _require(select & 0xFFE0FC00 == 0x9A800000 and _n(select) == _d(high))
    _require(_m(select) == other and other != _d(high))
    before = {_d(w) for w in words[:at]}
    _require(key not in before and base not in before)
    writes = before | {_d(load), _d(low), _d(high)}
    if fallback:
        writes.add(other)
    _require(key in REGISTERS and base in REGISTERS and max(writes) < 16 and _d(select) in REGISTERS)

    mask = words[at - 1]
    bits = (mask >> 10 & 63) + 1
    _require(mask & 0xFFFF0000 == 0x92400000 and 1 <= bits <= 8 and _d(mask) == _m(load))
    prefix, source = words[:at - 1], _n(mask)
    shift = 0
    if prefix and prefix[-1] & 0xFFC0FC00 == 0xD340FC00:
        shift = prefix[-1] >> 16 & 63
        _require(_d(prefix[-1]) == source and shift + bits <= 32)
        prefix, source = prefix[:-1], _n(prefix[-1])
    factor = 1
    if prefix:
        mul = prefix[-1]
        temp, factor = _constant(prefix[:-1])
        _require(mul & 0xFFE0FC00 == 0x9B007C00 and _d(mul) == source)
        _require(_n(mul) == key and _m(mul) == temp)
    else:
        _require(source == key)
    return _Lookup(key, base, 8 << bits, _d(select), factor, shift)


def index(block: bytes, key: int, register: int, length: int) -> tuple[int, int]:
    _require(isinstance(block, bytes) and len(block) % 4 == 0 and 24 <= len(block) <= 48)
    _require(all(type(value) is int for value in (key, register, length)))
    match = _decode(discover._words(block))
    _require((match.key, match.base, match.length) == (key, register, length))
    return match.factor, match.shift


@dataclass(frozen=True)
class Key:
    source: str
    position: str
    variable: bool
    bits: int
    mask: int | None
    bounds: tuple[str, ...]
    expression: str

    @property
    def size(self):
        return 4 if self.mask is None else 8

    def declaration(self):
        args = self.source + ": &[u8]"
        if self.variable:
            args += ", " + self.position + ": usize"
        return f"""fn key_read({args}) -> usize
    stack 0
    requires {', '.join(self.bounds)}
    ensures result <= 0xffffffff, result == ({self.expression});
""".encode()

    def registers(self, words, dest):
        from author.expression_sites import _operation

        if len(words) * 4 != self.size or dest >= 16:
            return None
        w = words[0]
        base, loaded = _n(w), _d(w)
        if 8 << (w >> 30) != self.bits or base not in REGISTERS or loaded >= 16:
            return None
        if self.variable:
            pos = _m(w)
            if w & 0x3FE0FC00 != 0x38606800 or pos not in REGISTERS or pos == base:
                return None
            inputs = [base, None, pos]
        else:
            offset = int(self.position, 0)
            if w & 0x3FC00000 == 0x39400000:
                if (w >> 10 & 4095) * (self.bits // 8) != offset:
                    return None
            elif w & 0x3FE00C00 != 0x38400000 or offset >= 256 or w >> 12 & 511 != offset:
                return None
            inputs = [base, None]
        if self.mask is None:
            return inputs if loaded == dest else None
        width = 32 << (words[1] >> 31)
        match _operation(words[1], width):
            case ("&", result, (src, ("num", constant))) if result == dest and src == loaded:
                if (constant ^ self.mask) & ((1 << self.bits) - 1) == 0:
                    return inputs
        return None


def read_key(page):
    if not page.parameters or len(page.ensures) != 1 or not getattr(page, "requires", ()):
        return None
    return parse_key(page.parameters, page.ensures[0], page.requires)


def parse_key(parameters, expression, bounds):
    data, kind = parameters[0]
    if kind != "&[u8]" or len(parameters) not in (1, 2):
        return None
    num = r"(?:0[xX][0-9a-fA-F_]+|\d[\d_]*)"
    pattern = (rf"result\s*==\s*\w+\s*\(\s*({re.escape(data)}\s*\[\s*(\w+)"
               rf"\s*(?::\s*le\s+u(8|16|32)\s*)?\](?:\s*&\s*({num}))?)\s*\)")
    match = re.fullmatch(pattern, expression.strip())
    if not match:
        return None
    expression, pos, bits, mask = match.groups()
    try:
        if len(parameters) == 2:
            if parameters[1] != (pos, "usize"):
                return None
        elif int(pos, 0) < 0:
            return None
        return Key(data, pos, len(parameters) == 2, int(bits or 8),
                   None if mask is None else int(mask, 0), tuple(bounds), expression)
    except ValueError:
        return None


def _classifier(page):
    if len(page.parameters) != 1 or len(page.ensures) != 1 or tuple(page.row["results"]) != ("usize",):
        return False
    key, kind = page.parameters[0]
    if kind != "usize":
        return False
    key = re.escape(key)
    bound = key + r"\s*(?:<=\s*(?:0[xX][fF]{8}|4294967295)|<\s*(?:0[xX]100000000|4294967296))"
    if not any(re.fullmatch(bound, rule.strip()) for rule in getattr(page, "requires", ())):
        return False
    result = re.fullmatch(rf"result\s*==\s*(\w+)\s*\(\s*{key}\s*\)", page.ensures[0].strip())
    if not result:
        return False
    for definition in page.row.get("definitions", ()):
        if definition["kind"] != "spec" or definition["name"] != result[1]:
            continue
        signature = r"(?:pub\s+)?spec\s+fn\s+\w+\s*\(\s*(\w+)\s*:\s*usize\s*\)\s*->\s*usize\s*\{"
        first = r"\s*if\s+\1\s*==\s*(?:\d\w*|b\"(?:[^\"\\]|\\.)+\")\s*\{\s*\d\w*\s*\}\s*else\b"
        return re.match(signature + first, definition["text"].strip()) is not None
    return False


def _constants(program):
    if program.startswith(objects.ELF):
        start, = linked.read(program, 40, "Q")
        count, = linked.read(program, 60, "H")
        sections = list(linked.table(program, start, count, "IIQQQQIIQQ"))
        for row in sections:
            if row[1] == 2 and row[6] < len(sections):
                names = sections[row[6]][4]
                for label, info, _, section, address, _ in linked.table(program, row[4], row[5] // 24, "IBBHQQ"):
                    if section and info & 15 == 1:
                        yield address, names + label
    else:
        _, names, rows = objects.apple_symbols(program)
        for label, _, _, _, address in rows:
            yield address, names + label


def _tables(program):
    result = {}
    for address, label in _constants(program):
        match = re.match(rb"_?(pel\.bytes\.[0-9]{1,20})\0", program[label:label + 33])
        if match:
            result[address] = match[1].decode("ascii")
    return result


def _bases(words, address):
    for i, word in enumerate(words):
        if word & 0x1F000000 != 0x10000000:
            continue
        imm = (word >> 5 & 0x7FFFF) << 2 | (word >> 29 & 3)
        delta = (imm ^ 0x100000) - 0x100000
        pc = address + 4 * i
        if word >> 31 == 0:
            if i and words[i - 1] == 0xD503201F and not delta % 4:
                yield i + 1, _d(word), pc + delta
        elif i + 1 < len(words) and _d(word) != 31:
            add = words[i + 1]
            if add & 0xFFC00000 == 0x91000000 and _n(add) == _d(word) == _d(add):
                yield i + 2, _d(add), (pc & ~4095) + 4096 * delta + (add >> 10 & 4095)


def _matches(program, words, pc, tables, read):
    for start, base, address in _bases(words, pc):
        symbol = tables.get(address)
        if symbol is None or not 4 * len(words) <= address - pc < 1 << 32:
            continue
        for end in range(start + 6, min(start + 12, len(words)) + 1):
            if words[end - 1] & 0xFFE0FC00 != 0x9A800000:
                continue
            try:
                match = _decode(words[start:end])
                if match.base != base or base >= 16:
                    continue
                _, actual, _ = linked.data_location(program, symbol, match.length)
            except (Rejected, ValueError, struct.error):
                continue
            if actual != address:
                continue
            begin = start - 2
            inputs = [match.key]
            if read is not None:
                begin -= read.size // 4
                if begin < 0:
                    continue
                inputs = read.registers(words[begin:start - 2], match.key)
                if inputs is None:
                    continue
            mapping = dict(offset=4 * begin, bytes=4 * (end - begin), inputs=inputs, output=match.output,
                           lookup=dict(symbol=symbol, bytes=match.length))
            if match.output >= 16:
                mapping["clobbers"] = [match.output]
            yield mapping


def proposals(program: bytes, page, within: str | None = None) -> list[dict]:
    read = read_key(page)
    if read is None and not _classifier(page):
        return []
    return matching(program, page, within, read)


def matching(program, page, within, read):
    names = [within] if within is not None else sorted(component.retained_names(program))
    tables = None
    found = []
    budget = 256 * 1024
    for name in names:
        try:
            offset, body = component.extract(program, name, True)
        except Rejected:
            if within is not None:
                raise
            continue
        if len(body) > 16384:
            continue
        budget -= len(body)
        if budget < 0:
            raise Rejected("limit the expression search to one symbol with --within")
        words = discover._words(body)
        try:
            pc = objects.address(program, offset)
            if tables is None:
                tables = _tables(program)
            matches = list(_matches(program, words, pc, tables, read))
            if not matches:
                continue
            placement = component.match(program, name, body)
        except (objects.Unread, ValueError, struct.error, Rejected) as error:
            if within is not None:
                raise Rejected(str(error)) from None
            continue
        if page.macos and placement["platform"] != "macos-arm64":
            continue
        for match in matches:
            found.append(dict(symbol=name, program=placement["sha256"], **match))
            if len(found) > 32:
                raise Rejected("too many possible expressions in the selected code")
    return found
