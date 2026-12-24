import json
import random
import struct
import subprocess

OK, INVALID, RANGE, FULL = range(4)


class Big(float):
    pass


def expected(text):
    def refuse(value):
        raise ValueError(value)

    def integer(value):
        n = int(value)
        return n if -(2**63) <= n < 2**64 else Big(value)

    try:
        found = json.loads(
            text.decode("utf-8"),
            parse_constant=refuse,
            parse_int=integer,
            object_pairs_hook=lambda pairs: ("object", pairs),
        )
        shape = plain(found)
    except (ValueError, UnicodeError):
        return INVALID, None
    return (RANGE, None) if shape is None else (OK, shape)


def plain(value):
    out = []
    stack = [value]
    wide = False
    while stack:
        x = stack.pop()
        if isinstance(x, tuple):
            out.append(("object", len(x[1])))
            for name, item in reversed(x[1]):
                stack += [item, name]
        elif isinstance(x, list):
            out.append(("array", len(x)))
            stack += reversed(x)
        elif isinstance(x, float):
            wide |= x in (float("inf"), float("-inf"))
            kind = "large" if isinstance(x, Big) else "double"
            out.append((kind, struct.pack("<d", x)))
        elif isinstance(x, str):
            out.append(("text", x.encode("utf-8")))
        else:
            out.append((type(x).__name__, x))
    return None if wide else out


def rebuilt(text, tape, decoded, packed=True):
    out = []
    ends = [len(tape)]
    at = 2
    used = 0
    while at < len(tape):
        while ends[-1] == at:
            ends.pop()
        word, data = tape[at], tape[at + 1]
        kind, size = chr(word & 255), word >> 8
        at += 2
        if kind in "[{":
            assert at <= data <= ends[-1]
            out.append(("array" if kind == "[" else "object", size))
            ends.append(data)
            continue
        if kind in '"s':
            source = text if kind == '"' else decoded
            assert data + size <= len(source)
            if kind == "s":
                assert data == used or not packed
                used += size
            out.append(("text", source[data : data + size]))
            continue
        assert size == 0
        if kind in "dD":
            out.append(("double" if kind == "d" else "large", struct.pack("<Q", data)))
        elif kind == "u":
            out.append(("int", data))
        elif kind == "i":
            assert data >= 2**63
            out.append(("int", data - 2**64))
        else:
            assert data == 0
            out.append({"t": ("bool", True), "f": ("bool", False), "n": ("NoneType", None)}[kind])
    while ends and ends[-1] == at:
        ends.pop()
    assert not ends and (used == len(decoded) or not packed)
    return out


def tapes(exe, texts, timeout=300, spare=200):
    data = b"".join(struct.pack("=I", len(t)) + t for t in texts)
    raw = subprocess.run(
        [exe, str(spare)], input=data, capture_output=True, check=True, timeout=timeout
    ).stdout
    pos = 0
    for text in texts:
        code, at = struct.unpack_from("=2Q", raw, pos)
        pos += 16
        if code:
            assert at <= len(text), (text, at)
            yield code, at, None, None
            continue
        tape = struct.unpack_from(f"={at}Q", raw, pos)
        pos += 8 * at
        decoded = raw[pos : pos + tape[1]]
        pos += tape[1]
        yield code, at, tape, decoded
    assert pos == len(raw)


def answers(exe, texts, timeout=300):
    for text, (code, at, tape, out) in zip(texts, tapes(exe, texts, timeout)):
        yield code, at, None if code else rebuilt(text, tape, out)


def compare(exe, texts):
    count = [0, 0, 0, 0]
    for text, (code, _, shape) in zip(texts, answers(exe, texts)):
        want, value = expected(text)
        early = code in (RANGE, FULL) and want == INVALID
        assert early or (code, shape) == (want, value), (text[:300], code, want, shape and shape[:9], value and value[:9])
        count[code] += 1
    return count


def documents(seed=7, rounds=20000):
    rng = random.Random(seed)
    letters = b'{}[]:,"\\ \n\t0123456789.eE+-truefalsn/ub\x00\x1f\xffAF\xc3\xa9\xe2\x82\xf0\x9f'
    parts = ["a", "word", "\\n", "\\u00eF", "\\u20AC", "\\\\", '\\"', " ", "/", "\\/", "é", "漢", "😀"]
    parts += ["\\ud83d\\uDE00", "\\u0000", "\\u007f", "\\u0080", "\\u07ff", "\\u0800", "\\uffff", "\\b\\f\\r\\t"]
    rare = ["\\ud83d", "\\ude00\\ud83d", "\\ud83dx", "\\ud83d\\n", "\\ud83d\\u0041", "\\u12g4", "\\x"]

    def number():
        kind = rng.randrange(6)
        if kind == 0:
            return str(rng.choice((2**63, 2**64, 10**19, 10**18, 0, 2**53)) + rng.randrange(-3, 3))
        if kind == 1:
            return "-" + str(rng.choice((2**63, 2**64, 10**19, 2**53)) + rng.randrange(-3, 3))
        if kind == 2:
            return str(rng.randrange(-1000, 1000))
        def digits(n):
            return "".join(rng.choice("0123456789") for _ in range(rng.randrange(1, n)))
        whole = str(int(digits(rng.choice((3, 25)))))
        text = rng.choice(("", "-")) + whole
        if kind > 3:
            text += "." + digits(rng.choice((4, 12, 30)))
        if kind != 4:
            text += rng.choice("eE") + rng.choice(("", "+", "-")) + digits(rng.choice((2, 3, 4)))
        return text

    def quoted():
        found = rng.choices(parts, k=rng.choice((0, 2, 5, 20)))
        if rng.random() < 0.02:
            found.append(rng.choice(rare))
        return '"' + "".join(found) + '"'

    def value(depth):
        kind = rng.randrange(7 if depth else 4)
        if kind == 0:
            return rng.choice(("true", "false", "null", "0", "-0", "-0.0", "-1.50e+7", "9E0"))
        if kind == 1:
            return number()
        if kind < 4:
            return quoted()
        def blank():
            return rng.choice(("", "", " ", "\n        ", "\t\r\n"))
        items = [blank() + value(depth - 1) + blank() for _ in range(rng.randrange(5))]
        if kind < 6:
            return "[" + (",".join(items) or blank()) + "]"
        pairs = (blank() + quoted() + blank() + ":" + item for item in items)
        return "{" + (",".join(pairs) or blank()) + "}"

    texts = [b"", b" ", b"1", b"-", b"\xef\xbb\xbf1"]
    texts += [b"[" * n + b"]" * n for n in range(200)]
    for _ in range(rounds):
        text = bytearray(value(4).encode())
        for _ in range(rng.choice((0, 0, 1, 2))):
            at = rng.randrange(len(text) + 1)
            text[at : at + rng.randrange(2)] = bytes([rng.choice(letters)])
        texts.append(bytes(text))
    texts += [bytes(rng.choices(letters, k=rng.randrange(1, 7))) for _ in range(rounds)]
    return texts


def halves(seed=3, rounds=1500):
    rng = random.Random(seed)
    from decimal import Decimal, localcontext

    texts = []
    with localcontext() as context:
        context.prec = 1200
        for _ in range(rounds):
            power = rng.choice((0, 1, 2, 2046, rng.randrange(2047), rng.randrange(900, 1100)))
            bits = power << 52 | rng.choice((0, 1, 2**52 - 1, 2**52 - 2, rng.getrandbits(52)))
            low, high = struct.unpack("<2d", struct.pack("<2Q", bits, min(bits + 1, 0x7FEFFFFFFFFFFFFF)))
            half = (Decimal(low) + Decimal(high)) / 2
            near = 1 + Decimal(10) ** -rng.randrange(16, 900)
            for x in (half, half.next_plus(), half.next_minus(), half * near, half / near):
                texts.append(str(x).encode())
                texts.append(format(x, "f").encode())
            texts.append(repr(low).encode())
    return texts
