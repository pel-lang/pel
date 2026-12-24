import argparse
import random
import re
import shutil
import struct
import sys
import tempfile
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from cache import Replies, Server, encode, unused

HEAD = b"""local S
S = function(x)
  if type(x) == 'table' then
    local k, r = {}, {}
    for a in pairs(x) do k[#k + 1] = a end
    table.sort(k, function(a, b)
      if type(a) == type(b) and type(a) ~= 'boolean' then return a < b end
      return type(a) .. tostring(a) < type(b) .. tostring(b)
    end)
    for i, a in ipairs(k) do r[i] = S(a) .. '=' .. S(x[a]) end
    return '{' .. table.concat(r, ',') .. '}'
  end
  if type(x) == 'number' then return string.format('%.17g', x) end
  if x == cjson.null then return 'null' end
  if type(x) == 'string' then return string.format('%q', x) end
  return tostring(x)
end
local function P(...)
  local r = {}
  for i = 1, select('#', ...) do r[i] = S((select(i, ...))) end
  return table.concat(r, ';')
end
"""
NUMBERS = (
    "0 0.5 1.5 2.5 1e15 1e14 99999999999999.5 9.5 0.05 1e22 1e23 5e-324 2.2250738585072014e-308 1.7976931348623157e308 "
    "9007199254740993 4294967296 2147483648 -2147483649 0.1 999999.5 9999995 0.00001 0.0001"
).split()
ODD_NUMBERS = "01 +1 0x1F -0x1p3 1. 1e - .5 -.5 inf -inf nan Infinity 1e+ 0x 0x.8 1.5.5 00 -nan 1E5 infinit 1e999".split()
CHARACTERS = ["a", "b", "\\n", '\\"', "\\\\", "\\/", "\\u00e9", "\\u20ac", "\\ud83d\\ude00", "\\t", "\u00e9", "\u20ac", " ", "\\b\\f\\r"]
ODD_CHARACTERS = ["\\ud83d", "\\udc00", "\\x", "\\u12", "\x01", "\\u0000", "\\ud83d\\u0041"]
CLASSES = b"acdlpsuwxzACDLPSUWXZ%.()[]-"
CHANGES = [
    b"{a = 'X', b = 5, ab = '', [' '] = false, x = 1.5}",
    b"function(a, b) return a end",
    b"function(a, b) if b then return b end end",
    b"function(...) return select('#', ...) end",
    b"string.upper",
    b"{a = {}}",
    b"7",
]
ORDERS = [
    b"",
    b", function(a, b) return a > b end",
    b", function(a, b) return a % 5 < b % 5 end",
    b", function(a, b) return true end",
    b", function(a, b) return a <= b end",
    b", function(a, b) return math.floor(a / 7) < math.floor(b / 7) end",
]
BITS = "tobit bnot band bor bxor lshift rshift arshift rol ror bswap tohex".split()
KEYS = [b"2", b"3", b"'a'", b"'b'", b"0.5", b"-1", b"'c d'"]
KINDS = ["find", "replace", "form", "decode", "encode", "pack", "unpack", "sort", "bits"]
NAMED = re.compile(rb"(attempt to \w+(?: \w+)*?) (?:local|global|field|upvalue|method) '[^']*' \((a \w+ value)\)")
CALLED = re.compile(rb"(bad argument #\d) to '\w+'")


def quoted(b):
    return b'"' + b"".join(b"\\%03d" % c for c in b) + b'"'


class Library:
    def __init__(self, seed):
        self.rng = random.Random(seed)

    def few(self, make, n, between=b""):
        return between.join(make() for _ in range(n))

    def text(self, n=12, letters=b"ab(c)=%1 .x-Z9_\n\0]"):
        return bytes(self.rng.choice(letters) for _ in range(self.rng.randrange(n + 1)))

    def single(self):
        rng, k = self.rng, self.rng.randrange(9)
        if k < 3:
            return bytes([rng.choice(b"abcxZ9 =_")])
        if k == 3:
            return b"."
        if k < 6:
            return b"%" + bytes([rng.choice(CLASSES)])
        if k == 6:
            parts = [b"a", b"b", b"a-c", b"%w", b"%s", b"%%", b"-", b"]", b"0-9", b"^", b"%]"]
            return b"[" + rng.choice([b"", b"^"]) + self.few(lambda: rng.choice(parts), rng.randrange(1, 4)) + b"]"
        return bytes([rng.choice(b"ab")])

    def rule(self, n=5):
        rng = self.rng
        out, deep = b"^" if rng.random() < 0.15 else b"", 0
        for _ in range(rng.randrange(n + 1)):
            r = rng.random()
            if r < 0.12:
                out, deep = out + b"(", deep + 1
            elif r < 0.24 and deep:
                out, deep = out + b")", deep - 1
            elif r < 0.27:
                out += b"()"
            elif r < 0.31:
                out += b"%b" + bytes([rng.choice(b"(ab"), rng.choice(b")ba")])
            elif r < 0.35:
                out += b"%f" + (b"[%w]" if rng.random() < 0.7 else self.single())
            elif r < 0.4:
                out += b"%" + bytes([rng.choice(b"1123")])
            elif r < 0.43:
                out += self.text(3)
            else:
                out += self.single() + rng.choice([b"", b"", b"", b"*", b"+", b"-", b"?"])
        out += b")" * (deep if rng.random() < 0.9 else 0)
        out += b"$" if rng.random() < 0.2 else b""
        return out + (rng.choice([b"%", b"[a", b"%b", b"%f"]) if rng.random() < 0.02 else b"")

    def number(self):
        rng, k = self.rng, self.rng.randrange(8)
        if k == 0:
            return str(rng.randrange(-300, 300))
        if k == 1:
            return repr(rng.uniform(-10, 10))
        if k == 2:
            return repr(rng.uniform(-1, 1) * 10 ** rng.randrange(-320, 309))
        if k == 3:
            return str(rng.randrange(-(2**64), 2**64))
        if k == 4:
            return "%.*f" % (rng.randrange(20), rng.uniform(-1e6, 1e6))
        if k == 5:
            return rng.choice(NUMBERS)
        if k == 6:
            return repr(struct.unpack("<d", rng.randbytes(8))[0]).replace("nan", "0").replace("inf", "1e300")
        return str(2 ** rng.randrange(70) + rng.randrange(-2, 3))

    def bracketed(self):
        return b"(" + self.number().encode() + b")"

    def json(self, deep=4):
        rng, k = self.rng, self.rng.randrange(9 if deep else 6)

        def space():
            return rng.choice(["", "", "", " ", "\n", "\t "])

        def member():
            name = "" if k < 8 else f'"{rng.choice("abcdk1")}"{space()}:'
            return space() + name + space() + self.json(deep - 1) + space()

        if k == 0:
            return rng.choice(["nul", "True", "falsE"] if rng.random() < 0.02 else ["true", "false", "null"])
        if k < 3:
            return self.number() if rng.random() < 0.95 else rng.choice(ODD_NUMBERS)
        if k < 6:
            return '"' + "".join(rng.choice(CHARACTERS if rng.random() < 0.97 else ODD_CHARACTERS) for _ in range(rng.randrange(6))) + '"'
        inside = ",".join(member() for _ in range(rng.randrange(4))) or space()
        return f"[{inside}]" if k < 8 else "{" + inside + "}"

    def spoilt(self, data):
        rng, data = self.rng, bytearray(data)
        for _ in range(rng.choice([0, 0, 0, 1, 2])):
            i, r = rng.randrange(len(data) + 1), rng.random()
            if r < 0.4 and i < len(data):
                del data[i]
            elif r < 0.7:
                data.insert(i, rng.choice(b'[]{},:"1 a\\-'))
            elif i < len(data):
                data[i] = rng.randrange(1, 256)
        return bytes(data)

    def value(self, deep=3):
        rng, k = self.rng, self.rng.randrange(10 if deep else 6)
        if k == 0:
            return rng.choice([b"true", b"false", b"nil", b"cjson.null"])
        if k < 4:
            return self.bracketed()
        if k < 6:
            return quoted(rng.randbytes(rng.choice([0, 1, 3, 20, 31, 32, 33, 40])) if rng.random() < 0.5 else self.text())
        if k < 8:
            n = rng.choice([0, 1, 2, 3, 15, 16, 17]) if deep < 3 else rng.randrange(4)
            return b"{" + self.few(lambda: self.value(deep - 1), n, b", ") + b"}"
        keys = [rng.choice([b"1", b"12", b"1e10"])] if rng.random() < 0.3 else rng.sample(KEYS, rng.randrange(4))
        return b"{" + b", ".join(b"[" + key + b"] = " + self.value(deep - 1) for key in keys) + b"}"

    def packed(self, deep=3):
        rng, k, n = self.rng, self.rng.randrange(12 if deep else 8), self.rng.randrange(4)
        t = rng.randrange(4)
        wide = n.to_bytes(2, "big"), n.to_bytes(4, "big")
        if k == 0:
            return bytes([rng.randrange(128)])
        if k == 1:
            return bytes([rng.randrange(224, 256)])
        if k == 2:
            return bytes([rng.choice([0xC0, 0xC2, 0xC3, 0xC0, 0xC1, 0xC4, 0xD4])]) if rng.random() < 0.3 else b"\xc3"
        if k < 5:
            return bytes([(0xCC if k == 3 else 0xD0) + t]) + rng.randbytes(1 << t)
        if k < 7:
            return b"\xca" + rng.randbytes(4) if k == 5 else b"\xcb" + rng.randbytes(8)
        if k == 7:
            return [bytes([0xA0 + n]), b"\xd9" + bytes([n]), b"\xda" + wide[0], b"\xdb" + wide[1]][t] + rng.randbytes(n)
        if k < 10:
            return rng.choice([bytes([0x90 + n]), b"\xdc" + wide[0], b"\xdd" + wide[1]]) + self.few(lambda: self.packed(deep - 1), n)
        out = rng.choice([bytes([0x80 + n]), b"\xde" + wide[0], b"\xdf" + wide[1]])
        for i in range(n):
            out += rng.choice([b"\xa1" + bytes([97 + i]), bytes([i + 1])]) + self.packed(deep - 1)
        return out

    def form(self):
        rng, out, values = self.rng, b"", []
        for _ in range(rng.randrange(1, 4)):
            c = rng.choice(b"diouxXeEfgGsqc%feg")
            out += self.text(2, b"ab |")
            if c == 37:
                out += b"%%"
                continue
            flags = [b"-"] if c in b"scq" else [b"-", b"+", b" ", b"0"] + [b"#"] * (c not in b"gG")
            out += b"%" + self.few(lambda: rng.choice(flags), rng.choice([0, 0, 1, 2]))
            out += b"%d" % rng.choice([1, 5, 12, 30, 99]) if rng.random() < 0.4 else b""
            out += b".%d" % rng.choice([0, 1, 3, 10, 17, 40, 99]) if rng.random() < 0.4 and c != 99 else b""
            out += bytes([c])
            if c in b"uxXoc":
                values.append(b"%d" % rng.randrange(0, 2 ** rng.randrange(1, 53)))
            elif c in b"sq" and rng.random() < 0.5:
                values.append(quoted(rng.choice([self.text(), b"x" * rng.choice([99, 100, 101])])))
            else:
                values.append(self.bracketed())
        return b", ".join([quoted(out), *values])

    def script(self, kind):
        rng = self.rng
        if kind == "find":
            s, p, start = quoted(self.text()), quoted(self.rule()), rng.choice([b"", b"", b", %d" % rng.randrange(-6, 14)])
            return rng.choice([
                b"return P(string.find(" + s + b", " + p + start + b"))",
                b"return P(string.match(" + s + b", " + p + start + b"))",
                b"return P(string.find(" + s + b", " + quoted(self.text(3)) + b", 1, true))",
                b"local r = {} for a, b in string.gmatch(" + s + b", " + p + b") do r[#r + 1] = P(a, b) end return table.concat(r, '|')",
            ])
        if kind == "replace":
            change = rng.choice([quoted(self.text(4, b"a%01%x2")), *CHANGES])
            most = b", %d" % rng.randrange(-1, 4) if rng.random() < 0.3 else b""
            return b"return P(string.gsub(" + b", ".join([quoted(self.text(16)), quoted(self.rule(4)), change]) + most + b"))"
        if kind == "form":
            return b"return P(string.format(" + self.form() + b"))"
        if kind == "decode":
            return b"return P(cjson.decode(" + quoted(self.spoilt(self.json().encode())) + b"))"
        if kind == "encode":
            return b"local s = cjson.encode(" + self.value() + b") return #s .. P(cjson.decode(s))"
        if kind == "pack":
            some = self.few(self.value, rng.randrange(1, 4), b", ")
            return b"local s = cmsgpack.pack(" + some + b") return #s .. P(cmsgpack.unpack(s)) .. P(cmsgpack.pack" + self.bracketed() + b")"
        if kind == "unpack":
            data = self.few(self.packed, rng.randrange(1, 3))
            data = quoted(data if rng.random() < 0.8 else data[: rng.randrange(len(data) + 1)])
            return b"return P(cmsgpack." + rng.choice([
                b"unpack(" + data + b")",
                b"unpack_one(" + data + b", %d)" % rng.randrange(-1, 4),
                b"unpack_limit(" + data + b", %d, %d)" % (rng.randrange(-1, 3), rng.randrange(3)),
            ]) + b")"
        if kind == "sort":
            items = [b"%d" % rng.randrange(1, 30) for _ in range(rng.randrange(40))]
            if items and rng.random() < 0.1:
                items[rng.randrange(len(items))] = rng.choice([b"'a'", b"true", b"2.5"])
            return b"local t = {" + b", ".join(items) + b"} table.sort(t" + rng.choice(ORDERS) + b") return P(unpack(t))"
        name = rng.choice(BITS)
        values = [self.number() if rng.random() < 0.2 else str(rng.randrange(-(2**33), 2**33)) for _ in range(1 if name in ("tobit", "bnot", "bswap") else 2)]
        return f"return P(bit.{name}({', '.join(f'({x})' for x in values)}))".encode()


def plain(x):
    x = x if isinstance(x, bytes) else repr(x).encode()
    x = re.sub(rb" script: [0-9a-f]{40}, on", b"", CALLED.sub(rb"\1", NAMED.sub(rb"\1 \2", x)))
    return x.replace(b"-nan", b"nan")


def main():
    options = argparse.ArgumentParser(description="Compare the libraries of scripts with redis-server")
    options.add_argument("server")
    options.add_argument("--seconds", type=float, default=5)
    options.add_argument("--seed", type=int, default=1)
    options.add_argument("--faults", type=int, default=1)
    options.add_argument("--kind", choices=KINDS)
    options = options.parse_args()
    redis = shutil.which("redis-server")
    if not redis:
        sys.exit("redis-server is not installed")
    library, kinds = Library(options.seed), [options.kind] if options.kind else KINDS
    with tempfile.TemporaryDirectory() as work:
        port, other = unused(), unused()
        ours = Server([options.server, "--port", str(port)], port)
        theirs = Server([redis, "--port", str(other), "--save", "", "--dir", work], other)
        count, faults = 0, 0
        try:
            sides = [(s, Replies(s)) for s in (ours.connect(), theirs.connect())]
            until = time.time() + options.seconds
            while time.time() < until:
                if count % 2000 == 1999:
                    for s, read in sides:
                        s.sendall(encode((b"SCRIPT", b"FLUSH")))
                        read.read()
                text = library.script(library.rng.choice(kinds))
                for s, _ in sides:
                    s.sendall(encode((b"EVAL", HEAD + text, b"0")))
                x, y = [read.read() for _, read in sides]
                count += 1
                if plain(x) != plain(y):
                    faults += 1
                    print(f"{text}\n    {str(x)[:300]} instead of\n    {str(y)[:300]}")
                    if faults >= options.faults:
                        sys.exit(1)
        finally:
            ours.close()
            theirs.close()
    print(f"{count} scripts agree")


if __name__ == "__main__":
    main()
