import argparse
import random
import re
import shutil
import sys
import tempfile
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from cache import Replies, Server, encode, unused

HEAD = """local X = function(v) if v == nil then return 0 end return v end
local out, ticks = {}, 0
local function T() ticks = ticks + 1 if ticks > 300 then error('TICKS') end end
local S
S = function(x, d)
  d = d or 0
  if type(x) == 'function' then return 'fn' end
  if type(x) ~= 'table' then return tostring(x) end
  if d > 3 then return '...' end
  local r = {}
  for i = 1, #x do r[#r + 1] = S(x[i], d + 1) end
  for _, k in ipairs({'k', 'k0', 'k1', 'k2', 'k3', 'z', 'ok', 'err'}) do
    if x[k] ~= nil then r[#r + 1] = k .. '=' .. S(x[k], d + 1) end
  end
  return '{' .. table.concat(r, ',') .. '}'
end
local function C(x) return string.sub(x, 1, 300) end
local function N(x) return tonumber(x) or 4 end
local function M(x) x = math.floor(N(x)) if x > -1e9 and x < 1e9 and x ~= 0 then return x end return 7 end
local function Q(x) if x > -1e300 and x < 1e300 then return x + 0 end return 5 end
local function O(...) for i = 1, select('#', ...) do out[#out + 1] = S((select(i, ...))) end end
"""
NUMBERS = ["0", "1", "2", "3", "-1", "7", "10", "0.5", "1.25", "100", "1e3", "-3.75", "0x1f", "255", "1e15", "3000000000"]
TEXTS = ["''", "'a'", "'b'", "'ab'", "'10'", "'k1'", "'hello world'", "'3.5'", '"q\\n"', "'x'"]
NAMED = re.compile(rb"(?:local|global|field|upvalue|method|constant) '[^']*' \((a \w+ value)\)")
CALLED = re.compile(rb"(bad argument #\d) to '[^']*'")
SIGNS = re.compile(rb"(?<![\d.e])-(0(?![\d.])|nan)")
CASES = [
    ("return {1, 'a', 3.9, true, false, 'b'}", b"*6\r\n:1\r\n$1\r\na\r\n:3\r\n:1\r\n$-1\r\n$1\r\nb\r\n"),
    ("return {ok = 'fine'}", b"+fine\r\n"),
    ("return {err = 'BAD news'}", b"-BAD news\r\n"),
    ("return {KEYS[1], ARGV[1], #KEYS, #ARGV}", b"*4\r\n$1\r\nk\r\n$1\r\nv\r\n:1\r\n:1\r\n"),
    ("redis.call('set', 'k', 'v') return redis.call('get', KEYS[1])", b"$1\r\nv\r\n"),
    ("return {pcall(error, 'no')}", b"*2\r\n$-1\r\n$2\r\nno\r\n"),
    ("local n = 0 for i = 1, 1000 do n = n + i end return n", b":500500\r\n"),
    ("local f = {} for i = 1, 3 do f[i] = function() i = i + 1 return i end end f[1]() return {f[1](), f[2]()}", b"*2\r\n:3\r\n:3\r\n"),
]


class Writer:
    def __init__(self, seed):
        self.rng = random.Random(seed)
        self.made = 0
        self.names = []
        self.functions = []

    def pick(self, *a):
        return self.rng.choice(a)

    def name(self):
        self.made += 1
        return f"v{self.made}"

    def number(self, depth=0):
        r = self.rng.random()
        if r < 0.6:
            return self.pick(*NUMBERS)
        return self.value(depth) if r < 0.68 else self.pick(f"N({self.value(depth)})", "#" + self.pick(*TEXTS))

    def text(self, depth=0):
        r = self.rng.random()
        if r < 0.6:
            return self.pick(*TEXTS)
        return self.value(depth) if r < 0.68 else self.pick(f"S({self.value(depth)})", self.pick(*NUMBERS))

    def field(self, depth):
        v = self.value(depth)
        key = self.pick("1", "'z'", "0.5", "-1", "100", "true")
        return self.pick(f"X({v})", f"X({v})", f"k{self.rng.randrange(4)} = {v}", f"[{key}] = X({v})")

    def value(self, depth=3):
        rng = self.rng
        if depth <= 0 or rng.random() < 0.25:
            near = self.names[-6:] or ["1"]
            return self.pick(self.pick(*NUMBERS), self.pick(*TEXTS), "nil", "true", "false", *near)
        depth -= 1
        number, text, value = (lambda f: lambda: f(depth))(self.number), lambda: self.text(depth), lambda: self.value(depth)
        kind = rng.randrange(17)
        if kind < 4:
            if kind == 0:
                return f"({number()} {self.pick('+', '-')} {number()})"
            return f"Q({number()} {self.pick('*', '/')} {number()})" if kind < 3 else f"(M({number()}) % M({number()}))"
        if kind == 4:
            return f"({value()} {self.pick('==', '~=')} {value()})"
        if kind == 5:
            return f"({number()} {self.pick('<', '>', '<=', '>=')} {number()})"
        if kind == 6:
            return f"({value()} {self.pick('and', 'or')} {value()})"
        if kind == 7:
            return f"(not {value()})"
        if kind == 8:
            return f"C({text()} .. {text()} .. {text()})"
        if kind == 9:
            return "{" + ", ".join(self.field(depth) for _ in range(rng.randrange(5))) + "}"
        if kind == 10:
            return "#" + self.pick(text(), "{" + f"{number()}, 5" + "}")
        if kind == 11:
            return f"type({value()})"
        if kind == 12:
            return f"S({value()})"
        if kind == 13 and self.functions:
            name, n = self.pick(*self.functions)
            return f"{name}({', '.join(value() for _ in range(max(0, n + rng.randrange(-1, 2))))})"
        if kind == 14:
            return self.pick(
                f"select('#', {value()}, {value()})",
                f"math.max({number()}, 2)",
                f"math.min(3, {number()})",
                f"math.floor({number()})",
                f"math.abs({number()})",
                f"tonumber({text()})",
                f"tonumber({text()}, 16)",
            )
        if kind == 15:
            return "string." + self.pick(
                f"sub({text()}, {rng.randrange(-4, 5)}, {rng.randrange(-4, 7)})",
                f"upper({text()})",
                f"rep(C({text()}), {rng.randrange(4)})",
                f"len({text()})",
                f"reverse({text()})",
                f"byte({text()}, {rng.randrange(-2, 4)})",
                f"char(65, {rng.randrange(256)})",
            )
        body = self.pick("", "a = b", "local c = a a = b b = c")
        return f"(function(a, b) {body} return {self.pick('a', 'b', 'a, b', 'C(S(a) .. S(b))')} end)({value()})"

    def command(self):
        number, text, n = self.pick(*NUMBERS), self.pick(*TEXTS), self.rng.randrange(3)
        return f"redis.{self.pick('call', 'pcall')}(" + self.pick(
            f"'set', 'k{n}', {self.pick(number, text)}",
            f"'get', 'k{n}'",
            f"'rpush', 'l1', {number}, {text}",
            "'lrange', 'l1', 0, -1",
            "'incr', 'k1'",
            f"'hset', 'h1', 'f', {number}",
            "'hgetall', 'h1'",
            "'del', 'k1', 'l1'",
            f"'zadd', 'z1', {number}, 'm'",
            "'zscore', 'z1', 'm'",
            "'lpop', 'none'",
            "'type', 'l1'",
            f"'sadd', 's1', {number}",
            "'scard', 's1'",
        ) + ")"

    def block(self, depth, n, *names):
        kept, functions = self.names[:], len(self.functions)
        self.names += names
        lines = " ".join(self.statement(depth) for _ in range(n))
        self.names = kept
        del self.functions[functions:]
        return lines

    def statement(self, depth):
        rng, value = self.rng, lambda: self.value(2)
        kind = rng.randrange(20)
        if kind < 4 or not self.names:
            names = [self.name() for _ in range(self.pick(1, 1, 1, 2, 3))]
            values = ", ".join(value() for _ in range(rng.randrange(1, len(names) + 2)))
            self.names += names
            return f"local {', '.join(names)} = {values}"
        if kind < 6:
            return f"{self.pick(*self.names)} = {value()}"
        if kind == 6:
            return f"{self.pick(*self.names)}, {self.pick(*self.names)} = {value()}, {value()}"
        if kind == 7:
            return f"O({value()})"
        if depth <= 0:
            return f"O({value()}, {value()})"
        depth -= 1
        if kind < 10:
            line = f"if {value()} then {self.block(depth, 2)}"
            if rng.random() < 0.4:
                line += f" elseif {value()} then {self.block(depth, 1)}"
            if rng.random() < 0.5:
                line += f" else {self.block(depth, 2)}"
            return line + " end"
        if kind == 10:
            i = self.name()
            span = f"{self.pick('1', '3', '0.5')}, {self.pick('3', '1', '4')}, {self.pick('1', '2', '-1', '0.5')}"
            stop = self.pick("", f"if {value()} then break end")
            return f"for {i} = {span} do T() {self.block(depth, 2, i)} {stop} end"
        if kind == 11:
            i, v = self.name(), self.name()
            items = ", ".join(value() for _ in range(3))
            return f"for {i}, {v} in ipairs({{{items}}}) do T() {self.block(depth, 2, i, v)} end"
        if kind == 12:
            i = self.name()
            return f"do local {i} = 0 while {i} < 3 do T() {i} = {i} + 1 {self.block(depth, 2)} end end"
        if kind == 13:
            i, n = self.name(), self.name()
            return f"do local {n} = 0 repeat T() local {i} = {n} {n} = {n} + 1 {self.block(depth, 2, i)} until {n} > 2 or {i} == 'no' end"
        if kind < 16:
            name, some = self.name(), [self.name() for _ in range(rng.randrange(3))]
            back = ", ".join(value() for _ in range(rng.randrange(3)))
            line = f"local function {name}({', '.join(some)}) T() {self.block(depth, 2, *some)} return {back} end"
            self.functions.append((name, len(some)))
            return line
        if kind == 16:
            return f"do local ok, m = pcall(function() T() {self.block(depth, 2)} end) O(ok, m) end"
        if kind == 17:
            t = self.name()
            line = f"local {t} = {{{', '.join(f'X({value()})' for _ in range(rng.randrange(4)))}}}"
            self.names.append(t)
            key = self.pick("1", f"#{t}", f"#{t} + 1", "'k'")
            return line + f" {t}[{key}] = X({value()}) {t}.k = {value()} O(#{t}, {t}[1], {t}.k)"
        if kind == 18:
            items = ", ".join(self.pick("1", "'x'", "2.5") for _ in range(4))
            change = self.pick("table.insert(a, 1, 9)", "table.remove(a)", "table.remove(a, 1)", "table.insert(a, 'q')", "a[#a] = nil")
            return f"do local a = {{{items}}} {change} O(table.concat(a, {self.pick(chr(39) * 2, repr(','))})) end"
        return f"O({self.command()})"


def program(seed):
    writer = Writer(seed)
    lines = [writer.statement(3) for _ in range(writer.rng.randrange(3, 10))]
    return HEAD + "\n".join(lines) + f"\nO({', '.join(writer.names[-5:] or ['1'])})\nreturn table.concat(out, '|')"


def reply(read, s, *args):
    s.sendall(encode(tuple(a if isinstance(a, bytes) else a.encode() for a in args)))
    return read.read()


def plain(x):
    x = x[1] if isinstance(x, tuple) else x
    return SIGNS.sub(rb"\1", CALLED.sub(rb"\1", NAMED.sub(rb"\1", x if isinstance(x, bytes) else repr(x).encode())))


def contents(read, s):
    look = {"string": ["get"], "list": ["lrange", "0", "-1"], "hash": ["hgetall"], "set": ["smembers"], "zset": ["zrange", "0", "-1", "withscores"]}
    found = {}
    for key in ("k0", "k1", "k2", "l1", "h1", "z1", "s1"):
        kind = plain(reply(read, s, "type", key)).decode().strip("+")
        for name, (verb, *rest) in look.items():
            if name in kind:
                value = reply(read, s, verb, key, *rest)
                found[key] = sorted(value) if name == "set" else value
    return found


def main():
    options = argparse.ArgumentParser()
    options.add_argument("server")
    options.add_argument("--seconds", type=float, default=5)
    options.add_argument("--seed", type=int, default=1)
    options.add_argument("--faults", type=int, default=1)
    options = options.parse_args()
    redis = shutil.which("redis-server")
    if not redis:
        sys.exit("redis-server is not installed")
    with tempfile.TemporaryDirectory() as work:
        port, other = unused(), unused()
        start = [options.server, "--port", str(port), "--appendonly", "yes", "--appendfilename", work + "/log"]
        ours = Server(start, port)
        theirs = Server([redis, "--port", str(other), "--save", "", "--dir", work], other)
        count, faults, seed = 0, 0, options.seed * 1000000
        try:
            a, b = ours.connect(), theirs.connect()
            for text, wanted in CASES:
                a.sendall(encode((b"EVAL", text.encode(), b"1", b"k", b"v")))
                got = b""
                while len(got) < len(wanted):
                    got += a.recv(65536) or sys.exit(f"{text}: the connection ended after {got}")
                if got != wanted:
                    sys.exit(f"{text}: {got} instead of {wanted}")
            left, right = Replies(a), Replies(b)
            until = time.time() + options.seconds
            while time.time() < until:
                if count % 500 == 0:
                    for s, read in ((a, left), (b, right)):
                        reply(read, s, "flushall")
                        reply(read, s, "script", "flush")
                text = program(seed)
                x, y = reply(left, a, "eval", text, "0"), reply(right, b, "eval", text, "0")
                if plain(x) != plain(y) and b"no value" not in plain(y):
                    faults += 1
                    p, q = plain(x), plain(y)
                    at = next((i for i, (u, v) in enumerate(zip(p, q)) if u != v), min(len(p), len(q)))
                    print(f"seed {seed}: {p[max(0, at - 60):at + 90]} instead of {q[max(0, at - 60):at + 90]}")
                    if faults >= options.faults:
                        sys.exit(1)
                    for s, read in ((a, left), (b, right)):
                        reply(read, s, "flushall")
                count, seed = count + 1, seed + 1
            before = contents(left, a)
            wanted = contents(right, b)
            if before != wanted and faults == 0:
                sys.exit(f"the data differ after {count} scripts: {before} instead of {wanted}")
            a.close()
            ours.close()
            ours = Server(start, port)
            a = ours.connect()
            after = contents(Replies(a), a)
            if after != before:
                sys.exit(f"the log gives back {after} instead of {before}")
        finally:
            ours.close()
            theirs.close()
    print(f"{count} scripts agree")


if __name__ == "__main__":
    main()
