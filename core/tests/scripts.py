import argparse
import random
import re
import shutil
import socket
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

BUSY = [
    "ping", "get x", "set x 1", "nosuch", "get", "multi", "exec", "discard", "unwatch", "config get port", "script exists x", "script load x",
    "script flush", "evalsha x 0", "eval_ro x 0", "reset", "echo x", "time", "publish a b", "auth x", "subscribe c", "client id",
    "function stats", "function kill", "function list", "fcall x 0",
]
FLAGS = [
    ("#!lua\nreturn 1", "eval"), ("#!lua flags=no-writes\nreturn redis.call('set', 'k', 1)", "eval"), ("#!lua flags=no-writes\nreturn redis.call('get', 'k')", "eval"),
    ("#!lua flags=no-writes,allow-stale\nreturn redis.call('exists', 'k')", "eval"), ("#!lua flags=what\nreturn 1", "eval"), ("#!lua name=x\nreturn 1", "eval"),
    ("#!python\nreturn 1", "eval"), ("#!lua", "eval"), ("#!lua flags=no-writes,\nreturn 1", "eval"), ("#!lua flags=allow-cross-slot-keys,allow-oom\nreturn 3", "eval"),
    ("#!lua  flags=no-writes\nreturn redis.call('set', 'k', 1)", "eval"), ("#!lua flags=\nreturn 5", "eval"), ("return redis.call('set', 'k', 1)", "eval_ro"), ("return redis.pcall('del', 'k').err", "eval_ro"),
    ("return redis.call('get', 'k')", "eval_ro"), ("return redis.call('pfcount', 'k')", "eval_ro"), ("return redis.call('publish', 'k', 'v')", "eval_ro"),
    ("return redis.call('zrange', 'k', 0, -1)", "eval_ro"), ("return redis.call('sort_ro', 'k')", "eval_ro"), ("return redis.call('getex', 'k')", "eval_ro"),
    ("return redis.call('xinfo', 'stream', 'k')", "eval_ro"), ("return redis.call('geosearch', 'k', 'fromlonlat', 1, 1, 'byradius', 1, 'm')", "eval_ro"),
    ("return redis.call('bitfield_ro', 'k', 'get', 'u8', 0)", "eval_ro"), ("return redis.call('dbsize')", "eval_ro"), ("return redis.call('hget', 'k', 'f')", "eval_ro"),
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


COUNTER = """#!lua name=counter
local function add(keys, args)
    local n = redis.call('incrby', keys[1], args[1])
    return {n, #keys, #args}
end
redis.register_function('add', add)
redis.register_function{function_name='seen', callback=function(keys) return redis.call('get', keys[1]) end, flags={'no-writes'}, description='reads one key'}
redis.register_function('fail', function() error('stopped') end)
redis.register_function('raise', function() return redis.error_reply('OWN text') end)
redis.register_function('names', function() return {type(KEYS), type(ARGV), type(redis.register_function), tostring(X)} end)
redis.register_function{function_name='sly', callback=function(keys) return redis.call('set', keys[1], 'x') end, flags={'no-writes'}}
"""
OTHER = "#!lua name=other\nredis.register_function('more', function(k, a) return a end)"

LIBRARIES = [
    ("function", "flush"), ("function", "load", COUNTER), ("function", "load", COUNTER), ("function", "load", "replace", COUNTER),
    ("function", "load", "#!lua name=long\nwhile true do end"), ("function", "load", OTHER), ("function", "load", "nope", OTHER), ("function", "load", OTHER.replace("name=other", "name=third")),
    ("function", "load", "replace", OTHER.replace("more", "add")), ("fcall", "more", "0", "still"),
    ("fcall", "add", "1", "n", "5"), ("fcall", "ADD", "1", "n", "5"), ("fcall_ro", "add", "1", "n", "5"), ("fcall_ro", "seen", "1", "n"), ("fcall", "seen", "1", "n"),
    ("fcall", "sly", "1", "n"), ("fcall", "fail", "0"), ("fcall", "raise", "0"), ("fcall", "names", "0"), ("fcall", "absent", "0"),
    ("fcall", "add", "x"), ("fcall", "add", "-1"), ("fcall", "add", "2", "n"), ("fcall", "add"), ("fcall_ro", "add"), ("function",),
    ("function", "load", "return 1"), ("function", "load", "#!lua\nreturn 1"), ("function", "load", "#!lua name=a-b\nreturn 1"), ("function", "load", "#!lua name=a name=b\nreturn 1"),
    ("function", "load", "#!lua name=a other=b\nreturn 1"), ("function", "load", "#!python name=a\nreturn 1"), ("function", "load", "#!lua name=a\nreturn 1"), ("function", "load", "#!lua name=a\nx x"),
    ("function", "load", "#!lua name=a\nredis.call('set', 'n', '1')"), ("function", "load", "#!lua name=a\nredis.register_function('a')"),
    ("function", "load", "#!lua name=a\nredis.register_function('a b', function() end)"), ("function", "load", "#!lua name=a\nredis.register_function('a', 1)"),
    ("function", "load", "#!lua name=a\nredis.register_function('a', function() end) redis.register_function('a', function() end)"),
    ("function", "load", "#!lua name=a\nredis.register_function{function_name='a', callback=function() end, flags={'odd'}}"),
    ("function", "load", "#!lua name=a\nredis.register_function{function_name='a', callback=function() end, odd=1}"),
    ("function", "list", "libraryname", "oth*"), ("function", "list", "withcode", "libraryname", "other"), ("function", "list", "libraryname", "none"), ("function", "list", "odd"),
    ("function", "list", "libraryname"), ("function", "stats"), ("function", "kill"), ("function", "nope"), ("function", "flush", "odd"), ("function", "delete", "none"),
    *(("eval", "math.randomseed(ARGV[1]) local t = {} for i = 1, 40 do t[i] = tostring(math.random(%s)) end return t" % args, "0", seed)
      for args in ("", "6", "-3, 3", "0, 2147483646", "5, 5") for seed in ("0", "7", "-1", "4294967297")),
    ("eval", "return pcall(math.random, 1, 2, 3) and 1 or 2", "0"),
    ("function", "load", "replace", "#!lua name=\"quoted\"\nredis.register_function{function_name='much', callback=function() return redis.call('set', 'much', '1') end, flags={'allow-oom'}}"),
    ("config", "set", "maxmemory", "1"),
    *((verb, name, "0") for verb in ("fcall", "fcall_ro") for name in ("add", "seen", "much")), ("function", "load", "x"), ("function", "restore", "x"), ("function", "delete", "none"),
    *(("eval", head + text, "0") for head in ("", "#!lua\n", "#!lua flags=no-writes\n", "#!lua flags=allow-oom\n") for text in ("return 1", "return redis.call('set', 'a', 'b')")),
    ("config", "set", "maxmemory", "0"),
    ("multi",), ("function", "x"), ("function", "load"), ("function", "stats", "x"), ("script", "x"), ("script", "load"), ("script", "kill", "x"), ("script", "exists"), ("exec",),
    ("function", "restore", "short"), ("function", "restore", "x", "odd"), ("eval", "return redis.call('fcall', 'add', '1', 'n', '1')", "0"),
    ("eval", "return type(redis.register_function)", "0"), ("get", "n"), ("multi",), ("fcall", "add", "1", "n", "1"), ("fcall", "absent", "0"), ("exec",), ("function", "delete", "other"), ("fcall", "more", "0"),
]


def bare(x):
    return [bare(y) for y in x] if isinstance(x, list) else x[1] if isinstance(x, tuple) else x


def shelf(read, s):
    found = {}
    for entry in bare(reply(read, s, "function", "list", "withcode")):
        entry = dict(zip(entry[::2], entry[1::2]))
        entry[b"functions"] = sorted(map(repr, entry[b"functions"]))
        found[entry[b"library_name"]] = entry
    return found


def libraries(ours, theirs, start, port):
    a, b = ours.connect(), theirs.connect()
    left, right = Replies(a), Replies(b)
    for line in LIBRARIES:
        x, y = reply(left, a, *line), reply(right, b, *line)
        if repr(x) != repr(y):
            sys.exit(f"{line}: {x} instead of {y}")
    reply(left, a, "function", "load", OTHER)
    reply(right, b, "function", "load", OTHER)
    if shelf(left, a) != shelf(right, b):
        sys.exit("the lists of functions differ")
    mine, yours = bare(reply(left, a, "function", "dump")), bare(reply(right, b, "function", "dump"))
    for how in ("flush", "replace"):
        for read, s, dump in ((left, a, yours), (right, b, mine)):
            if b"OK" not in plain(reply(read, s, "function", "restore", dump, how)):
                sys.exit("a dump of the other server is refused")
    kept = shelf(left, a)
    if kept != shelf(right, b):
        sys.exit("the restored functions differ")
    draw = random.Random(7)
    for turn in range(400):
        hurt = bytearray(draw.choice((mine, yours))[:-8])
        for _ in range(draw.randrange(1, 4)):
            hurt[draw.randrange(len(hurt) - 2)] = draw.randrange(256)
        reply(left, a, "function", "restore", bytes(hurt) + bytes(8), draw.choice(("append", "replace", "flush")))
        reply(left, a, "fcall", "add", "1", "n", "1")
    reply(left, a, "function", "restore", yours, "flush")
    if shelf(left, a) != kept:
        sys.exit("damaged dumps have changed the functions")
    a.close()
    ours.close()
    ours = Server(start, port)
    a = ours.connect()
    left = Replies(a)
    if shelf(left, a) != kept or reply(left, a, "fcall", "more", "0", "x") != [(b"$", b"x")]:
        sys.exit("the functions are lost after a restart")
    a.close()
    ours.close()
    path = Path(start[start.index("--appendfilename") + 1] + ".functions")
    whole = path.read_bytes()
    for hurt in (whole[:-1], whole[:20], whole[:40] + b"?" + whole[41:]):
        path.write_bytes(hurt)
        try:
            Server(start, port).close()
        except Exception:
            continue
        sys.exit("a damaged file of functions is accepted")
    path.write_bytes(whole)
    return Server(start, port)


def talk(s, *lines):
    s.settimeout(20)
    read, found = Replies(s), []
    for line in lines:
        found.append(reply(read, s, *line.split()))
    return found


def crowded(read, s):
    reply(read, s, "set", "text", "v")
    wrong = b"WRONGTYPE Operation against a key holding the wrong kind of value"
    cases = (
        ("return {1, 2, {err = 'x'}}", b"*3\r\n:1\r\n:2\r\n-x\r\n"),
        ("return {1, {ok = 'x'}, {err = 'y'}}", b"*3\r\n:1\r\n+x\r\n-y\r\n"),
        ("return {1, redis.pcall('lpush', 'text', '1')}", b"*2\r\n:1\r\n-" + wrong + b"\r\n"),
    )
    for edge in (256, 1024, 4096, 16384):
        for n in range(edge - 12, edge + 4):
            args = [b"a%d" % i for i in range(n)]
            for text, want in cases:
                s.sendall(encode((b"eval", text.encode(), b"0", *args)))
                got = s.recv(len(want), socket.MSG_WAITALL)
                if got != want:
                    sys.exit(f"{text} with {n} arguments: {got} instead of {want}")


NAMES = [
    "return {1, 2, {err='x'}}", "return {1, 2, {ok='x'}}", "return {1, redis.pcall('LPUSH', 's', '1')}",
    "return {1, 2, {3, x=4}, {err='x'}, {ok='y'}, {5, y=6}}", "return {err='x y'}", "return {ok='x y'}", "error({err='x y'})", "error('x y')",
    "return redis.call('LPUSH', 's', '1')", "return {redis.call('HGETALL', 'h'), redis.call('LRANGE', 'l', 0, -1), {ok='x'}}",
    r"""return {cjson.encode({ARGV[1], {ARGV[2]}}), cjson.decode([[{"new\n":[1,"other\t"]}]])['new\n'], {ok='x'}}""",
    "return {{cmsgpack.unpack(cmsgpack.pack('one', {'two', {'three'}}))}, {ok='x'}}",
    "return {string.format('%s %q %d', 'a b', 'c', 5), {string.gsub('a new text', '%a+', {new='old'})}, ('x'):rep(9) .. 1, {ok='x'}}",
]


def names(server, first, last, texts):
    s = server.connect()
    talk(s, "flushall", "set s text", "hset h f v", "rpush l a b c")
    read, found = Replies(s), []
    for text in texts:
        for n in range(first, last):
            found.append(((text, n), reply(read, s, "eval", text, "0", *map(str, range(1000000, 1000000 + n)))))
    s.close()
    return found


def busy(server):
    found = []
    s = server.connect()
    talk(s, "flushall", "config set lua-time-limit 20")
    found += talk(s, "script kill")
    early, spoilt = server.connect(), server.connect()
    talk(early, "multi", "incr e")
    talk(spoilt, "multi")
    for text in ("while true do end", "while true do pcall(function() while true do end end) end", "redis.call('set', 'w', '1') while true do end"):
        slow = server.connect()
        slow.sendall(encode((b"EVAL", text.encode(), b"0")))
        time.sleep(0.5)
        for line in BUSY:
            if "w" in text and line == "script kill":
                continue
            found.append((line, talk(s, line)))
        if "pcall" not in text:
            found += talk(early, "exec") + talk(spoilt, "incr e")
        s.sendall(encode((b"PING",)) * 3)
        found += [Replies(s).read()]
        s.close()
        s = server.connect()
        found += talk(s, "script kill")
        if "'w'" in text:
            break
        slow.settimeout(20)
        found += [Replies(slow).read()] + talk(s, "ping") + talk(spoilt, "exec", "multi")
    try:
        s.sendall(encode((b"SHUTDOWN", b"NOSAVE")))
        found.append(s.recv(100))
    except ConnectionError:
        found.append(b"")
    return found


def runs(server):
    found = []
    s = server.connect()
    read = Replies(s)
    talk(s, "config set lua-time-limit 20")
    reply(read, s, "function", "load", "replace", "#!lua name=slow\nredis.register_function('spin', function(keys, args) while true do end end)")
    for turn in range(2):
        slow = server.connect()
        slow.sendall(encode((b"fCall", b"SPIN", b"1", b"key", b"a b")))
        time.sleep(0.3)
        found += talk(s, "get x", "script kill", "function stats x", "function list")
        shown = bare(reply(read, s, "function", "stats"))
        if not 100 < int(shown[1][5][1:]) < 20000:
            sys.exit(f"the duration of a function is wrong: {shown}")
        found += [shown[0], shown[1][:5], shown[2:], *talk(s, "function kill"), Replies(slow).read(), *talk(s, "ping")]
    return found


def confirmed(server, start, port):
    s = server.connect()
    talk(s, "flushall", "config set lua-time-limit 1500")
    many = [server.connect() for _ in range(24)]
    blocker = server.connect()
    blocker.sendall(encode((b"EVAL", b"local n = 0 while n < 20000000 do n = n + 1 end", b"0")))
    time.sleep(0.1)
    for i, c in enumerate(many):
        if i == 16:
            c.sendall(encode((b"EVAL", b"redis.call('set', 'half', '1') while true do end", b"0")))
        else:
            c.sendall(encode((b"SET", b"c%d" % i, b"1")))
    time.sleep(4)
    for c in many:
        c.sendall(encode((b"PING",)))
    time.sleep(1)
    told = []
    for i, c in enumerate(many):
        c.settimeout(0.01)
        try:
            if c.recv(100).startswith(b"+OK\r\n") and i != 16:
                told.append(i)
        except TimeoutError:
            pass
    server.process.kill()
    server.process.wait()
    server = Server(start, port)
    try:
        s = server.connect()
        lost = [i for i in told if talk(s, f"get c{i}")[0] is None]
        if lost or talk(s, "get half")[0] is not None:
            sys.exit(f"confirmed but lost after a crash during a script: {lost} of {told}")
    finally:
        server.close()


COUNTERS = """#!lua name=counters
local n, cache, deep = 0, {}, 0
local function bump() n = n + 1 return n end
local function quiet() local x = 1 local function y() x = x + 1 end y() return x end
redis.register_function('direct', function() n = n + 1 return n end)
redis.register_function('helped', function() return bump() end)
redis.register_function('inner', function() local g = function() deep = 2 end g() return deep end)
redis.register_function{function_name='named', callback=function() deep, n = 1, 2 end}
redis.register_function('table', function() cache.n = 1 return cache.n end)
redis.register_function('own', function() local z = 0 z = z + 1 return z + quiet() end)
redis.register_function('reads', function(n) n = n[1] return deep end)
redis.register_function('last', function() bump = nil end)"""
WARNED = [("direct", "n"), ("helped", "n"), ("inner", "deep"), ("named", "deep n"), ("last", "bump")]


def warnings(command):
    port = unused()
    with tempfile.TemporaryFile() as said:
        ours = Server([command, "--port", str(port)], port, said)
        try:
            s = ours.connect()
            read = Replies(s)
            for text in ("return 1", COUNTERS.replace("'last'", "'direct'"), COUNTERS):
                got = reply(read, s, "function", "load", text)
            if bare(got) != b"counters":
                sys.exit(f"the library is refused: {got}")
            reply(read, s, "function", "load", "replace", COUNTERS)
            reply(read, s, "eval", "local n = 0 local function f() n = n + 1 end f() return n", "0")
        finally:
            ours.close()
        said.seek(0)
        lines = said.read().decode().splitlines()
    wanted = [
        [f"serve: library counters: the function {f} writes to the variable {v}, which starts anew at each call" for v in vs.split()]
        for f, vs in WARNED * 2
    ]
    if len(lines) != len(wanted) or any(x not in y for x, y in zip(lines, wanted)):
        sys.exit(f"other warnings than expected: {lines}")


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
    warnings(options.server)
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
            crowded(left, a)
            talk(a, "flushall")
            for text, verb in FLAGS:
                x, y = reply(left, a, verb, text, "0"), reply(right, b, verb, text, "0")
                if plain(x) != plain(y):
                    sys.exit(f"{verb} {text}: {x} instead of {y}")
            for first, last, texts in ((1, 1100, NAMES[:3]), (215, 260, NAMES), (980, 1030, NAMES), (4060, 4100, NAMES), (16350, 16390, NAMES)):
                for (where, x), (_, y) in zip(names(ours, first, last, texts), names(theirs, first, last, texts)):
                    if plain(x) != plain(y):
                        sys.exit(f"{where}: {x} instead of {y}")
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
            a.close()
            ours = libraries(ours, theirs, start, port)
            x, y = runs(ours) + busy(ours), runs(theirs) + busy(theirs)
            for p, q in zip(x, y):
                if repr(p) != repr(q):
                    sys.exit(f"during a slow script: {p} instead of {q}")
            ours.process.wait(20)
            ours = Server([*start, "--appendfsync", "always"], port)
            a = ours.connect()
            if talk(a, "get w")[0] is not None:
                sys.exit("half of a script is in the log")
            confirmed(ours, [*start, "--appendfsync", "always"], port)
        finally:
            ours.close()
            theirs.close()
    print(f"{count} scripts agree")


if __name__ == "__main__":
    main()
