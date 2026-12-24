import argparse
import ctypes
import random
import re
import shutil
import socket
import struct
import sys
import tempfile
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from cache import Replies, Server, encode

WORDS = [b"a", b"b", b"field:1", b"field:22", b"", b"\x00\r\n\xff", b"a longer name with spaces", b"x" * 251, b"y" * 700]
NUMBERS = [b"0", b"1", b"-1", b"10", b"007", b"9223372036854775807", b"-9223372036854775808", b"9223372036854775808",
           b"9223372036854775806", b" 1", b"", b"abc", b"100000", b"-55", b"3", b"5"]
HASHES = [b"h1", b"h2", b"h3", b"big", b"text"]
PAIRS = {b"HGETALL"}
BAGS = {b"HKEYS", b"HVALS", b"SMEMBERS", b"SINTER", b"SUNION", b"SDIFF"}
SCORES = [b"0", b"-0", b"0.0", b"inf", b"-inf", b"+inf", b"Infinity", b"nan", b"1e5", b"1e-320", b"1e400", b"1e-400", b"1.", b".5", b".", b"1e",
          b"", b" 1", b"0.1", b"0.3", b"9007199254740993", b"1e21", b"1.7976931348623157e308", b"-1.7976931348623157e308", b"x", b"3.0",
          b"0x10", b"-0X1.8p1", b"0x.8", b"0x1p-1080", b"0x1p5000", b"0x", b"0x1p", b"0x1.00000000000018"]
SETS = [b"s1", b"s2", b"s3", b"s4", b"large", b"none"]


LONG = re.compile(rb"-?\d+\.\d{8,}(e[+-]\d+)?|-?\d\.\d+e[+-]\d+|-?\d{15,}")


def requests(data):
    at = 0
    while at < len(data):
        end = data.index(b"\r\n", at)
        left, start, at = int(data[at + 1 : end]), at, end + 2
        for _ in range(left):
            end = data.index(b"\r\n", at)
            at = end + 4 + int(data[at + 1 : end])
        yield data[start:at]


class Pair(ctypes.Structure):
    _fields_ = [("size", ctypes.c_uint64), ("used", ctypes.c_uint64)]


class Local:
    def __init__(self, path, store, pool, evict=0):
        self.lib = ctypes.CDLL(str(path))
        self.lib.serve_more.restype = Pair
        self.lib.kinds_right.restype = ctypes.c_uint64
        self.cells, self.store, self.room = 1 << 16, store, 1 << 20
        self.whole = store + self.room + pool
        self.table = (ctypes.c_uint64 * self.cells)()
        self.memory = (ctypes.c_uint8 * self.whole)()
        self.reply = (ctypes.c_uint8 * (1 << 24))()
        self.first = 1024
        self.call(self.lib.cache_open, self.table, self.cells, 7, store)
        ctypes.c_uint64.from_buffer(self.memory, store).value = 0
        self.call(self.lib.kinds_open, self.table, self.cells, self.memory, self.whole, store + self.room, 99)
        self.marks = (ctypes.c_uint8 * (pool // 16 + 1))()
        self.table[0] = 1000
        self.table[12] = evict
        self.table[16] = 1 << 24

    def call(self, function, *args):
        return function(*[ctypes.c_uint64(a) if isinstance(a, int) else a for a in args])

    def ask(self, request):
        ctypes.c_uint64.from_buffer(self.memory, self.store).value = 0
        size = self.first
        for _ in range(4):
            a = self.call(self.lib.serve_more, self.table, self.cells, self.memory, self.whole, request,
                          len(request), self.reply, size)
            if a.size:
                assert a.used == len(request), (request[:80], a.used)
                return ctypes.string_at(self.reply, a.size)
            size = self.table[15]
        raise AssertionError((request[:80], "no reply"))

    def entries(self):
        at, size = self.store + 24, ctypes.c_uint64.from_buffer(self.memory, self.store).value
        data = ctypes.string_at(ctypes.byref(self.memory, at), size)
        while data:
            kind, key, value, number = struct.unpack_from("<BIIQ", data)
            yield kind, data[17 : 17 + key], data[17 + key : 17 + key + value], number
            data = data[17 + key + value :]

    def repeat(self, entry):
        kind, key, value, number = entry
        if kind == 5:
            replay = ctypes.c_uint32.from_buffer(self.memory, self.store + self.room + 1052)
            replay.value = 1
            replies = [self.ask(x) for x in requests(value)]
            replay.value = 0
            reply = next((x for x in replies if x.startswith(b"-")), replies[-1])
        elif kind == 1:
            reply = self.ask(encode([b"SET", key, value]))
        elif kind == 2:
            reply = self.ask(encode([b"DEL", key]))
        elif kind == 4:
            reply = self.ask(encode([b"FLUSHALL"]))
        elif kind == 6:
            before, self.table[0] = self.table[0], number
            reply = self.ask(encode([b"HLEN", key]))
            self.table[0] = before
        if kind == 3 or kind == 1 and number:
            reply = self.ask(encode([b"PEXPIRE", key, b"%d" % number] if number else [b"PERSIST", key]))
        assert not reply.startswith(b"-"), (entry, reply)
        return reply

    def value(self, key):
        def ask(*args):
            return parsed(self.ask(encode(args)))

        kind = ask(b"TYPE", key)
        if kind == b"+hash":
            pairs = sorted(twos([plain(x) for x in ask(b"HGETALL", key)]))
            names = [x for x, _ in pairs]
            return kind, pairs, ask(b"HPEXPIRETIME", key, b"FIELDS", b"%d" % len(names), *names), ask(b"PTTL", key)
        if kind == b"+set":
            return kind, sorted(plain(x) for x in ask(b"SMEMBERS", key)), ask(b"PTTL", key)
        if kind == b"+list":
            return kind, [plain(x) for x in ask(b"LRANGE", key, b"0", b"-1")], ask(b"PTTL", key)
        if kind == b"+zset":
            return kind, [plain(x) for x in ask(b"ZRANGE", key, b"0", b"-1", b"WITHSCORES")], ask(b"PTTL", key)
        if kind == b"+stream":
            return kind, ask(b"XRANGE", key, b"-", b"+"), ask(b"PTTL", key)
        return kind, ask(b"GET", key), ask(b"PTTL", key)

    def right(self):
        got = self.call(self.lib.kinds_right, self.table, self.cells, self.memory, self.whole, self.marks, len(self.marks))
        assert got == 0, got


class Text:
    def __init__(self, data):
        self.data = data

    def recv(self, n):
        raise EOFError


def parsed(data):
    replies = Replies(None)
    replies.data = data
    value = replies.read()
    assert not replies.data, data[:100]
    return value


def patient(rng, args):
    wait = rng.choice([b"0.001"] * 8 + [b"1e-9", b"-1", b"x", b"inf", b"", b"1e5000", b"9223372036854775807", b"-0"])
    if wait in (b"-0", b"1e-9"):
        wait = b"0.0001"
    if args[0] in (b"LMPOP", b"ZMPOP"):
        return [b"B" + args[0], wait, *args[1:]]
    if args[0] in (b"LPOP", b"RPOP", b"ZPOPMIN", b"ZPOPMAX"):
        return [b"B" + args[0], *args[1:2] * rng.choice([1, 1, 2]), wait]
    if args[0] in (b"LMOVE", b"RPOPLPUSH"):
        return [b"B" + args[0], *args[1:], wait]
    return args


def request_list(rng):
    lists = [b"l1", b"l2", b"l3", b"long", b"none"]
    key = rng.choice(lists)
    if rng.random() < 0.3:
        key = b"long"
    if rng.random() < 0.01:
        key = b"text"
    def value():
        return rng.choice(WORDS + NUMBERS) if rng.random() < 0.2 else b"e%d" % rng.randrange(12)
    def index():
        return rng.choice(NUMBERS) if rng.random() < 0.1 else b"%d" % rng.randrange(-40, 40)
    if key == b"long":
        def index():
            return b"%d" % rng.randrange(-3000, 3000)
    def side():
        return rng.choice([b"LEFT", b"RIGHT", b"left", b"right"]) if rng.random() < 0.98 else b"x"
    kind = rng.choice(b"LPUSH LPUSH RPUSH RPUSH LPUSHX RPUSHX LPOP RPOP LRANGE LRANGE LINDEX LLEN LTRIM LSET LINSERT LREM LPOS "
                      b"LMOVE RPOPLPUSH LMPOP DEL TYPE SET".split())
    if kind in (b"LPUSH", b"RPUSH", b"LPUSHX", b"RPUSHX"):
        args = [value() for _ in range(rng.choice([1, 1, 2, 5, 60 if key != b"long" else 400]))]
    elif kind in (b"LPOP", b"RPOP"):
        args = rng.choice([[], [], [b"1"], [b"3"], [b"50"], [b"0"], [rng.choice(NUMBERS)], [b"1", b"2"]])
    elif kind == b"LRANGE":
        args = [index(), index()]
    elif kind == b"LTRIM":
        args = [index(), index()]
        if rng.random() < 0.7:
            args = [b"%d" % rng.randrange(5), b"%d" % -rng.randrange(1, 5)]
    elif kind == b"LINDEX":
        args = [index()]
    elif kind == b"LSET":
        args = [rng.choice([b"x", b"%d" % rng.randrange(-3000 if key == b"long" else -9, 3000 if key == b"long" else 9)]), value()]
    elif kind == b"LINSERT":
        args = [rng.choice([b"BEFORE", b"after", b"AFTER", b"before", b"x"]), value(), value()]
    elif kind == b"LREM":
        args = [rng.choice([b"0", b"1", b"-1", b"3", b"-4", rng.choice(NUMBERS)]), value()]
    elif kind == b"LPOS":
        args = [value()]
        for name in (b"RANK", b"COUNT", b"MAXLEN"):
            if rng.random() < 0.3:
                args += [name, rng.choice([b"0", b"1", b"-1", b"2", b"-3", b"5", b"30", rng.choice(NUMBERS)])]
        if rng.random() < 0.05:
            args += [b"COUNT"]
    elif kind == b"LMOVE":
        args = [rng.choice(lists), side(), side()]
    elif kind == b"RPOPLPUSH":
        args = [rng.choice(lists)]
    elif kind == b"LMPOP":
        names = [rng.choice(lists) for _ in range(rng.choice([1, 2, 3]))]
        key = rng.choice([b"%d" % len(names)] * 6 + [b"0", b"x", b"9"])
        args = names + [side()] + rng.choice([[], [], [b"COUNT", b"2"], [b"COUNT", b"100"], [b"COUNT", b"0"], [b"COUNT"], [b"x", b"1"]])
    elif kind == b"SET":
        key, args = rng.choice([b"text", b"text", key]), [b"string"]
    elif kind == b"DEL":
        args = []
        if key == b"long" and rng.random() < 0.9:
            key = b"l1"
    else:
        args = []
    if rng.random() < 0.01:
        args = args[:-1] if args and rng.random() < 0.5 else args + [b"x"]
    return patient(rng, [kind, key, *args]) if rng.random() < 0.3 else [kind, key, *args]


def request_sorted(rng):
    names = [b"z1", b"z2", b"z3", b"wide", b"none"]
    key = rng.choice(names)
    if rng.random() < 0.3:
        key = b"wide"
    if rng.random() < 0.01:
        key = b"text"
    many = 3000 if key == b"wide" else 30
    def member():
        return rng.choice(WORDS) if rng.random() < 0.1 else b"m%d" % rng.randrange(many)
    def real():
        return rng.choice(SCORES) if rng.random() < 0.3 else b"%d" % rng.randrange(-20, 20) if rng.random() < 0.6 else b"%.*g" % (rng.randrange(1, 18), rng.uniform(-100, 100))
    def index():
        return rng.choice(NUMBERS) if rng.random() < 0.05 else b"%d" % rng.randrange(-many, many)
    def edge():
        return (b"(" if rng.random() < 0.3 else b"") + (rng.choice([b"-inf", b"+inf", b"x", b""]) if rng.random() < 0.2 else real())
    def mark():
        return rng.choice([b"-", b"+", b"x", b""]) if rng.random() < 0.3 else rng.choice([b"[", b"("]) + member()
    def limit():
        return rng.choice([[], [], [b"LIMIT", b"%d" % rng.randrange(-1, 10), b"%d" % rng.randrange(-2, 10)], [b"limit", b"x", b"1"], [b"LIMIT", b"1"]])
    def scores():
        return rng.choice([[], [b"WITHSCORES"], [b"withscore"]]) if rng.random() < 0.9 else [b"x"]
    kind = rng.choice(b"ZADD ZADD ZADD ZADD ZADD ZREM ZREM ZSCORE ZMSCORE ZINCRBY ZCARD ZCOUNT ZLEXCOUNT ZRANK ZREVRANK ZRANGE ZRANGE "
                      b"ZRANGE ZREVRANGE ZRANGEBYSCORE ZREVRANGEBYSCORE ZRANGEBYLEX ZREVRANGEBYLEX ZRANGESTORE ZREMRANGEBYRANK "
                      b"ZREMRANGEBYSCORE ZREMRANGEBYLEX ZPOPMIN ZPOPMAX ZMPOP ZRANDMEMBER ZSCAN DEL TYPE SET".split())
    lex = rng.random() < 0.3 and kind in (b"ZADD", b"ZREM", b"ZCARD", b"ZRANGE", b"ZPOPMIN")
    if lex or kind.endswith(b"LEX") or kind == b"ZLEXCOUNT":
        key, many = b"lex", 300
    if kind == b"ZADD":
        args = [x for x in (b"NX", b"XX", b"GT", b"LT", b"CH", b"INCR") if rng.random() < 0.08]
        fixed = b"0" if key == b"lex" else None
        args = [x for x in args if x != b"INCR"] if fixed else args
        for _ in range(1 if b"INCR" in args else rng.choice([1, 1, 2, 5, 40])):
            args += [fixed or real(), member()]
    elif kind in (b"ZREM", b"ZMSCORE"):
        args = [member() for _ in range(rng.choice([1, 2, 8]))]
    elif kind == b"ZSCORE":
        args = [member()]
    elif kind == b"ZINCRBY":
        args = [real(), member()]
    elif kind in (b"ZCOUNT", b"ZREMRANGEBYSCORE"):
        args = [edge(), edge()]
    elif kind in (b"ZLEXCOUNT", b"ZREMRANGEBYLEX"):
        args = [mark(), mark()]
    elif kind in (b"ZRANK", b"ZREVRANK"):
        args = [member()] + rng.choice([[], [], [b"WITHSCORE"], [b"withscores"]])
    elif kind in (b"ZRANGE", b"ZRANGESTORE"):
        args = rng.choice([[index(), index()], [edge(), edge(), b"BYSCORE"]])
        if key == b"lex":
            args = [mark(), mark(), b"BYLEX"]
        args += rng.choice([[], [b"REV"]]) + limit() + ([] if kind == b"ZRANGESTORE" and rng.random() < 0.95 else scores())
        if kind == b"ZRANGESTORE":
            args.insert(0, rng.choice(names))
    elif kind in (b"ZREVRANGE", b"ZREMRANGEBYRANK"):
        args = [index(), index()] + (scores() if kind == b"ZREVRANGE" else [])
        if kind == b"ZREMRANGEBYRANK" and rng.random() < 0.7:
            args = [b"3", b"5"]
    elif kind in (b"ZRANGEBYSCORE", b"ZREVRANGEBYSCORE"):
        args = [edge(), edge()] + limit() + scores()
    elif kind in (b"ZRANGEBYLEX", b"ZREVRANGEBYLEX"):
        args = [mark(), mark()] + limit()
    elif kind in (b"ZPOPMIN", b"ZPOPMAX"):
        args = rng.choice([[], [b"1"], [b"4"], [b"0"], [rng.choice(NUMBERS)], [b"1", b"2"]])
    elif kind == b"ZMPOP":
        keys = [rng.choice(names) for _ in range(rng.choice([1, 2, 3]))]
        key = rng.choice([b"%d" % len(keys)] * 6 + [b"0", b"x", b"9"])
        args = keys + [rng.choice([b"MIN", b"MAX", b"min", b"x"])] + rng.choice([[], [b"COUNT", b"2"], [b"COUNT", b"0"], [b"COUNT"]])
    elif kind == b"ZRANDMEMBER":
        args = rng.choice([[], [rng.choice(NUMBERS)], [b"-9"], [b"4"], [b"40", b"WITHSCORES"], [b"-3", b"withscores"], [b"1", b"x"]])
    elif kind == b"ZSCAN":
        args = [rng.choice([b"0", b"0", b"x"])] + rng.choice([[], [b"COUNT", b"7"], [b"MATCH", b"m*1"], [b"NOVALUES"]])
    elif kind == b"SET":
        key, args = rng.choice([b"text", b"text", key]), [b"string"]
    elif kind == b"DEL":
        args = []
        if key == b"wide" and rng.random() < 0.9:
            key = b"z1"
    else:
        args = []
    if rng.random() < 0.01:
        args = args[:-1] if args and rng.random() < 0.5 else args + [b"x"]
    return patient(rng, [kind, key, *args]) if rng.random() < 0.3 else [kind, key, *args]


def request_mix(rng):
    if rng.random() < 0.6:
        return rng.choice([request_sorted, request_set])(rng)
    names = [b"z1", b"z2", b"z3", b"wide", b"lex", b"s1", b"s2", b"s3", b"none"]
    kind = rng.choice([b"ZUNION", b"ZINTER", b"ZDIFF", b"ZUNIONSTORE", b"ZINTERSTORE", b"ZDIFFSTORE", b"ZINTERCARD"])
    keys = [rng.choice(names) if rng.random() < 0.99 else b"text" for _ in range(rng.choice([1, 2, 2, 3, 5]))]
    count = b"%d" % len(keys) if rng.random() < 0.95 else rng.choice([b"0", b"-1", b"x", b"1", b"9"])
    args = [count, *keys]
    if rng.random() < 0.3:
        weights = [rng.choice([b"1", b"2", b"-1", b"0", b"0.5", b"inf", b"x" if rng.random() < 0.1 else b"3"]) for _ in keys]
        args += [b"WEIGHTS", *weights]
    if rng.random() < 0.4:
        args += [b"aggregate", rng.choice([b"SUM", b"min", b"MAX", b"x" if rng.random() < 0.1 else b"max"])]
    if rng.random() < 0.3:
        args += [b"WITHSCORES"]
    if kind == b"ZINTERCARD" and rng.random() < 0.8:
        args = [count, *keys] + rng.choice([[], [b"LIMIT", b"2"], [b"LIMIT", b"0"], [b"LIMIT", b"-1"], [b"LIMIT"]])
    if kind.endswith(b"STORE"):
        args.insert(0, rng.choice([b"z1", b"z2", b"z3", b"s4", b"text"]))
    return [kind, *args]


def request_stream(rng):
    def place():
        return rng.choice([b"%d" % rng.randrange(60), b"%d-%d" % (rng.randrange(60), rng.randrange(4)),
                           b"0", b"0-0", b"x", b"1-x", b"-", b"+", b"(5", b"18446744073709551615", b"1-2-3"])

    def trim():
        how = [rng.choice([b"MAXLEN", b"maxlen", b"MINID"]), *rng.choice([[], [b"~"], [b"="]])]
        how.append(rng.choice([b"%d" % rng.randrange(300)] * 6 + [b"-1", b"x", b""]))
        return how + (rng.choice([[b"LIMIT", b"150"], [b"LIMIT", b"0"], [b"LIMIT", b"-1"], [b"LIMIT"]]) if rng.random() < 0.2 else [])

    key = rng.choice([b"x1", b"x2", b"x3", b"x4"]) if rng.random() < 0.98 else rng.choice([b"text", b"h1"])
    kind = rng.choice([b"XADD"] * 8 + [b"XRANGE", b"XREVRANGE", b"XREAD", b"XREAD", b"XLEN", b"XDEL", b"XTRIM", b"XSETID", b"DEL"])
    if kind == b"XADD":
        head = trim() if rng.random() < 0.15 else []
        if rng.random() < 0.05:
            head.insert(0, b"NOMKSTREAM")
        spot = b"%d-*" % rng.randrange(70) if rng.random() < 0.7 else place()
        items = [rng.choice(WORDS) for _ in range(rng.choice([2, 2, 2, 4, 10, 3, 0] if rng.random() < 0.2 else [2, 4]))]
        return [kind, key, *head, spot, *items]
    if kind in (b"XRANGE", b"XREVRANGE"):
        ends = [rng.choice([b"-", place()]), rng.choice([b"+", place()])]
        if kind == b"XREVRANGE":
            ends.reverse()
        return [kind, key, *ends, *(rng.choice([[b"COUNT", b"3"], [b"count", b"0"], [b"COUNT", b"-1"], [b"COUNT"], [b"X", b"1"]])
                                    if rng.random() < 0.4 else [])]
    if kind == b"XREAD":
        keys = [rng.choice([b"x1", b"x2", b"x3", b"none", key]) for _ in range(rng.choice([1, 1, 2, 3]))]
        spots = [rng.choice([place(), b"$", b"+", b"0"]) for _ in keys]
        head = rng.choice([[], [], [b"COUNT", b"2"], [b"COUNT", b"0"], [b"COUNT", b"x"], [b"FOO", b"1"]])
        return [kind, *head, b"STREAMS", *keys, *(spots if rng.random() < 0.97 else spots[1:])]
    if kind == b"XDEL":
        return [kind, key, *(place() for _ in range(rng.choice([1, 1, 3])))]
    if kind == b"XTRIM":
        return [kind, key, *trim()]
    if kind == b"XSETID":
        more = rng.choice([[], [], [b"ENTRIESADDED", b"500"], [b"ENTRIESADDED", b"1", b"MAXDELETEDID", b"3-0"], [b"ENTRIESADDED"]])
        return [kind, key, place(), *more]
    return [kind, key]


def request_group(rng):
    key = rng.choice([b"x1", b"x2", b"x3", b"x4"]) if rng.random() < 0.98 else rng.choice([b"text", b"h1", b"none"])
    group = rng.choice([b"g", b"g", b"h", b"", b"group-with-a-long-name" * 3])
    peer = rng.choice([b"c1", b"c2", b"c3", b"count", b"", b"consumer" * 40])
    def place():
        return rng.choice([b"%d" % rng.randrange(60), b"%d-%d" % (rng.randrange(60), rng.randrange(4)), b"0", b"99"])
    def odd(*good):
        return rng.choice([*good] * 9 + [b"x", b"-1", b""])
    care = rng.choice([[]] * 5 + [[b"KEEPREF"], [b"delref"], [b"ACKED"], [b"ACKED", b"KEEPREF"]])
    def wait():
        return odd(b"0", b"0", b"1000000000")
    kind = rng.choice(b"""XGROUP XGROUP XREADGROUP XREADGROUP XREADGROUP XREADGROUP XREADGROUP XACK XACK XPENDING XPENDING XCLAIM XCLAIM
        XAUTOCLAIM XACKDEL XDELEX XINFO XINFO XTRIM XADD XADD XADD COPY RENAME DEL XSETID XDEL""".split())
    if kind == b"XGROUP":
        sub = rng.choice([b"CREATE"] * 5 + [b"create", b"SETID", b"DESTROY", b"CREATECONSUMER", b"DELCONSUMER", b"FOO"])
        spot = rng.choice([place(), b"0", b"$", b"$", b"+", b"-", b"x"]) if rng.random() < 0.6 else b"0"
        extra = rng.choice([[]] * 5 + [[b"MKSTREAM"], [b"ENTRIESREAD", odd(b"3", b"7000")], [b"mkstream", b"entriesread", b"2"], [b"ENTRIESREAD"]])
        if sub.upper() in (b"CREATE", b"SETID"):
            return [kind, sub, key, group, spot, *extra]
        return [kind, sub, key, group, *([peer] if sub.endswith(b"CONSUMER") or rng.random() < 0.05 else [])]
    if kind == b"XREADGROUP":
        keys = [key] if rng.random() < 0.8 else [rng.choice([b"x1", b"x2", key]) for _ in range(rng.choice([1, 2, 3]))]
        keys = list(dict.fromkeys(keys))
        spots = [b">" if rng.random() < 0.7 else rng.choice([b"0", place(), b"$", b"+", b"x"]) for _ in keys]
        options = [[b"GROUP", group, peer]]
        options += [[b"COUNT", odd(b"1", b"2", b"5", b"0")]] if rng.random() < 0.6 else []
        options += [[b"NOACK"]] if rng.random() < 0.1 else []
        options += [[b"CLAIM", wait()]] if rng.random() < 0.15 else []
        if rng.random() < 0.1:
            rng.shuffle(options)
        if rng.random() < 0.02:
            options.pop(0)
        return [kind, *sum(options, []), b"STREAMS", *keys, *(spots if rng.random() < 0.98 else spots[1:])]
    if kind == b"XACK":
        return [kind, key, group, *(place() for _ in range(rng.choice([1, 1, 3]))), *([b"x"] if rng.random() < 0.03 else [])]
    if kind == b"XPENDING":
        if rng.random() < 0.4:
            return [kind, key, group]
        head = [b"IDLE", wait()] if rng.random() < 0.3 else []
        tail = [peer] if rng.random() < 0.4 else []
        ends = [rng.choice([b"-", b"(3", place()]), rng.choice([b"+", b"(9", place()])]
        return [kind, key, group, *head, *ends, odd(b"1", b"10", b"0"), *tail, *([b"y"] if rng.random() < 0.05 else [])]
    if kind == b"XCLAIM":
        ids = sorted((place() for _ in range(rng.choice([1, 1, 2, 5]))), key=lambda x: [int(y) for y in x.split(b"-")])
        options = [[b"IDLE", odd(b"0", b"5", b"2000000000")], [b"TIME", odd(b"7", b"99999999999999")], [b"RETRYCOUNT", odd(b"5", b"0")],
                   [b"FORCE"], [b"FORCE"], [b"JUSTID"], [b"LASTID", odd(place())], [b"FOO"]]
        return [kind, key, group, peer, wait(), *ids, *sum(rng.sample(options, rng.choice([0, 1, 1, 2])), [])]
    if kind == b"XAUTOCLAIM":
        options = rng.choice([[]] * 3 + [[b"COUNT", odd(b"1", b"3")], [b"JUSTID"], [b"JUSTID", b"count", b"2"], [b"FOO"], [b"COUNT"]])
        return [kind, key, group, peer, wait(), rng.choice([b"0", b"0-0", b"-", b"(4", place(), b"x"]), *options]
    if kind in (b"XACKDEL", b"XDELEX"):
        ids = [place() for _ in range(rng.choice([1, 1, 3]))]
        parts = [care, [b"IDS", odd(b"%d" % len(ids)), *ids]]
        if rng.random() < 0.3:
            parts.reverse()
        return [kind, key, *([group] if kind == b"XACKDEL" else []), *sum(parts, [])]
    if kind == b"XINFO":
        sub = rng.choice([b"STREAM", b"stream", b"GROUPS", b"CONSUMERS", b"FOO"])
        if sub.upper() == b"STREAM":
            return [kind, sub, key, *rng.choice([[], [b"FULL"], [b"FULL", b"COUNT", b"3"], [b"full", b"count", b"0"], [b"FULL", b"COUNT"], [b"x"]])]
        return [kind, sub, key, *([group] if sub == b"CONSUMERS" else [])]
    if kind == b"XTRIM":
        return [kind, key, *rng.choice([[b"MAXLEN", b"%d" % rng.randrange(30)], [b"MINID", place()]]), *care]
    if kind == b"XADD":
        how = [*rng.choice([[b"MAXLEN", b"%d" % rng.randrange(30)], [b"MINID", place()]]), *care] if rng.random() < 0.2 else []
        return [kind, key, *how, b"%d-*" % rng.randrange(70), rng.choice(WORDS), rng.choice(WORDS)]
    if kind in (b"COPY", b"RENAME"):
        return [kind, key, rng.choice([b"x1", b"x2", b"x3", b"x4"]), *([b"REPLACE"] if kind == b"COPY" else [])]
    if kind in (b"XSETID", b"XDEL"):
        return [kind, key, place()]
    return [kind, key]


def timeless(args, reply):
    if not isinstance(reply, list):
        return reply
    kind = args[0].upper()
    if kind == b"XPENDING" and len(args) > 3:
        return [[x[0], x[1], x[3]] for x in reply]
    if kind == b"XREADGROUP" and any(x.upper() == b"CLAIM" for x in args[1:]):
        return [[key, [[*x[:2], *x[3:]] for x in found]] for key, found in reply]
    if kind == b"XINFO":
        def bare(x):
            if not isinstance(x, list):
                return x
            names = [y[1] if isinstance(y, tuple) else y for y in x]
            out = [bare(y) for y in x]
            for i, name in enumerate(names[:-1]):
                if name in (b"idle", b"inactive", b"seen-time", b"active-time", b"radix-tree-keys", b"radix-tree-nodes"):
                    out[i + 1] = name in (b"inactive", b"active-time") and names[i + 1] == b":-1"
                if name == b"pending" and isinstance(x[i + 1], list):
                    out[i + 1] = [[*y[:-2], y[-1]] for y in x[i + 1]]
            return out
        return bare(reply)
    return reply


def request_set(rng):
    key = rng.choice(SETS)
    names = [rng.choice(SETS) for _ in range(rng.choice([1, 1, 2, 3, 5]))]
    wide = 4000 if rng.random() < 0.3 else 40
    def member():
        return rng.choice(WORDS + NUMBERS) if rng.random() < 0.2 else b"m%d" % rng.randrange(wide)
    if rng.random() < 0.01:
        key = b"text"
    kind = rng.choice(b"SADD SADD SADD SADD SREM SREM SCARD SMEMBERS SISMEMBER SMISMEMBER SPOP SPOP SRANDMEMBER SMOVE SINTER "
                      b"SUNION SDIFF SINTERSTORE SUNIONSTORE SDIFFSTORE SINTERCARD SSCAN DEL TYPE GET SET HSET".split())
    if kind in (b"SADD", b"SREM", b"SMISMEMBER"):
        args = [member() for _ in range(rng.choice([1, 1, 2, 5, 60]))]
    elif kind == b"SISMEMBER":
        args = [member()]
    elif kind == b"SPOP":
        args = rng.choice([[], [], [b"1"], [b"3"], [b"20"], [b"0"], [rng.choice(NUMBERS)], [b"1", b"2"]])
    elif kind == b"SRANDMEMBER":
        args = rng.choice([[], [rng.choice(NUMBERS)], [b"-9"], [b"4"], [b"40"], [b"1", b"x"]])
    elif kind == b"SMOVE":
        args = [rng.choice(SETS), member()]
    elif kind in (b"SINTER", b"SUNION", b"SDIFF"):
        args = names[1:]
    elif kind in (b"SINTERSTORE", b"SUNIONSTORE", b"SDIFFSTORE"):
        args = names
    elif kind == b"SINTERCARD":
        key = rng.choice([b"%d" % len(names), b"%d" % len(names), b"0", b"x", b"9"])
        args = names + rng.choice([[], [], [b"LIMIT", b"2"], [b"LIMIT", b"-1"], [b"LIMIT"], [b"LIMIT", b"0"], [b"x", b"1"]])
    elif kind == b"SSCAN":
        args = [rng.choice([b"0", b"0", b"x"])] + rng.choice([[], [b"COUNT", b"7"], [b"MATCH", b"m*1"], [b"NOVALUES"]])
    elif kind == b"SET":
        key, args = rng.choice([b"text", key, b"text", b"text"]), [b"string"]
    elif kind == b"HSET":
        key, args = rng.choice([b"text", key]), [b"f", b"v"]
    elif kind == b"DEL":
        args = []
        if key == b"large" and rng.random() < 0.8:
            key = b"s1"
    else:
        args = []
    if rng.random() < 0.01:
        args = args[:-1] if args and rng.random() < 0.5 else args + [b"x"]
    return [kind, key, *args]


def request(rng):
    key = rng.choice(HASHES[:3])
    def field():
        return rng.choice(WORDS) if rng.random() < 0.3 else b"f%d" % rng.randrange(60)
    def value():
        return rng.choice(WORDS + NUMBERS) if rng.random() < 0.6 else b"v" * rng.randrange(300)
    if rng.random() < 0.3:
        key = b"big"
        def field():
            return b"member:%d" % rng.randrange(3000)
    if rng.random() < 0.02:
        key = rng.choice([b"text", b"none"])
    kind = rng.choice(b"HSET HSET HSET HSETNX HMSET HGET HGET HMGET HDEL HDEL HLEN HEXISTS HSTRLEN HGETALL HKEYS HVALS "
                      b"HINCRBY HINCRBYFLOAT HSCAN HRANDFIELD DEL EXISTS TYPE SET GET EXPIRE PERSIST".split())
    if kind in (b"HSET", b"HMSET"):
        many = rng.choice([1, 1, 2, 5, 40])
        short = rng.random() < 0.3
        args = [x for _ in range(many) for x in (field(), b"%d" % rng.randrange(99) if short else value())]
    elif kind == b"HSETNX":
        args = [field(), value()]
    elif kind in (b"HGET", b"HEXISTS", b"HSTRLEN"):
        args = [field()]
    elif kind in (b"HMGET", b"HDEL"):
        args = [field() for _ in range(rng.choice([1, 2, 3, 30]))]
    elif kind == b"HINCRBY":
        args = [rng.choice([b"n1", b"n2", field()]), rng.choice(NUMBERS)]
    elif kind == b"HINCRBYFLOAT":
        args = [rng.choice([b"r1", b"r2", b"r3"]), rng.choice([b"0.25", b"-1.5", b"3", b"-0", b"1e3", b"-7.5e2", b"inf", b"x", b"", b"1e5000"])]
        if rng.random() < 0.1:
            kind, args = b"HSET", [b"r3", rng.choice([b"word", b"", b"inf", b"2.50"])]
    elif kind == b"HSCAN":
        args = [rng.choice([b"0", b"0", b"x", b"-1", b""])]
        args += rng.choice([[], [b"COUNT", b"5"], [b"MATCH", b"*1*"], [b"NOVALUES"], [b"COUNT", b"0"], [b"COUNT"], [b"COUNT", b"x"]])
    elif kind == b"HRANDFIELD":
        args = rng.choice([[], [rng.choice(NUMBERS)], [b"5", b"WITHVALUES"], [b"-7", b"withvalues"], [b"3", b"x"], [b"2", b"withvalues", b"x"]])
    elif kind == b"SET":
        key, args = b"text", [b"string"]
    elif kind == b"EXPIRE":
        args = [b"1000"]
    elif kind == b"DEL":
        if key == b"big" and rng.random() < 0.8:
            key = b"h1"
        args = []
    else:
        args = []
    if rng.random() < 0.01:
        args = args[:-1] if args and rng.random() < 0.5 else args + [b"x"]
    return [kind, key, *args]


def plain(value):
    if isinstance(value, tuple):
        return value[1]
    return value


def unsigned(value):
    if isinstance(value, list):
        return [unsigned(x) for x in value]
    if isinstance(value, tuple) and value[1] == b"-0":
        return value[0], b"0"
    if isinstance(value, tuple) and LONG.fullmatch(value[1]):
        return value[0], float(value[1])
    return value


def alike(a, b):
    if isinstance(a, list) and isinstance(b, list) and len(a) == len(b):
        both = [alike(x, y) for x, y in zip(a, b)]
        return [x for x, _ in both], [y for _, y in both]
    if isinstance(a, tuple) and isinstance(b, tuple) and isinstance(a[1], float) != isinstance(b[1], float):
        try:
            return (a[0], float(a[1])), (b[0], float(b[1]))
        except ValueError:
            pass
    return a, b


def everything(ask, name, key, extra):
    cursor, found = b"0", []
    for _ in range(100000):
        got = ask([name, key, cursor, *extra])
        if isinstance(got, bytes):
            return got
        cursor = plain(got[0])
        found += [plain(x) for x in got[1]]
        if cursor == b"0":
            return found
    raise AssertionError("the scan does not end")


def request_once(rng):
    key = rng.choice([b"i1", b"i2", b"i3"]) if rng.random() < 0.97 else rng.choice([b"text", b"none", b"i4"])
    if rng.random() < 0.15:
        return [b"XADD", key, b"9999999999999-%d" % rng.randrange(1, 3), b"a", b"1"]
    def number():
        return rng.choice([b"x", b"0", b"-1", b"86401", b"10001", b"9223372036854775808", b""])
    if rng.random() < 0.12:
        args = [x for _ in range(rng.choice([0, 1, 1, 1, 2])) for x in
                rng.choice([(b"IDMP-MAXSIZE", b"%d" % rng.choice([1, 2, 3, 40, 100])), (b"idmp-duration", rng.choice([b"86400", b"80000"]))])]
        if rng.random() < 0.2:
            args += rng.choice([[b"IDMP-MAXSIZE", number()], [b"IDMP-DURATION", number()], [b"x", b"1"], [b"IDMP-MAXSIZE"], [b"IDMP-DURATION"]])
        return [b"XCFGSET", key, *args]
    if rng.random() < 0.15:
        return rng.choice([[b"XINFO", b"STREAM", key], [b"XTRIM", key, b"MAXLEN", b"2"], [b"COPY", key, b"i4", b"REPLACE"], [b"RENAME", key, b"i2"],
                           [b"XLEN", key], [b"DEL", key], [b"XRANGE", key, b"-", b"+"], [b"XINFO", b"STREAM", key, b"FULL"]])
    who = rng.choice([b"p", b"q", b"producer" * 9, b"", b"p%d" % rng.randrange(30)])
    pairs = [x for _ in range(rng.choice([1, 1, 2, 3])) for x in (rng.choice([b"a", b"b", b"ab", b""]), rng.choice([b"1", b"b1", b"", b"2" * 400, b"%d" % rng.randrange(30)]))]
    once = rng.choice([[b"IDMP", who, rng.choice([b"%d" % rng.randrange(200), b"i", b"", b"long" * 200])], [b"idmpauto", who]])
    if rng.random() < 0.06:
        once += rng.choice([[b"IDMP", b"p", b"1"], [b"IDMPAUTO", b"p"], [b"NOMKSTREAM"], [b"MAXLEN", b"5"], [b"LIMIT", b"5"], [b"MAXLEN", b"x"]])
    if rng.random() < 0.1:
        once = rng.choice([[b"NOMKSTREAM"], [b"MAXLEN", b"5"], [b"MINID", b"5"], [b"MAXLEN", b"5", b"KEEPREF"], [b"LIMIT", b"5"]]) + once
    args = [b"XADD", key, *once, b"*" if rng.random() < 0.97 else rng.choice([b"5-*", b"9999999999999-9", b"5", b"x", b"0-0"]), *pairs]
    return args if rng.random() < 0.97 else args[: rng.randrange(2, len(args))]


def request_time(rng):
    if rng.random() < 0.5:
        return request(rng)
    key = rng.choice(HASHES[:3]) if rng.random() < 0.97 else rng.choice([b"text", b"none"])
    def field():
        return rng.choice(WORDS) if rng.random() < 0.3 else b"f%d" % rng.randrange(60)
    def count(n):
        return b"%d" % n if rng.random() < 0.97 else rng.choice([b"0", b"-1", b"x", b"1", b"9", b"9999999999"])
    fields = [field() for _ in range(rng.choice([1, 1, 2, 5, 30]))]
    tail = [rng.choice([b"FIELDS", b"fields"]), count(len(fields)), *fields]
    kind = rng.choice(b"HEXPIRE HPEXPIRE HEXPIREAT HPEXPIREAT HEXPIREAT HTTL HPTTL HEXPIRETIME HPEXPIRETIME HPERSIST "
                      b"HGETDEL HGETEX HGETEX HSETEX HSETEX HSETEX".split())
    fixed = [b"4000000000", b"5000000000", b"6000000000", b"1", b"0"]
    def exact(one):
        return rng.choice(fixed) + (b"" if one else b"000")
    wrong = [b"x", b"-1", b"99999999999999", b"9223372036854775807", b""]
    if kind in (b"HEXPIREAT", b"HPEXPIREAT"):
        when = exact(kind == b"HEXPIREAT") if rng.random() < 0.95 else rng.choice(wrong)
        flags = [rng.choice([b"NX", b"XX", b"GT", b"lt", b"GT", b"x"]) for _ in range(rng.choice([0, 0, 1, 1, 1, 2]) if rng.random() < 0.9 else 3)]
        args = [when, *flags, *tail] if rng.random() < 0.9 else [when, *tail, *flags]
        if rng.random() < 0.02:
            args = [when, *flags, b"GT", b"NX", b"XX", b"GT"]
    elif kind in (b"HEXPIRE", b"HPEXPIRE"):
        when = rng.choice([b"200000000", b"100000000", b"300000000", b"0"]) if rng.random() < 0.95 else rng.choice(wrong)
        args = [when, *rng.choice([[], [], [b"NX"], [b"xx"]]), *tail]
    elif kind in (b"HGETEX", b"HSETEX"):
        if kind == b"HSETEX":
            fields = list(dict.fromkeys(fields))
            tail = [tail[0], count(len(fields))] + [x for f in fields for x in (f, rng.choice(WORDS + NUMBERS) if rng.random() < 0.6 else b"v" * rng.randrange(300))]
        some = rng.choice([[], [b"EXAT", exact(True)], [b"PXAT", exact(False)], [b"EX", b"200000000"], [b"PX", b"100000000"], [b"EX", b"0"],
                           [b"PERSIST"] if kind == b"HGETEX" else [b"KEEPTTL"], [rng.choice([b"EX", b"PXAT"]), rng.choice(wrong)] if rng.random() < 0.2 else []])
        if kind == b"HSETEX" and rng.random() < 0.3:
            some = rng.choice([[b"FNX"], [b"fxx"], [b"FNX", b"FXX"] if rng.random() < 0.1 else [b"FXX"]]) + some
        if rng.random() < 0.02:
            some += rng.choice([[b"EX", b"5"], [b"PERSIST"], [b"KEEPTTL"], [b"x"], [b"EX"]])
        args = [*some, *tail] if rng.random() < 0.9 else [*tail, *some]
    else:
        args = tail if rng.random() < 0.98 else rng.choice([tail[1:], tail + [b"f1"], [b"x", *tail[1:]]])
    if rng.random() < 0.02:
        args = args[:-1]
    return [kind, key, *args]


def request_name(rng):
    names = [b"h1", b"h2", b"s1", b"s2", b"l1", b"l2", b"text"]
    kind = rng.choice(b"RENAME RENAME RENAMENX RENAMENX APPEND STRLEN GETRANGE INCRBYFLOAT SORT SORT".split())
    if kind.startswith(b"RENAME"):
        return [kind, rng.choice(names), rng.choice(names)]
    if kind == b"SORT":
        order = rng.choice([[b"ALPHA"], [b"ALPHA", b"DESC"], [b"BY", b"h1->*"], [b"ALPHA", b"GET", b"#", b"GET", b"text"]])
        return [kind, rng.choice(names), *order, *([b"STORE", rng.choice(names)] if rng.random() < 0.7 else [])]
    return [kind, rng.choice(names), *{b"STRLEN": [], b"GETRANGE": [b"0", b"2"]}.get(kind, [b"1"])]


def twos(items):
    return list(zip(items[::2], items[1::2]))


def same(args, a, b, ask):
    kind = args[0].upper()
    if kind in (b"HTTL", b"HPTTL", b"HEXPIRETIME", b"HPEXPIRETIME") and isinstance(a, list) and isinstance(b, list):
        near = 900000 if kind.startswith(b"HP") else 900
        pairs = [(int(x[1:]), int(y[1:])) for x, y in zip(a, b, strict=True)]
        return all(x == y or min(x, y) > 0 and abs(x - y) < near for x, y in pairs)
    if kind in (b"BLMOVE", b"BRPOPLPUSH") and b == b"*-1":
        return a is None
    raw = a
    if kind.startswith((b"Z", b"BZ")):
        a, b = alike(unsigned(a), unsigned(b))
    if isinstance(a, (bytes, float)) or isinstance(b, (bytes, float)) or a is None or b is None:
        return a == b
    if kind == b"SORT":
        return sorted(map(repr, a)) == sorted(map(repr, b))
    if kind in PAIRS:
        return sorted(twos([plain(x) for x in a])) == sorted(twos([plain(x) for x in b]))
    if kind in BAGS:
        return sorted(map(plain, a)) == sorted(map(plain, b))
    if kind == b"HRANDFIELD":
        if isinstance(a, tuple):
            return ask([b"HEXISTS", args[1], a[1]]) == b":1"
        got = [plain(x) for x in a]
        if len(a) != len(b):
            return False
        pairs = twos(got) if len(args) == 4 else [(x, None) for x in got]
        if int(args[2]) > 0 and len({x for x, _ in pairs}) != len(pairs):
            return False
        return all(plain(ask([b"HGET", args[1], x])) == y if len(args) == 4 else ask([b"HEXISTS", args[1], x]) == b":1"
                   for x, y in pairs)
    if kind == b"SRANDMEMBER":
        if isinstance(a, tuple):
            return ask([b"SISMEMBER", args[1], a[1]]) == b":1"
        got = [plain(x) for x in a]
        if len(a) != len(b) or int(args[2]) > 0 and len(set(got)) != len(got):
            return False
        return not got or set(ask([b"SMISMEMBER", args[1], *got])) == {b":1"}
    if kind == b"ZRANDMEMBER":
        if isinstance(raw, tuple):
            return ask([b"ZSCORE", args[1], raw[1]]) is not None
        got = twos(raw) if len(args) == 4 else [(x, None) for x in raw]
        if len(a) != len(b) or int(args[2]) > 0 and len({plain(x) for x, _ in got}) != len(got):
            return False
        for member, score in got:
            want = unsigned(ask([b"ZSCORE", args[1], plain(member)]))
            if want is None or score is not None and unsigned(score) != want:
                return False
        return True
    if kind in (b"HSCAN", b"SSCAN", b"ZSCAN"):
        return True
    return a == b


def popped(args, a, ask):
    got = [plain(x) for x in a] if isinstance(a, list) else [plain(a)]
    size = ask([b"SCARD", args[1]])
    want = 1 if len(args) == 2 else min(int(args[2]), int(size[1:]))
    if len(got) != want or len(set(got)) != want:
        return False
    return not got or ask([b"SREM", args[1], *got]) == b":%d" % want


def stress(library, rng, turns, evict, store, pool, spread=400):
    local = Local(library, store, pool, evict)
    mirror, names = Local(library, 1 << 22, 1 << 23), set()
    mirror.table[0] = 0
    refused = 0
    for turn in range(turns):
        args = rng.choice([request, request_set, request_list, request_sorted, request_mix, request_name, request_stream, request_group, request_time, request_once])(rng)
        if args[0].startswith(b"H"):
            args = [b"%d" % rng.randrange(40) if x in (b"200000000", b"100000000", b"300000000") else x for x in args]
        if len(args) > 1 and rng.random() < 0.9:
            args[1] += b":%d" % rng.randrange(spread)
            if args[0].startswith(b"RENAME") and len(args) > 2:
                args[2] += b":%d" % rng.randrange(spread)
        if rng.random() < 0.1:
            args = [b"PEXPIRE", args[1], b"%d" % rng.randrange(200)]
        names.update(args[1:4])
        data = encode(args)
        said = local.ask(data)
        for entry in local.entries():
            again = mirror.repeat(entry)
            if entry[0] == 5 and entry[2] == data and again != said:
                assert local.ask(encode([b"EXISTS", args[1]])) == b":0\r\n", (turn, args[:6], said[:80], again[:80])
        reply = parsed(said)
        if isinstance(reply, bytes) and reply.startswith(b"-OOM"):
            refused += 1
        local.table[0] += rng.randrange(3)
        if turn % 10 == 0:
            ctypes.c_uint64.from_buffer(local.memory, local.store).value = 0
            local.call(local.lib.cache_sweep, local.table, local.cells, local.memory, local.store + local.room, 20)
            for entry in local.entries():
                mirror.repeat(entry)
            local.right()
        assert not local.table[26], (turn, args[:3])
    mirror.right()
    mirror.table[0] = local.table[0]
    for name in names:
        a, b = local.value(name), mirror.value(name)
        assert a == b, (name, a, b)
    print(turns, "commands,", refused, "refused,", local.table[7], "keys,", local.table[17], "expired,",
          local.table[18], "evicted")


def ordered(folder):
    calls = {}
    for path in folder.glob("*.pel"):
        text = path.read_text()
        if path.stem in ("kinds", "pool", "cache", "server") or not re.search(r"^use (kinds|commands);", text, re.M):
            continue
        for name, body in re.findall(r"^(?:pub )?fn (\w+)\(.*?^\{\n(.*?)^\}", text, re.M | re.S):
            calls[name] = re.findall(r"\b([a-z_]\w*)\(", body)
    rooms, opens = {"kinds_ready", "record_room", "cache_room"}, {"kind_open", "cache_find"}
    for known in (rooms, opens):
        while more := {n for n, c in calls.items() if n not in known and known & set(c)}:
            known |= more
    direct = {"kinds_ready", "kinds_room", "record_room", "cache_room", "time_room"}
    for name, order in calls.items():
        for i, call in enumerate(order):
            after = set(order[i + 1 :])
            if call in direct and after and opens & (set(order[:i]) - rooms):
                assert opens & after, f"{name} opens a key, makes room and does not open it again"


def moved(library):
    for size in (5, 30, 400, 600):
        for count in range(1, 260):
            local = Local(library, 1 << 20, 1 << 20)
            def name(i):
                return b"%0*d" % (size, i)
            local.ask(encode([b"ZADD", b"z"] + [x for i in range(count) for x in (b"%d" % (i + 10), name(i))]))
            local.ask(encode([b"ZADD", b"z", b"1", name(count // 2)]))
            assert local.ask(encode([b"ZSCORE", b"z", name(count // 2)])) == b"$1\r\n1\r\n", (size, count)
            local.right()


def reused(library):
    for size in (5, 900):
        for count in (3, 87):
            for timed in (False, True):
                local = Local(library, 1 << 22, 1 << 21)
                names = [b"f%d" % i for i in range(count)]
                for turn in range(3000):
                    calls = [[b"HSET", b"h"] + [x for n in names for x in (n, b"v" * size)], [b"DEL", b"h"]]
                    if timed:
                        calls.insert(1, [b"HEXPIRE", b"h", b"1000", b"FIELDS", b"%d" % count, *names])
                    for args in calls:
                        reply = local.ask(encode(args))
                        assert not reply.startswith(b"-"), (size, count, timed, turn, reply)
                local.right()


def evicted(library):
    for count, size, claims in ((300, 100, 300), (300, 10, 300), (500, 10, 100), (300, 100, 20)):
        for last in ([b"XAUTOCLAIM", b"x", b"g", b"d", b"0", b"0", b"COUNT", b"%d" % claims],
                     [b"XREADGROUP", b"GROUP", b"g", b"n" * 30, b"COUNT", b"1000", b"STREAMS", b"x", b">"]):
            local = Local(library, 1 << 16, 1 << 16, 1)
            local.ask(encode([b"XGROUP", b"CREATE", b"x", b"g", b"0", b"MKSTREAM"]))
            for i in range(count):
                local.ask(encode([b"XADD", b"x", b"%d-0" % (i + 1), b"f", b"%d" % i + b"v" * size]))
            read = [b"XREADGROUP", b"GROUP", b"g", b"c", b"COUNT", b"%d" % claims, b"STREAMS", b"x", b">"]
            for args in (read, last):
                local.table[0] += 100
                reply = local.ask(encode(args))
                local.right()
            assert local.ask(encode([b"EXISTS", b"x"])) == b":1\r\n" or reply.startswith(b"-NOGROUP"), reply[:80]


def whole(library):
    source, target = Local(library, 1 << 16, 1 << 22), Local(library, 1 << 16, 1 << 18, 1)
    source.first = target.first = 1 << 24
    met = [0, 0]
    for count in (3, 200, 1000, 3000):
        names = [b"%d" % i + b"v" * (i % 40) for i in range(count)]
        calls = [[b"SADD", b"s", *names], [b"RPUSH", b"l", *names]]
        calls += [[b"HSET", b"h", *(x for n in names for x in (n, b"1"))]]
        calls += [[b"ZADD", b"z", *(x for i, n in enumerate(names) for x in (b"%d" % i, n))]]
        calls += [[b"XADD", b"x", b"%d-1" % (i + 1), b"f", n] for i, n in enumerate(names)]
        source.ask(encode([b"FLUSHALL"]))
        for args in calls:
            assert not source.ask(encode(args)).startswith(b"-"), args[:2]
        for name in (b"s", b"l", b"h", b"z", b"x"):
            payload = parsed(source.ask(encode([b"DUMP", name])))[1]
            for turn in range(6):
                fill = [b"RPUSH", b"f%d" % turn, *[b"w" * 90] * (turn * 100 + 1)]
                assert not target.ask(encode(fill)).startswith(b"-")
                if turn % 2:
                    target.ask(encode([b"DEL", b"k"]))
                reply = target.ask(encode([b"RESTORE", b"k", b"0", payload, b"REPLACE"]))
                assert reply == b"+OK\r\n" or reply.startswith(b"-OOM"), reply[:60]
                met[reply[:1] == b"-"] += 1
                if reply[:1] == b"+":
                    assert target.value(b"k") == source.value(name), (name, count, turn)
                target.right()
    assert met[0] > 60, met


def gathered(library):
    many = [b"s%d" % i for i in range(60)]
    for add, last in (([b"SADD"], [b"SUNIONSTORE", b"dst", *many]), ([b"ZADD", b"1"], [b"ZUNIONSTORE", b"dst", b"60", *many])):
        for strings in range(960, 990):
            local, mirror = Local(library, 1 << 16, 1 << 17, 1), Local(library, 1 << 22, 1 << 22)
            mirror.table[0] = 0
            calls = [[add[0], name, *add[1:], b"m" + name] for name in many]
            calls += [[b"SET", b"p%d" % i, b"w" * 20] for i in range(strings)] + [[b"SET", b"q", b"w" * 90], last]
            for args in calls:
                local.table[12] = int(args is last)
                local.ask(encode(args))
                for entry in local.entries():
                    mirror.repeat(entry)
            assert local.value(b"dst") == mirror.value(b"dst") and not local.table[26], (last[0], strings)


def taken(library):
    forms = {
        b"list": ([b"LPOP", b"k"], [b"RPOP", b"k"], [b"LMPOP", b"1", b"k", b"LEFT", b"COUNT"],
                  [b"LMPOP", b"1", b"k", b"RIGHT", b"COUNT"]),
        b"zset": ([b"ZPOPMIN", b"k"], [b"ZPOPMAX", b"k"], [b"ZMPOP", b"1", b"k", b"MIN", b"COUNT"],
                  [b"ZMPOP", b"1", b"k", b"MAX", b"COUNT"]),
    }
    for kind, calls in forms.items():
        for size in (1, 5, 60, 3000):
            values = [b"%d-" % i + b"v" * (i % 90) for i in range(size)]
            add = [b"RPUSH", b"k", *values]
            if kind == b"zset":
                add = [b"ZADD", b"k", *[x for i, v in enumerate(values) for x in (b"%d" % (i // 3), v)]]
            for call in calls:
                for count in sorted({1, 2, 9, 10, size // 2, size - 1, size, size + 7} - {0}):
                    local, mirror = Local(library, 1 << 16, 1 << 20), Local(library, 1 << 16, 1 << 20)
                    for args in (add, [*call, b"%d" % count]):
                        said = local.ask(encode(args))
                        assert not said.startswith(b"-"), (args[:4], said[:80])
                        entries = list(local.entries())
                        answers = [mirror.repeat(entry) for entry in entries]
                    kinds = [5, 2] if count >= size else [5]
                    assert [x[0] for x in entries] == kinds, (call, size, count)
                    assert len(entries[0][2]) < 80 and max(map(len, answers)) < 16, (call, size, count)
                    assert local.value(b"k") == mirror.value(b"k"), (call, size, count)
                    left = local.ask(encode([b"LLEN" if kind == b"list" else b"ZCARD", b"k"]))
                    assert left == b":%d\r\n" % max(size - count, 0), (call, size, count, left)
                    mirror.right()
        local.ask(encode(add))
        for call in calls[:2]:
            local.ask(encode([*call, b"0"]))
            assert not list(local.entries()), call


def aged(library):
    local = Local(library, 1 << 22, 1 << 21)
    def ask(line):
        return local.ask(encode(line.split()))
    def tracked():
        found = parsed(ask(b"XINFO STREAM x"))
        names = [x[1] for x in found[::2]]
        return [found[2 * names.index(x) + 1] for x in (b"pids-tracked", b"iids-tracked", b"iids-added", b"iids-duplicates")]
    ask(b"XADD x 1-1 a 1")
    ask(b"XCFGSET x IDMP-DURATION 2")
    first = ask(b"XADD x IDMP p a * a 1")
    local.table[0] += 1500
    second = ask(b"XADD x IDMP p b * a 1")
    ask(b"XADD x IDMP q b * a 1")
    local.table[0] += 500
    assert ask(b"XADD x IDMP p a * a 1") == first != second
    assert tracked() == [b":2", b":3", b":3", b":1"]
    local.table[0] += 1
    assert ask(b"XADD x IDMP p a * a 2") not in (first, second)
    assert ask(b"XADD x IDMP p b * a 1") == second
    local.table[0] += 1500
    assert tracked() == [b":1", b":1", b":4", b":2"]
    local.table[0] += 1000
    assert tracked() == [b":0", b":0", b":4", b":2"]
    local.right()


def leveled(args, a, mine, other):
    b = other(args)
    assert args[0] != b"XADD" or a == b, (args, a, b)
    assert not (isinstance(b, bytes) and b.startswith(b"-")), (args, a, b)
    sizes = [int(ask([b"XLEN", args[1]])[1:]) for ask in (mine, other)]
    how = args.index(b"~") - 1
    if args[how].upper() == b"MAXLEN":
        assert min(sizes) >= min(int(args[how + 2]), max(sizes)), (args, sizes)
    for ask in (mine, other):
        ask([b"XTRIM", args[1], b"MAXLEN", b"%d" % min(sizes)])


def main():
    options = argparse.ArgumentParser()
    options.add_argument("library")
    options.add_argument("--turns", type=int, default=20000)
    options.add_argument("--seed", type=int, default=1)
    options.add_argument("--harsh", action="store_true")
    options.add_argument("--kinds", default="request,request_set,request_list,request_sorted,request_mix,request_name,request_stream,request_group,request_time,request_once")
    options = options.parse_args()
    options.kinds = [globals()[name] for name in options.kinds.split(",")]
    if options.harsh:
        rng = random.Random(options.seed)
        for spread in (1, 3, 1, 3, 20):
            stress(options.library, rng, options.turns // 5, 1, 1 << 18, 1 << 18, spread)
        whole(options.library)
        gathered(options.library)
        return
    moved(options.library)
    reused(options.library)
    ordered(Path(__file__).resolve().parents[1] / "examples")
    evicted(options.library)
    whole(options.library)
    gathered(options.library)
    aged(options.library)
    taken(options.library)
    rng = random.Random(options.seed)
    for evict, store, pool in ((0, 1 << 20, 1 << 17), (1, 1 << 20, 1 << 17), (1, 1 << 16, 1 << 20), (0, 1 << 16, 1 << 17)):
        stress(options.library, rng, options.turns // 2, evict, store, pool)
    folder = tempfile.mkdtemp()
    with socket.socket() as probe:
        probe.bind(("127.0.0.1", 0))
        port = probe.getsockname()[1]
    redis = Server(["redis-server", "--port", str(port), "--save", "", "--appendonly", "no", "--dir", folder], port)
    try:
        local = Local(options.library, 1 << 22, 1 << 24)
        sock = redis.connect()
        replies = Replies(sock)

        def other(args):
            sock.sendall(encode(args))
            return replies.read()

        def mine(args):
            return parsed(local.ask(encode(args)))

        other([b"FLUSHALL"])
        local.table[0] = int(time.time() * 1000)
        for turn in range(options.turns):
            args = rng.choice(options.kinds)(rng)
            local.table[0] += 1
            if args[0] == b"XADD" and args[1][:1] in b"int" and b"NOMKSTREAM" not in args:
                first = [b"XADD", args[1], b"9999999999999-0", b"a", b"1"]
                assert mine(first) == other(first)
            a = mine(args)
            if b"~" in args and a is not None and not (isinstance(a, bytes) and a.startswith(b"-")):
                leveled(args, a, mine, other)
                continue
            if args[0] == b"SPOP" and not isinstance(a, bytes) and a is not None:
                assert popped(args, a, other), (turn, args, a)
                continue
            b = other(args)
            a, b = timeless(args, a), timeless(args, b)
            assert same(args, a, b, other), (turn, args[:6], a if a is None or isinstance(a, bytes) else a[:6],
                                             b if b is None or isinstance(b, bytes) else b[:6])
            if args[0] in (b"HSCAN", b"SSCAN", b"ZSCAN") and isinstance(a, list) and args[2] == b"0":
                x, y = (everything(ask, args[0], args[1], args[3:]) for ask in (mine, other))
                if b"NOVALUES" not in args and args[0] != b"SSCAN":
                    x, y = twos(x), twos(y)
                if args[0] == b"ZSCAN":
                    x, y = ([(m, float(v)) for m, v in w] for w in (x, y))
                assert sorted(set(x)) == sorted(set(y)), (turn, args, len(x), len(y))
            if turn % 50 == 0:
                local.right()
        local.right()
        print(options.turns, "commands, the same replies")
    finally:
        redis.close()
        shutil.rmtree(folder, ignore_errors=True)


if __name__ == "__main__":
    main()
