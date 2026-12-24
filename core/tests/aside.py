import ctypes
import random
import struct
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
import containers
from containers import Local, encode

STORE, POOL, LATER = 1 << 20, 1 << 21, 10**12


def parsed(data):
    def bare(value):
        if isinstance(value, tuple):
            return value[1]
        return [bare(x) for x in value] if isinstance(value, list) else value

    return bare(containers.parsed(data))


class Follower(Local):
    def ask(self, request):
        ctypes.c_uint64.from_buffer(self.memory, self.store).value = 0
        given = (self.table, self.cells, self.memory, self.whole, request, len(request))
        found = self.call(self.lib.serve_more, *given, self.reply, len(self.reply))
        assert found.size and found.used == len(request), request[:80]
        return ctypes.string_at(self.reply, found.size)

    def follow(self, log):
        at = 0
        while at < len(log):
            kind, k, v, time = struct.unpack_from("<BIIQ", log, at)
            key, value = (
                log[at + 17 : at + 17 + k],
                log[at + 17 + k : at + 17 + k + v],
            )
            at += 17 + k + v
            if kind == 2:
                self.ask(encode([b"DEL", key]))
            elif kind == 3:
                self.ask(encode([b"PEXPIREAT", key, b"%d" % time]))
            elif kind == 1:
                until = [b"PXAT", b"%d" % time] if time else []
                self.ask(encode([b"SET", key, value, *until]))
            else:
                assert kind == 5, kind
                at_load = self.store + self.room + 1052
                replay = ctypes.c_uint32.from_buffer(self.memory, at_load)
                replay.value = 1
                reply = self.ask(value)
                replay.value = 0
                assert reply[:1] != b"-", (value[:200], reply)


def log_of(local):
    size = ctypes.c_uint64.from_buffer(local.memory, local.store).value
    start = ctypes.addressof(local.memory) + local.store + 24
    return ctypes.string_at(start, size)


def shown(local, keys):
    def ask(*args):
        return parsed(local.ask(encode(list(args))))

    out = [sorted(ask(b"KEYS", b"*"))]
    for key in keys:
        kind = ask(b"TYPE", key)
        out.append((key, kind, ask(b"PEXPIRETIME", key)))
        if kind == b"+hash":
            fields = sorted(ask(b"HKEYS", key))
            out.append([(f, ask(b"HGET", key, f)) for f in fields])
            out.append(
                ask(b"HPEXPIRETIME", key, b"FIELDS", b"%d" % len(fields), *fields)
            )
        elif kind == b"+list":
            out.append(ask(b"LRANGE", key, b"0", b"-1"))
        elif kind == b"+set":
            out.append(sorted(ask(b"SMEMBERS", key)))
        elif kind == b"+zset":
            out.append(ask(b"ZRANGE", key, b"0", b"-1", b"WITHSCORES"))
        elif kind == b"+stream":
            groups = ask(b"XINFO", b"GROUPS", key)
            out.append((ask(b"XRANGE", key, b"-", b"+"), groups))
            out += [ask(b"XPENDING", key, g[1], b"-", b"+", b"99") for g in groups]
        elif kind != b"+none":
            out.append(ask(b"GET", key))
    return out


def values(rng, name, n):
    size = rng.choice((3, 40, 700))
    words = [b"%d" % rng.randrange(10**6) + b"w" * size for _ in range(n)]
    return rng.choice(
        (
            [b"RPUSH", name, *words],
            [b"SADD", name, *words],
            [b"HSET", name, *[y for x in words for y in (x[:9], x)]],
            [b"ZADD", name, *[y for x in words for y in (b"%d" % len(x), x)]],
            [b"SET", name, words[0]],
        )
    )


def fields(rng):
    size = rng.choice((4, 40, 600))
    have = [
        b"%d" % x + b"n" * rng.choice((1, size))
        for x in range(rng.choice((0, 1, 4, 30, 300)))
    ]
    pairs = [y for x in have for y in (x, b"v" * rng.randrange(size))]
    first = [[b"HSET", b"old", *pairs]] if have else []
    if have and rng.random() < 0.5:
        some = rng.sample(have, max(1, len(have) // 3))
        count = b"%d" % len(some)
        first.append(
            [b"HPEXPIREAT", b"old", b"%d" % (LATER + 9), b"FIELDS", count, *some]
        )
    names = [b"%d" % x + b"n" * rng.choice((1, size)) for x in range(400)]
    many = rng.choice((1, 2, 9, 200, 1000))
    chosen = [
        rng.choice(have or names) if rng.random() < 0.5 else rng.choice(names)
        for _ in range(many)
    ]
    count = b"%d" % many
    given = [y for x in chosen for y in (x, b"w" * rng.randrange(size + 40))]
    until = b"%d" % LATER
    return first, rng.choice(
        (
            [b"HSET", b"old", *given],
            [b"HMSET", b"old", *given],
            [b"HSETNX", b"old", *given[:2]],
            [b"HDEL", b"old", *chosen],
            [b"HSETEX", b"old", b"PXAT", until, b"FIELDS", count, *given],
            [b"HSETEX", b"old", b"KEEPTTL", b"FIELDS", count, *given],
            [b"HSETEX", b"old", b"PXAT", b"5", b"FIELDS", count, *given],
            [b"HGETDEL", b"old", b"FIELDS", count, *chosen],
            [b"HGETEX", b"old", b"PXAT", until, b"FIELDS", count, *chosen],
            [b"HGETEX", b"old", b"PERSIST", b"FIELDS", count, *chosen],
            [
                b"HPEXPIREAT",
                b"old",
                until,
                rng.choice((b"NX", b"XX", b"GT", b"LT")),
                b"FIELDS",
                count,
                *chosen,
            ],
            [
                b"HPEXPIREAT",
                b"old",
                b"5",
                rng.choice((b"NX", b"XX")),
                b"FIELDS",
                count,
                *chosen,
            ],
            [b"HPERSIST", b"old", b"FIELDS", count, *chosen],
        )
    )


def scene(rng, dumps):
    few = rng.choice((1, 3, 30))
    first = [values(rng, b"old", few)]
    if rng.random() < 0.3:
        first.append([b"PEXPIREAT", b"old", b"%d" % LATER])
    form = rng.randrange(6)
    if form > 3:
        return fields(rng)
    if form == 0:
        late = [b"%d" % LATER, rng.choice(dumps), b"REPLACE", b"ABSTTL"]
        return first, [b"RESTORE", b"old", *rng.choice((late, [b"0", *late[1:3]]))]
    if form == 1:
        words = [b"%d" % x + b"y" * rng.choice((1, 600)) for x in range(few)]
        first.append([b"RPUSH", b"from", *words])
        return first, [b"SORT", b"from", b"ALPHA", b"STORE", b"old"]
    if form == 2:
        pairs = [
            y for x in range(few) for y in (b"f%d" % x, b"g" * rng.choice((1, 600)))
        ]
        first = [[b"HSET", b"old", *pairs]] if rng.random() < 0.7 else []
        if first and rng.random() < 0.4:
            first.append(
                [b"HPEXPIREAT", b"old", b"%d" % (LATER + 9), b"FIELDS", b"1", b"f0"]
            )
        given = [b"FIELDS", b"%d" % few, *[x.replace(b"f", b"e") for x in pairs]]
        return first, [b"HSETEX", b"old", b"PXAT", b"%d" % LATER, *given]
    first = [[b"XADD", b"old", b"%d-1" % x, b"a", b"b" * 50] for x in range(1, 9)]
    first += [
        [b"XGROUP", b"CREATE", b"old", b"g", b"0"],
        [b"XREADGROUP", b"GROUP", b"g", b"c", b"COUNT", b"4", b"STREAMS", b"old", b">"],
    ]
    name = b"new" + b"n" * rng.choice((1, 600))
    return first, [b"XCLAIM", b"old", b"g", name, b"0", b"9-9", b"LASTID", b"7-1"]


def main():
    path, turns = sys.argv[1], int(sys.argv[2])
    rng = random.Random(5)
    source = Follower(path, STORE, POOL)
    dumps = []
    for k in range(40):
        source.ask(encode(values(rng, b"d%d" % k, rng.choice((1, 3, 30, 300)))))
        dumps.append(parsed(source.ask(encode([b"DUMP", b"d%d" % k]))) or dumps[0])
    refused, kinds = 0, {}
    for turn in range(turns):
        first, last = scene(rng, dumps)
        fault = 1
        while fault:
            a, b = (Follower(path, STORE, POOL) for _ in range(2))
            for args in first:
                reply = a.ask(encode(args))
                assert reply[:1] != b"-", (args[:3], reply)
                b.follow(log_of(a))
            before = shown(a, [b"old", b"from"])
            count = ctypes.c_uint64.from_buffer(a.memory, a.whole - 8)
            count.value = fault
            reply = a.ask(encode(last))
            left, count.value = count.value, 0
            b.follow(log_of(a))
            after = shown(a, [b"old", b"from"])
            told = (turn, fault, last[0], reply[:60])
            assert after == shown(b, [b"old", b"from"]), (
                told,
                "the log says something else",
            )
            if reply[:4] == b"-OOM":
                refused += 1
                kinds[last[0]] = kinds.get(last[0], 0) + 1
                assert after == before, (told, before, after)
            else:
                assert reply[:1] != b"-", told
            fault = 0 if left else fault + 1
    print(f"{refused} refused commands left the old value and the right log: {kinds}")


if __name__ == "__main__":
    main()
