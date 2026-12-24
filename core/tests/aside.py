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


KEYS = [b"old", b"from", b"new"]
LASTING = 0, 1 << 32
LARGE = 12, 30, 60, 100, 150, 300, 480, 520, 700, 1500, 9000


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
                until = [b"PEXPIREAT", key, b"%d" % time]
                self.ask(encode(until if time else [b"PERSIST", key]))
            elif kind == 4:
                self.ask(encode([b"FLUSHALL"]))
            elif kind == 1:
                until = [b"PXAT", b"%d" % time] if time else []
                self.ask(encode([b"SET", key, value, *until]))
            else:
                assert kind == 5, kind
                at_load = self.store + self.room + 1052
                replay = ctypes.c_uint32.from_buffer(self.memory, at_load)
                replay.value = 1
                replies = [self.ask(x) for x in containers.requests(value)]
                replay.value = 0
                assert all(x[:1] != b"-" for x in replies), (value[:200], replies)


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
            out += [ask(b"XPENDING", key, g[1], b"-", b"+", b"9999") for g in groups]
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


def grown(rng):
    size, have, many = (
        rng.choice(x) for x in ((2, 40, 600), (0, 30, 300, 2000), (1, 2, 8, 60, 400))
    )
    if size == 600:
        have, many = min(have, 300), min(many, 60)

    def some(n, wide):
        return [b"%d" % rng.randrange(wide) + b"m" * size for _ in range(n)]

    def scored(words):
        return [y for x in words for y in (b"%d" % rng.randrange(-50, 50), x)]

    count, wide = b"%d" % many, 3 * have + 9
    old, new = some(have, wide), some(many, wide)
    kind = rng.choice((b"SADD", b"RPUSH", b"ZADD", b"ZADD"))
    sides = [rng.choice((b"LEFT", b"RIGHT")) for _ in range(2)]
    last = {
        b"SADD": (
            [b"SADD", b"old", *new],
            [b"SREM", b"old", *new],
            [b"SPOP", b"old", count],
        ),
        b"RPUSH": (
            [b"RPUSH", b"old", *new],
            [b"LPUSH", b"old", *new],
            [b"LINSERT", b"old", b"BEFORE", (old or new)[0], new[0]],
            [b"LSET", b"old", b"%d" % (have // 2), new[0]],
            [b"LMOVE", b"old", b"from", *sides],
            [b"LMOVE", b"old", b"old", *sides],
            [b"LREM", b"old", b"0", (old or new)[0]],
        ),
        b"ZADD": (
            [b"ZADD", b"old", *scored(new)],
            [b"ZADD", b"old", *scored(new)],
            [b"ZADD", b"old", rng.choice((b"XX", b"NX", b"GT")), *scored(new)],
            [b"ZINCRBY", b"old", b"7", new[0]],
            [b"ZREM", b"old", *new],
            [b"ZPOPMIN", b"old", count],
        ),
    }[kind]
    first = [[kind, b"old", *(scored(old) if kind == b"ZADD" else old)]] if old else []
    last = rng.choice(last if old else last[:1])
    return first, last


def waiting(rng):
    have = rng.choice((2, 30, 300))
    first = [
        [b"XADD", name, b"%d-1" % (x + 1), b"a", b"b" * 9]
        for name in (b"old", b"from")
        for x in range(have)
    ]
    for name in (b"old", b"from"):
        first.append([b"XGROUP", b"CREATE", name, b"g", b"0"])

    def read(peer, count, *names):
        way = [b"XREADGROUP", b"GROUP", b"g", peer, b"COUNT", b"%d" % count]
        return [*way, b"STREAMS", *names, *[b">"] * len(names)]

    for peer in (b"c", b"d"):
        first.append(read(peer, rng.choice((1, have // 3 + 1)), b"old"))
    ids = [b"%d-1" % rng.randrange(1, have + 9) for _ in range(rng.choice((1, 9, 200)))]
    if rng.random() < 0.5:
        first.append([b"XDEL", b"old", *rng.sample(ids, len(ids) // 3 + 1)])
    if rng.random() < 0.4:
        first.append([b"XGROUP", b"SETID", b"old", b"g", rng.choice(ids)])
    new = rng.choice((b"c", b"d", b"new" + b"n" * 600))
    claim = [b"XCLAIM", b"old", b"g", new, b"0", *ids]
    sweep = [b"XAUTOCLAIM", b"old", b"g", new, b"0", b"0", b"COUNT", b"%d" % have]
    late = read(new, have, b"old", b"from")
    return first, rng.choice(
        (
            claim,
            [*claim, b"FORCE"],
            [*claim, b"FORCE", b"JUSTID", b"LASTID", b"8-1"],
            sweep,
            [*sweep, b"JUSTID"],
            read(new, 1, b"old"),
            read(new, have, b"old"),
            late,
            [*late[:4], b"CLAIM", b"0", *late[4:]],
            [*late[:4], b"NOACK", *late[4:]],
            [b"XADD", b"old", b"MAXLEN", b"5", b"9999-1", b"a", b"b" * 900],
            [b"XADD", b"new", b"9999-1", b"a", b"b"],
            [b"XGROUP", b"CREATE", b"new", new, b"0", b"MKSTREAM"],
            [b"XGROUP", b"CREATECONSUMER", b"old", b"g", b"new"],
        )
    )


def scene(rng, dumps):
    few = rng.choice((1, 3, 30))
    first = [values(rng, b"old", few)]
    if rng.random() < 0.3:
        first.append([b"PEXPIREAT", b"old", b"%d" % LATER])
    form = rng.randrange(10)
    if form > 3:
        return rng.choice((fields, grown, waiting))(rng)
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


def brim(path, turns):
    rng, have, met = random.Random(9), {}, [0, 0]
    a, b = (Follower(path, 1 << 16, POOL) for _ in range(2))
    for turn in range(turns):
        size = rng.choice((3, 60, 900))
        new = [
            (b"k%d" % rng.randrange(400), b"%d" % turn + b"v" * rng.randrange(size))
            for _ in range(rng.choice((1, 2, 9, 60)))
        ]
        given = [y for x in new for y in x]
        if rng.random() < 0.2 and have:
            new = [(x, None) for x in rng.sample(sorted(have), len(have) // 4 + 1)]
            last = [b"DEL", *[x for x, _ in new]]
        elif rng.random() < 0.5:
            last = [b"MSETEX", b"%d" % len(new), *given, b"PXAT", b"%d" % LATER]
        else:
            last = [b"MSET", *given]
        reply = a.ask(encode(last))
        b.follow(log_of(a))
        full = reply[:4] == b"-OOM"
        assert full or reply[:1] != b"-", reply[:60]
        met[full] += 1
        if not full:
            have.update(new)
            have = {x: y for x, y in have.items() if y is not None}
        names = sorted(have)
        for side in (a, b):
            assert side.ask(encode([b"DBSIZE"])) == b":%d\r\n" % len(names), turn
            if names:
                got = parsed(side.ask(encode([b"MGET", *names])))
                assert got == [have[x] for x in names], (turn, last[0], full)
    assert min(met) > turns // 20, met
    print(f"{met[1]} refused MSET changed no value, {met[0]} commands changed all")


def refuse(path, first, last, fault, kinds):
    a, b = (Follower(path, STORE, POOL) for _ in range(2))
    for args in first:
        reply = a.ask(encode(args))
        assert reply[:1] != b"-", (args[:3], reply)
        b.follow(log_of(a))
    before = shown(a, KEYS)
    count = ctypes.c_uint64.from_buffer(a.memory, a.whole - 8)
    count.value = fault
    reply = a.ask(encode(last))
    left, count.value = count.value, 0
    told = [x[:20] for x in last[:9]], len(last), fault, reply[:60]
    a.right()
    b.follow(log_of(a))
    after = shown(a, KEYS)
    assert after == shown(b, KEYS), (told, "the log says something else")
    if reply[:4] == b"-OOM":
        kinds[last[0]] = kinds.get(last[0], 0) + 1
        assert after == before, (told, before, after)
    else:
        assert reply[:1] != b"-", told
    return left


def main():
    path, turns = sys.argv[1], int(sys.argv[2])
    rng = random.Random(5)
    source = Follower(path, STORE, POOL)
    dumps = []
    for k in range(40):
        source.ask(encode(values(rng, b"d%d" % k, rng.choice((1, 3, 30, 300)))))
        dumps.append(parsed(source.ask(encode([b"DUMP", b"d%d" % k]))) or dumps[0])
    kinds = {}
    for turn in range(turns):
        first, last = scene(rng, dumps)
        form, number = LASTING[turn % 2], 1
        while refuse(path, first, last, form + number, kinds) <= form:
            number += 1
        for size in LARGE:
            refuse(path, first, last, (2 << 32) + size, kinds)
    refused = sum(kinds.values())
    print(f"{refused} refused commands left the old value and the right log: {kinds}")
    brim(path, 6 * turns)


if __name__ == "__main__":
    main()
