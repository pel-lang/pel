import argparse
import random
import sys
import tempfile
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from cache import Replies, Server, encode, unused

READ = {b"string": [b"GET"], b"list": [b"LRANGE", b"0", b"-1"], b"set": [b"SMEMBERS"], b"hash": [b"HGETALL"],
        b"zset": [b"ZRANGE", b"0", b"-1", b"WITHSCORES"], b"stream": [b"XRANGE", b"-", b"+"], b"none": [b"TTL"]}


def text(rng):
    pick = rng.random()
    if pick < 0.4:
        return b"%d" % rng.choice([0, -1, 7, 127, 128, -128, -129, 4095, 4096, -4097, 32767, 32768, 2**23, -(2**31), 2**31, 2**63 - 1, -(2**63),
                                   rng.randrange(-(2**62), 2**62), rng.randrange(1000)])
    if pick < 0.5:
        return rng.choice([b"", b"00", b"+1", b"-0", b" 1", b"\0\r\n", b"1.50"])
    if pick < 0.8:
        return rng.randbytes(rng.choice([1, 5, 19, 20, 21, 63, 64, 65, 200]))
    if pick < 0.97:
        return rng.choice([b"a", b"ab", b"some words ", rng.randbytes(9)]) * rng.choice([3, 30, 90, 500])
    return rng.randbytes(rng.choice([4095, 4096, 16383, 16384, 70000]))


def score(rng):
    return rng.choice([b"1", b"-2.5", b"inf", b"-inf", b"1e300", b"5e-324", b"0.1", b"%d" % rng.randrange(10**9), repr(rng.random()).encode()])


def stream(rng, key, once=True):
    ms, seq = rng.choice([(0, 0), (0, 5), (1700000000000, 0), (2**62 - 3, 9), (2**63 + 5, 2**64 - 9), (3, 2**64 - 4)])
    names = [[text(rng)[:300] for _ in range(rng.choice([1, 1, 2, 5, 40]))] for _ in range(rng.choice([1, 2, 3, 20]))]
    out, ids = [], []
    for _ in range(rng.choice([0, 1, 1, 3, 99, 100, 101, 250, 700])):
        if rng.random() < 0.4 and seq < 2**64 - 1:
            seq += rng.choice([1, 1, 1, min(300, 2**64 - 1 - seq)])
        else:
            ms, seq = ms + rng.choice([1, 1, 5, 200, 5000, 2**33]), rng.choice([0, 0, 1, 2**40])
        ids.append(b"%d-%d" % (ms, seq))
        row = rng.choice(names) if rng.random() < 0.95 else [text(rng)]
        long = rng.random() < 0.05
        out.append([b"XADD", key, ids[-1], *sum(([x, text(rng) if long else b"%d" % rng.randrange(-200, 90000)] for x in row), [])])
    if not ids:
        out.append([b"XGROUP", b"CREATE", key, b"first", b"$", b"MKSTREAM"])
    for name in {text(rng) or b"g" for _ in range(rng.choice([0, 0, 1, 2, 4]))}:
        out.append([b"XGROUP", b"CREATE", key, name, rng.choice([b"0", b"$", *ids[:3], *ids[-2:]])])
        if rng.random() < 0.3:
            out[-1] += [b"ENTRIESREAD", rng.choice([b"-1", b"%d" % rng.randrange(len(ids) + 1)])]
        for peer in {text(rng) or b"c" for _ in range(rng.choice([0, 1, 2, 5]))}:
            if rng.random() < 0.3:
                out.append([b"XGROUP", b"CREATECONSUMER", key, name, peer])
            else:
                out.append([b"XREADGROUP", b"GROUP", name, peer, b"COUNT", rng.choice([b"1", b"7", b"300"]), b"STREAMS", key, b">"])
            if ids and rng.random() < 0.5:
                out.append([b"XACK", key, name, *rng.choices(ids, k=5)])
            if ids and rng.random() < 0.5:
                out.append([b"XCLAIM", key, name, peer, b"0", *rng.choices(ids, k=3), b"TIME", b"%d" % rng.randrange(1, 10**12),
                            b"RETRYCOUNT", b"%d" % rng.choice([0, 5, 100, 70000]), *rng.choice([[], [b"FORCE"]])])
    if ids and rng.random() < 0.5:
        out.append([b"XDEL", key, *rng.choices(ids, k=rng.choice([1, 9, 200]))])
    if ids and rng.random() < 0.2:
        out.append([b"XTRIM", key, b"MAXLEN", rng.choice([b"0", b"1", b"100"])])
    if once and ms < 2**62 and rng.random() < 0.4:
        if rng.random() < 0.5:
            out.append([b"XCFGSET", key, b"IDMP-DURATION", rng.choice([b"900", b"86400"]), b"IDMP-MAXSIZE", rng.choice([b"1", b"30", b"10000"])])
        for _ in range(rng.choice([0, 1, 50])):
            name = rng.choice([[b"IDMP", rng.choice([b"p", b"q" * 70]), b"%d" % rng.randrange(40)], [b"IDMPAUTO", b"p"]])
            out.append([b"XADD", key, *name, b"*", b"a", b"%d" % rng.randrange(40)])
    return out


def rows(x):
    return {x[i][1]: x[i + 1] for i in range(0, len(x), 2)}


def size(n):
    return bytes([n]) if n < 64 else b"\x81" + n.to_bytes(8, "big")


def packed(items):
    out = bytearray()
    for x in items:
        one = bytes([x]) if type(x) is int else bytes([128 + len(x)]) + x
        out += one + bytes([len(one)])
    return (7 + len(out)).to_bytes(4, "little") + len(items).to_bytes(2, "little") + bytes(out) + b"\xff"


def older(rng, kind):
    ids = sorted({(rng.randrange(1, 9), rng.randrange(9)) for _ in range(rng.choice([1, 4, 12]))})
    (ms, seq), last = ids[0], (rng.randrange(9, 12), rng.randrange(5))
    ids = sorted({(i, max(j, seq)) for i, j in ids})
    names = [b"a", b"bcd"]
    items = [len(ids), 0, 2, *names, 0]
    for i, j in ids:
        if rng.random() < 0.3:
            items += [0, i - ms, j - seq, 1, b"own", rng.randrange(128), 5]
        else:
            items += [2, i - ms, j - seq, rng.randrange(128), rng.randbytes(9), 5]
    whole = packed(items)
    out = bytes([kind, 1, 16]) + ms.to_bytes(8, "big") + seq.to_bytes(8, "big") + size(len(whole)) + whole
    out += size(len(ids)) + size(last[0]) + size(last[1])
    if kind > 15:
        out += size(ms) + size(seq) + size(0) + size(0) + size(len(ids) + rng.randrange(3))
    groups = [b"g%d" % i for i in range(rng.randrange(4))]
    out += size(len(groups))
    for name in groups:
        at = rng.choice([(0, 0), (ms, seq), last, ids[-1]])
        held = sorted(rng.sample(ids, rng.randrange(len(ids) + 1)))
        raw = [i.to_bytes(8, "big") + j.to_bytes(8, "big") for i, j in held]
        out += size(len(name)) + name + size(at[0]) + size(at[1]) + (size(rng.randrange(20)) if kind > 15 else b"")
        out += size(len(raw)) + b"".join(x + rng.randrange(10**12).to_bytes(8, "little") + size(rng.randrange(50)) for x in raw)
        cut = rng.randrange(len(raw) + 1)
        out += size(2)
        for peer, mine in ((b"one", raw[:cut]), (b"two", raw[cut:])):
            out += size(3) + peer + rng.randrange(10**12).to_bytes(8, "little") + size(len(mine)) + b"".join(mine)
    return out + b"\x09\0" + bytes(8)


def details(ask, key, times):
    whole = rows(ask(b"XINFO", b"STREAM", key, b"FULL", b"COUNT", b"0"))
    out = [ask(b"XRANGE", key, b"-", b"+"), [whole[x] for x in (b"length", b"last-generated-id", b"max-deleted-entry-id", b"entries-added",
                                                              b"recorded-first-entry-id", b"idmp-duration",
                                                              b"idmp-maxsize", b"pids-tracked", b"iids-tracked", b"iids-added", b"iids-duplicates")]]
    for group in map(rows, whole[b"groups"]):
        out.append([group[x] for x in (b"name", b"last-delivered-id", b"entries-read", b"lag", b"pel-count", b"pending")])
        for peer in map(rows, group[b"consumers"]):
            out.append([peer[x] for x in (b"name", b"pel-count", b"pending", b"seen-time", b"active-time")[: 5 if times else 3]])
    return out


def parted(a, b):
    way, around = [], None
    while type(a) is type(b) is list:
        if len(a) != len(b):
            return f"{len(a)} instead of {len(b)} parts: {str(a)[:200]} instead of {str(b)[:200]}"
        way.append(next(i for i, (x, y) in enumerate(zip(a, b)) if x != y))
        around, a, b = b, a[way[-1]], b[way[-1]]
    return f"at {way} of {str(around)[:300]}: {str(a)[:200]} instead of {str(b)[:200]}"


def value(rng, key, once=True):
    kind = rng.choice([b"SET", b"RPUSH", b"SADD", b"HSET", b"ZADD", b"XADD", b"XADD"])
    if kind == b"XADD":
        return stream(rng, key, once)
    if kind == b"SET":
        return [[kind, key, text(rng) * rng.choice([1, 1, 1, 40])]]
    count = rng.choice([1, 2, 5, 100, 127, 128, 129, 600, 2000])
    if kind == b"SADD" and rng.random() < 0.5:
        width = rng.choice([100, 40000, 2**40])
        parts = [[b"%d" % rng.randrange(-width, width)] for _ in range(count)]
    elif kind == b"HSET":
        parts = [[text(rng), text(rng)] for _ in range(count)]
    elif kind == b"ZADD":
        parts = [[score(rng), text(rng)] for _ in range(count)]
    else:
        parts = [[text(rng)] for _ in range(count)]
    return [[kind, key, *sum(parts[i : i + 200], [])] for i in range(0, count, 200)]


def main():
    parser = argparse.ArgumentParser(description="Move values between this server and redis-server with DUMP and RESTORE")
    parser.add_argument("server")
    parser.add_argument("--count", type=int, default=60, help="values to compare at least")
    parser.add_argument("--seconds", type=float, default=0, help="go on for at least this time")
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--log", action="store_true", help="restart the server at the end")
    options = parser.parse_args()
    rng, port, other = random.Random(options.seed), unused(), unused()
    folder = tempfile.TemporaryDirectory()
    command = [options.server, "--port", str(port), "--memory", "256"]
    if options.log:
        command += ["--log", folder.name + "/log"]
    ours = Server(command, port)
    theirs = Server(["redis-server", "--port", str(other), "--save", "", "--appendonly", "no"], other)
    try:
        socks = [ours.connect(), theirs.connect()]
        replies = [Replies(s) for s in socks]

        def ask(which, *args):
            socks[which].settimeout(20)
            socks[which].sendall(encode(args))
            return replies[which].read()

        def both(*args):
            a, b = ask(0, *args), ask(1, *args)
            assert a == b, ([x[:80] for x in args], str(a)[:300], str(b)[:300], options.seed)
            return b

        def content(which, key, kind, times=True):
            if kind == b"stream":
                return details(lambda *args: ask(which, *args), key, times)
            name, *rest = READ[kind]
            got = ask(which, name, key, *rest)
            if kind == b"set":
                return sorted(x[1] for x in got)
            if kind == b"hash":
                names = [x[1] for x in got[::2]]
                times = ask(which, b"HPEXPIRETIME", key, b"FIELDS", b"%d" % len(names), *names)
                return sorted(zip(names, (x[1] for x in got[1::2]), times, strict=True))
            if kind == b"zset":
                return [(x[1], float(y[1])) for x, y in zip(got[::2], got[1::2])]
            return got

        moved, end = 0, time.monotonic() + options.seconds
        while moved < options.count or time.monotonic() < end:
            for which in (0, 1):
                ask(which, b"FLUSHALL")
            maker = rng.randrange(2)
            for args in value(rng, b"from"):
                reply = ask(maker, *args)
                assert not str(reply).startswith("b'-"), (args[:4], reply)
            kind = ask(maker, b"TYPE", b"from")[1:]
            if kind == b"hash" and rng.random() < 0.6:
                names = [x[1] for x in ask(maker, b"HKEYS", b"from")][: rng.choice([1, 3, 5000])]
                for name in names:
                    when = b"%d" % (int(time.time() * 1000) + rng.randrange(10**6, 10**9))
                    ask(maker, b"HPEXPIREAT", b"from", when, b"FIELDS", b"1", name)
            _, data = ask(maker, b"DUMP", b"from")
            wanted = content(maker, b"from", kind)
            late = rng.choice([b"0", b"0", b"100000"])
            for which in (0, 1):
                reply = ask(which, b"RESTORE", b"to", late, data)
                assert reply == b"+OK", (which, kind, len(wanted), len(data), reply, options.seed, moved)
                got = content(which, b"to", kind)
                assert got == wanted, (which, kind, parted(got, wanted), options.seed, moved)
                assert (int(ask(which, b"PTTL", b"to")[1:]) > 90000) == (late != b"0")
            both(b"RESTORE", b"to", b"0", data)
            broken = bytearray(data)
            broken[rng.randrange(len(data))] ^= 1 << rng.randrange(8)
            both(b"RESTORE", b"new", b"0", bytes(broken))
            both(b"RESTORE", b"new", b"0", data[: rng.randrange(len(data))])
            many = rng.randrange(4)
            extra = [rng.choice([b"replace", b"ABSTTL", b"IDLETIME", b"FREQ", b"5", b"-1", b"300", b"x"]) for _ in range(many)]
            when = rng.choice([b"0", b"-1", b"x", b"1", b"50000", b"99999999999999"])
            both(b"RESTORE", rng.choice([b"to", b"new"]), when, data, *extra)
            time.sleep(0.002)
            for key in (b"to", b"new"):
                kind = both(b"TYPE", key)[1:]
                a, b = content(0, key, kind), content(1, key, kind)
                assert a == b, (key, when, extra, parted(a, b))
            both(b"DUMP", b"none")
            data = older(rng, rng.choice([15, 19]))
            assert both(b"RESTORE", b"old", b"0", data, b"REPLACE") == b"+OK", data
            a, b = content(0, b"old", b"stream"), content(1, b"old", b"stream")
            assert a == b, (parted(a, b), data, options.seed, moved)
            moved += 1
        for word in ([b"FLUSHALL"], [b"DEL", b"big"]) if options.log else ():
            whole = encode([b"RPUSH", b"big", *[b"y" * 1000000] * 90])
            socks[0].settimeout(120)
            socks[0].sendall(whole * 3 + encode(word) + encode([b"SET", b"small", b"x"]))
            got = [replies[0].read() for _ in range(5)]
            assert got[2:] == [b":270", got[3], b"+OK"] and got[3] in (b"+OK", b":1"), (word, got)
            ask(0, b"FLUSHALL")
        for which in (0, 1):
            ask(which, b"FLUSHALL")
        kept = {}
        for i in range(40):
            for args in value(rng, b"from"):
                ask(1, *args)
            key = b"kept%d" % rng.randrange(30)
            kept[key] = ask(1, b"TYPE", b"from")[1:]
            assert both(b"RESTORE", key, rng.choice([b"0", b"1000000"]), ask(1, b"DUMP", b"from")[1], b"REPLACE") == b"+OK"
            ask(1, b"DEL", b"from")
        both(b"DUMP")
        both(b"RESTORE", b"to", b"0")
        if options.log:
            ours.close()
            ours = Server(command, port)
            socks[0] = ours.connect()
            replies[0] = Replies(socks[0])
        both(b"DBSIZE")
        for key, kind in kept.items():
            a, b = content(0, key, kind, not options.log), content(1, key, kind, not options.log)
            assert a == b, (key, kind, options.seed, parted(a, b))
            assert (ask(0, b"PTTL", key) == b":-1") == (ask(1, b"PTTL", key) == b":-1"), key
        print(f"{moved} values moved between both servers")
    finally:
        ours.close()
        theirs.close()
        folder.cleanup()


if __name__ == "__main__":
    main()
