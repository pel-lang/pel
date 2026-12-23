import argparse
import random
import sys
import tempfile
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from cache import Replies, Server, encode, unused

READ = {b"string": [b"GET"], b"list": [b"LRANGE", b"0", b"-1"], b"set": [b"SMEMBERS"], b"hash": [b"HGETALL"],
        b"zset": [b"ZRANGE", b"0", b"-1", b"WITHSCORES"], b"none": [b"TTL"]}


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


def value(rng, key):
    kind = rng.choice([b"SET", b"RPUSH", b"SADD", b"HSET", b"ZADD"])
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
    parser.add_argument("--seconds", type=float, default=3)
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

        def content(which, key, kind):
            name, *rest = READ[kind]
            got = ask(which, name, key, *rest)
            if kind == b"set":
                return sorted(x[1] for x in got)
            if kind == b"hash":
                return sorted((got[i][1], got[i + 1][1]) for i in range(0, len(got), 2))
            if kind == b"zset":
                return [(x[1], float(y[1])) for x, y in zip(got[::2], got[1::2])]
            return got

        moved, end = 0, time.monotonic() + options.seconds
        while time.monotonic() < end:
            for which in (0, 1):
                ask(which, b"FLUSHALL")
            maker = rng.randrange(2)
            for args in value(rng, b"from"):
                reply = ask(maker, *args)
                assert not str(reply).startswith("b'-"), (args[:4], reply)
            kind = ask(maker, b"TYPE", b"from")[1:]
            _, data = ask(maker, b"DUMP", b"from")
            wanted = content(maker, b"from", kind)
            late = rng.choice([b"0", b"0", b"100000"])
            for which in (0, 1):
                reply = ask(which, b"RESTORE", b"to", late, data)
                assert reply == b"+OK", (which, kind, len(wanted), len(data), reply, options.seed, moved)
                got = content(which, b"to", kind)
                assert got == wanted, (which, kind, str(got)[:300], str(wanted)[:300], options.seed, moved)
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
                assert content(0, key, kind) == content(1, key, kind), (key, when, extra)
            both(b"DUMP", b"none")
            moved += 1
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
        assert moved > 5, moved
        if options.log:
            ours.close()
            ours = Server(command, port)
            socks[0] = ours.connect()
            replies[0] = Replies(socks[0])
        both(b"DBSIZE")
        for key, kind in kept.items():
            assert content(0, key, kind) == content(1, key, kind), (key, kind, options.seed)
            assert (ask(0, b"PTTL", key) == b":-1") == (ask(1, b"PTTL", key) == b":-1"), key
        print(f"{moved} values moved between both servers")
    finally:
        ours.close()
        theirs.close()
        folder.cleanup()


if __name__ == "__main__":
    main()
