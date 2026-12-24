import argparse
import collections
import random
import re
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import dump
import geo
import hyper
import sorting
from cache import Replies, Server, encode, unused

PLAIN = b"return redis.call(unpack(ARGV))"
CAUGHT = b"local r = redis.pcall(unpack(ARGV)) if type(r) == 'table' and r.err then return {'caught', r.err} end return {'fine', r}"
TWICE = b"redis.call('set', 'mark', #ARGV) redis.call(unpack(ARGV)) return redis.call('get', 'mark')"
KEPT = b"redis.call('incr', 'steps') local ok, r = pcall(redis.call, unpack(ARGV)) redis.call('incr', 'steps') if ok then return r end return 'failed'"
PLACE = re.compile(rb" script: [0-9a-f]{40}, on @user_script:\d+\.")
READ = {**dump.READ, b"stream": [b"XREVRANGE", b"+", b"-", b"COUNT", b"20"]}


def conditional(rng):
    key, value = rng.choice([b"dig", b"none", b"l1"]), rng.randbytes(rng.choice([0, 3, 17, 200]))
    mark = rng.choice([b"0" * 16, b"x", b"%016x" % rng.getrandbits(64)])
    return rng.choice([
        [b"SET", key, value], [b"DIGEST", key], [b"SET", key, value, rng.choice([b"IFDEQ", b"IFDNE"]), mark],
        [b"DELEX", key, *rng.choice([[], [b"IFDEQ", mark], [b"IFDNE", mark], [b"IFEQ", value], [b"foo", b"x"]])],
    ])


def commands(rng, centre):
    pick = rng.random()
    if pick < 0.45:
        yield rng.choice([sorting.bitfield, sorting.common, sorting.sort, sorting.change, sorting.change])(rng)
    elif pick < 0.55:
        yield conditional(rng)
    elif pick < 0.75:
        for args in hyper.commands(rng, rng.choice([100, 5000])):
            if len(args) < 200:
                yield list(args)
    elif pick < 0.95:
        yield geo.command(rng, centre)
    else:
        yield from dump.value(rng, b"moved", False)
        yield None


def loose(args):
    name = args[0]
    return name.startswith(b"GEO") or name.startswith(b"SORT") and (sorting.unordered(args) or b"ALPHA" in map(bytes.upper, args))


def alike(args, a, b):
    if a == b:
        return True
    if type(a) is bytes and type(b) is bytes and a[:1] == b[:1] == b"-":
        return PLACE.sub(b"", a) == PLACE.sub(b"", b)
    return loose(args) and (geo.close(a, b) or type(a) is type(b) is list and len(a) == len(b))


def main():
    parser = argparse.ArgumentParser(description="Compare commands inside scripts with redis-server")
    parser.add_argument("server")
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--count", type=int, default=4000, help="commands to compare at least")
    parser.add_argument("--seconds", type=float, default=0, help="go on for at least this time")
    options = parser.parse_args()
    rng, port, other = random.Random(options.seed), unused(), unused()
    ours = Server([options.server, "--port", str(port), "--memory", "0"], port)
    theirs = Server(["redis-server", "--port", str(other), "--save", "", "--appendonly", "no"], other)
    try:
        socks = [ours.connect(), theirs.connect()]
        replies = [Replies(s) for s in socks]

        def ask(*args):
            for s in socks:
                s.settimeout(30)
                s.sendall(encode(args))
            return [r.read() for r in replies]

        def same(*args):
            a, b = ask(*args)
            assert alike(args, a, b), f"{str(a)[:400]} instead of {str(b)[:400]} for {str(args)[:400]} (seed {options.seed}, after {count})"
            return b

        count, good, centre = 0, collections.Counter(), (10, 40, 5)
        until = time.monotonic() + options.seconds
        while count < options.count or time.monotonic() < until:
            for args in commands(rng, centre):
                if args is None:
                    data = ask(b"DUMP", b"moved")[1]
                    if type(data) is not tuple:
                        continue
                    same(b"DEL", b"copy")
                    args = [b"RESTORE", b"copy", rng.choice([b"0", b"-1", b"99999"]), data[1][: rng.choice([None, None, None, -1])], *[b"REPLACE"] * rng.randrange(2)]
                if geo.tiny(args) or args[0] == b"SETRANGE" or args[0] == b"SET" and args[2][:4] == b"HYLL" and args[2][-1:] == b"@":
                    continue
                text = rng.choice([PLAIN, PLAIN, CAUGHT, TWICE, KEPT])
                a, b = ask(b"EVAL", text, b"0", *args)
                fine = alike(args, a, b)
                if not fine and type(a) is type(b) is list and len(a) == len(b) == 2:
                    fine = a[0] == b[0] and alike(args, a[1], b[1])
                assert fine, f"{str(a)[:500]} instead of {str(b)[:500]} for {text[:30]} {str(args)[:500]} (seed {options.seed}, after {count})"
                good[args[0]] += type(b) is not bytes or b[:1] != b"-"
                count += 1
                key = b"copy" if args[0] == b"RESTORE" else args[1] if len(args) > 1 else b"mark"
                kind = same(b"TYPE", key)[1:]
                if kind in READ:
                    x, y = ask(READ[kind][0], key, *READ[kind][1:])
                    if kind == b"zset":
                        x, y = ([(m[1], float(v[1])) for m, v in zip(z[::2], z[1::2])] for z in (x, y))
                    if kind in (b"set", b"hash"):
                        x, y = sorted(map(repr, x)), sorted(map(repr, y))
                    if x != y and loose(args):
                        ask(b"DEL", key)
                    else:
                        assert x == y, f"{key}: {dump.parted(x, y)} after {str(args)[:300]} (seed {options.seed}, after {count})"
                if loose(args):
                    ask(b"DEL", b"out", b"out2")
        same(b"GET", b"steps")
        needed = b"SORT BITFIELD LCS SET DIGEST DELEX PFADD PFCOUNT PFMERGE PFDEBUG GEOADD GEOSEARCH GEODIST RESTORE".split()
        assert min(good[x] for x in needed) > 0, good
        print(f"{count} commands inside scripts agree")
    finally:
        ours.close()
        theirs.close()


if __name__ == "__main__":
    main()
