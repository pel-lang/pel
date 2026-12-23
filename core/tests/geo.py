import argparse
import collections
import random
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from cache import Replies, Server, encode, unused

KEYS = [b"g1", b"g2", b"g3"]
NAMES = [b"place:%d" % i for i in range(400)]
UNITS = [b"m", b"km", b"FT", b"mi"]
OPTIONS = [b"WITHDIST", b"withcoord", b"WITHHASH", b"ASC", b"DESC"]


def place(rng, centre):
    pick = rng.random()
    if pick < 0.03:
        return rng.choice([(b"181", b"0"), (b"0", b"85.06"), (b"-1e300", b"3"), (b"inf", b"0"), (b"x", b"0"), (b"0", b"nan"), (b"-0", b"99"),
                           (b"180.0000005", b"0"), (b"1e22", b"-1e-7")])
    if pick < 0.08:
        return rng.choice([(b"180", b"85.05112878"), (b"-180", b"-85.05112878"), (b"0", b"0"), (b"-0", b"1e-9"), (b"180", b"0"), (b"-180", b"85.05112878")])
    if pick < 0.3:
        return b"%r" % rng.uniform(-180, 180), b"%r" % rng.uniform(-85.05, 85.05)
    lon = min(180, max(-180, rng.gauss(centre[0], centre[2])))
    lat = min(85.05, max(-85.05, rng.gauss(centre[1], centre[2])))
    return b"%.*f" % (rng.choice([0, 3, 6, 15]), lon), b"%.*f" % (rng.choice([0, 3, 6, 15]), lat)


def extent(rng):
    if rng.random() < 0.03:
        return rng.choice([b"-1", b"x", b"inf", b"0", b"1e-320", b"1e300", b"nan", b"-0"])
    return b"%.*f" % (rng.choice([0, 2, 7]), 10 ** rng.uniform(-1, 7.6))


def search(rng, centre):
    pick = rng.random()
    key = rng.choice(KEYS)
    options = rng.sample(OPTIONS, rng.choice([0, 1, 2, 3]))
    parts = [[x] for x in options]
    if rng.random() < 0.4:
        parts.append([b"COUNT", rng.choice([b"1", b"3", b"20", b"0", b"-1", b"x"][: rng.choice([3, 3, 3, 6])])] + [b"ANY"] * (rng.random() < 0.3))
    if rng.random() < 0.02:
        parts.append([rng.choice([b"ANY", b"STORE", b"zz", b"COUNT", b"BYBOX", b"FROMMEMBER", b"STOREDIST"])])
    if pick < 0.35:
        name = rng.choice([b"GEORADIUS", b"GEORADIUS_RO", b"GEORADIUSBYMEMBER", b"GEORADIUSBYMEMBER_RO"])
        start = place(rng, centre) if b"MEMBER" not in name else [rng.choice(NAMES)]
        if rng.random() < 0.2:
            parts = [] if rng.random() < 0.8 else parts
            parts.append([rng.choice([b"STORE", b"STOREDIST"]), b"out"])
        rng.shuffle(parts)
        return [name, key, *start, extent(rng), rng.choice(UNITS), *sum(parts, [])]
    if rng.random() < 0.97:
        parts.append([b"FROMMEMBER", rng.choice(NAMES)] if rng.random() < 0.4 else [b"FROMLONLAT", *place(rng, centre)])
    if rng.random() < 0.97:
        unit = rng.choice(UNITS)
        parts.append([b"BYRADIUS", extent(rng), unit] if rng.random() < 0.5 else [b"BYBOX", extent(rng), extent(rng), unit])
    if pick < 0.5:
        parts = [x for x in parts if x[0] not in OPTIONS[:3] or rng.random() < 0.05]
        if rng.random() < 0.4:
            parts.append([b"STOREDIST"])
    rng.shuffle(parts)
    return [b"GEOSEARCHSTORE", b"out", key, *sum(parts, [])] if pick < 0.5 else [b"GEOSEARCH", key, *sum(parts, [])]


def command(rng, centre):
    pick, key = rng.random(), rng.choice(KEYS)
    if pick < 0.25:
        options = rng.sample([b"NX", b"XX", b"CH"], rng.choice([0, 0, 0, 1, 2]))
        parts = [[*place(rng, centre), rng.choice(NAMES)] for _ in range(rng.choice([1, 1, 2, 10, 60]))]
        return [b"GEOADD", key, *options, *sum(parts, []), *[b"x"] * (rng.random() < 0.02)]
    if pick < 0.35:
        return [b"GEODIST", key, rng.choice(NAMES), rng.choice(NAMES), *rng.choice([[], [b"km"], [b"FT"], [b"mi"], [b"yd"], [b"m", b"m"]])]
    if pick < 0.42:
        return [rng.choice([b"GEOPOS", b"GEOHASH"]), key, *rng.choices(NAMES, k=rng.choice([0, 1, 3]))]
    if pick < 0.44:
        return [b"ZADD", key, rng.choice([b"-5", b"1.5", b"4503599627370495", b"1e15", b"1e16", b"1e30", b"inf"]), rng.choice(NAMES)]
    if pick < 0.45:
        return [b"DEL", key]
    if pick < 0.46:
        return [b"ZREM", key, *rng.sample(NAMES, 100)]
    return search(rng, centre)


def number(x):
    try:
        return float(x[1]) if type(x) is tuple and x[0] == b"$" else None
    except ValueError:
        return None


def close(a, b):
    if type(a) is list and type(b) is list:
        return len(a) == len(b) and all(map(close, a, b))
    if a == b:
        return True
    x, y = number(a), number(b)
    return x is not None and y is not None and (abs(x - y) <= 1.01e-4 or abs(x - y) <= 1e-13 * abs(y))


def tiny(args):
    words = [x.upper() for x in args]
    if b"BYRADIUS" in words:
        sides = words[words.index(b"BYRADIUS") + 1 :][:1]
    elif b"BYBOX" in words:
        sides = words[words.index(b"BYBOX") + 1 :][:2]
    elif words[0].startswith(b"GEORADIUS"):
        sides = words[3 if b"MEMBER" in words[0] else 4 :][:1]
    else:
        return False
    try:
        return min(map(float, sides), default=1) * 1609.34 <= 1e-8
    except ValueError:
        return False


def border(args, a, b):
    return b in ([], b":0") and not str(a).startswith("b'-") and tiny(args)


def near(x, y):
    return abs(x - y) <= 2e-8 + 1e-11 * y


def stored(rows):
    scores = [float(x[1]) for x in rows[1::2]]
    return dict(zip([x[1] for x in rows[::2]], scores)), scores


def flat(rows):
    return [x[0] if type(x) is list else x for x in rows]


def main():
    parser = argparse.ArgumentParser(description="Compare the commands on positions with redis-server")
    parser.add_argument("server")
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--count", type=int, default=3000, help="commands to compare at least")
    parser.add_argument("--seconds", type=float, default=0, help="go on for at least this time")
    options = parser.parse_args()
    rng, port, other = random.Random(options.seed), unused(), unused()
    ours = Server([options.server, "--port", str(port), "--memory", "256"], port)
    theirs = Server(["redis-server", "--port", str(other), "--save", "", "--appendonly", "no"], other)
    try:
        socks = [ours.connect(), theirs.connect()]
        replies = [Replies(s) for s in socks]

        def ask(*args):
            for s in socks:
                s.settimeout(20)
                s.sendall(encode(args))
            return [r.read() for r in replies]

        ask(b"SET", b"g4", b"text")
        KEYS.append(b"g4") if len(KEYS) < 4 else None
        count, same, off, moved, edge, good = 0, 0, 0, 0, 0, collections.Counter()
        until = time.monotonic() + options.seconds
        while count < options.count or time.monotonic() < until:
            if count % 500 == 0:
                centre = rng.uniform(-170, 170), rng.uniform(-80, 80), rng.choice([0.0001, 0.1, 5, 30])
            args = command(rng, centre)
            a, b = ask(*args)
            fine = close(a, b)
            if not fine and type(a) is type(b) is list and len(a) == len(b):
                x, y = sorted(map(repr, flat(a))), sorted(map(repr, flat(b)))
                fine = x == y
                if not fine and b"COUNT" in args and b"ANY" not in args:
                    x, y = ask(*args, b"WITHDIST")
                    fine = close([row[1] for row in x], [row[1] for row in y])
                off += fine
            if not fine and border(args, a, b):
                edge += 1
                count += 1
                ask(b"DEL", b"out")
                continue
            assert fine, f"{str(a)[:500]} instead of {str(b)[:500]} for {args[:30]} (seed {options.seed}, after {count})"
            same += a == b
            count += 1
            good[args[0]] += type(b) is list and len(b) > 1 or type(b) is tuple or b not in (b":0",) and not str(b).startswith("b'-")
            if b"out" in args or args[0] == b"GEOADD":
                a, b = ask(b"ZRANGE", b"out" if b"out" in args else args[1], b"0", b"-1", b"WITHSCORES")
                if b"COUNT" in args and b"out" in args:
                    a, b = ([float(x[1]) for x in y[1::2]] if b"STOREDIST" in args else len(y) for y in (a, b))
                    fine = a == b if type(a) is int else len(a) == len(b) and all(map(near, a, b))
                    assert fine, f"{str(a)[:300]} instead of {str(b)[:300]} for {args[:30]} (seed {options.seed}, after {count})"
                    ask(b"DEL", b"out")
                    continue
                fine = close(a, b)
                if not fine and b"STOREDIST" in args and type(a) is type(b) is list:
                    (x, order), (y, _) = stored(a), stored(b)
                    fine = x.keys() == y.keys() and all(near(x[k], y[k]) for k in y) and order == sorted(order)
                    moved += fine
                assert fine, f"{str(a)[:300]} instead of {str(b)[:300]} for {args[:30]} (seed {options.seed}, after {count})"
        assert min(good[x] for x in (b"GEOADD", b"GEODIST", b"GEOSEARCH", b"GEORADIUS", b"GEORADIUSBYMEMBER")) > 5, good
        print(f"{count} commands on positions agree, {same} of them in every byte, {off + moved} in another order of equal distances, {edge} at radius 0 left out")
    finally:
        ours.close()
        theirs.close()


if __name__ == "__main__":
    main()
