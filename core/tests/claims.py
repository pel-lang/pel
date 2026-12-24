import argparse
import random
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

import cache
from storm import Line, Side

NAMES = [b"x1", b"x2", b"x3"]
GROUPS = [b"g", b"h" * 30]
PEERS = [b"c1", b"c2", b"a" * 70, b"z"]
IDLE = [b"0", b"0", b"100000000"]


class Calls:
    def __init__(self, seed):
        self.rng = random.Random(seed)
        self.last = dict.fromkeys(NAMES, 0)

    def spot(self, name):
        rng = self.rng
        return b"%d-%d" % (rng.randrange(self.last[name] // 4 + 2), rng.randrange(5))

    def spots(self, name, *counts):
        return [self.spot(name) for _ in range(self.rng.choice(counts))]

    def add(self, name):
        rng = self.rng
        for _ in range(rng.choice([1, 1, 3, 20, 400])):
            self.last[name] += rng.choice([1, 1, 1, 3])
            one = b"%d-%d" % (self.last[name] // 4, self.last[name] % 4 + 1)
            yield [b"XADD", name, one, b"f", b"v" * rng.choice([1, 5, 40, 300])]

    def read(self, group, peer):
        rng = self.rng
        way = []
        if rng.random() < 0.25:
            way = [b"CLAIM", rng.choice(IDLE)]
        elif rng.random() < 0.8:
            way = [b"COUNT", b"%d" % rng.choice([1, 1, 2, 7, 100, 3000])]
        way += rng.choice([[]] * 9 + [[b"NOACK"]])
        names = rng.sample(NAMES, rng.choice([1, 1, 1, 2, 3]))
        names += names[: rng.choice([0, 0, 0, 0, 1, 2])]
        start = [
            b">" if rng.random() < 0.75 else rng.choice([b"0", self.spot(x)])
            for x in names
        ]
        head = [b"XREADGROUP", b"GROUP", group, peer]
        return [*head, *way, b"STREAMS", *names, *start]

    def claim(self, name, group, peer):
        rng = self.rng
        ids = self.spots(name, 1, 1, 2, 5, 60, 500)
        if rng.random() < 0.3:
            ids += rng.choices(ids, k=3)
        rng.shuffle(ids)
        options = [
            ([b"FORCE"], 0.4),
            ([b"JUSTID"], 0.3),
            ([b"RETRYCOUNT", b"%d" % rng.randrange(9)], 0.2),
            ([b"IDLE", b"5000"], 0.2),
            ([b"LASTID", self.spot(name)], 0.15),
        ]
        given = [x for words, odds in options if rng.random() < odds for x in words]
        return [b"XCLAIM", name, group, peer, rng.choice(IDLE), *ids, *given]

    def sweep(self, name, group, peer):
        rng = self.rng
        count = [b"COUNT", b"%d" % rng.choice([1, 5, 300, 5000])]
        way = rng.choice([[], count, [b"JUSTID"]])
        start = rng.choice([b"0", self.spot(name)])
        return [b"XAUTOCLAIM", name, group, peer, rng.choice(IDLE), start, *way]

    def some(self):
        rng = self.rng
        name, group, peer = (rng.choice(x) for x in (NAMES, GROUPS, PEERS))
        pick = rng.random()
        if pick < 0.15:
            return self.add(name)
        if pick < 0.45:
            return [self.read(group, peer)]
        if pick < 0.65:
            return [self.claim(name, group, peer)]
        if pick < 0.75:
            return [self.sweep(name, group, peer)]
        if pick < 0.8:
            start = rng.choice([b"0", b"$", self.spot(name)])
            return [[b"XGROUP", b"SETID", name, group, start]]
        if pick < 0.88:
            return [[b"XDEL", name, *self.spots(name, 1, 5, 80)]]
        if pick < 0.9:
            return [[b"XTRIM", name, b"MAXLEN", b"%d" % rng.choice([0, 50, 900])]]
        if pick < 0.97:
            return [[b"XACK", name, group, *self.spots(name, 1, 5, 200)]]
        verb = rng.choice([b"DELCONSUMER", b"CREATECONSUMER"])
        return [[b"XGROUP", verb, name, group, peer]]


def settled(args, reply):
    if args[0] != b"XREADGROUP" or b"CLAIM" not in args or not isinstance(reply, list):
        return reply
    return [
        [name, sorted(([*x[:2], *x[3:]] for x in rows), key=str)]
        for name, rows in reply
    ]


def marks(ask):
    found = {}
    for name in NAMES:
        found[name] = ask([b"XINFO", b"GROUPS", name])
        for group in GROUPS:
            rows = ask([b"XPENDING", name, group, b"-", b"+", b"1000000"])
            found[name, group] = [[x[0], x[1], x[3]] for x in rows]
            found[name, group, b"sum"] = ask([b"XPENDING", name, group])
    return found


def first(a, b):
    if type(a) is not type(b) or not isinstance(a, list) or len(a) != len(b):
        return str(a)[:300], str(b)[:300]
    return next((first(x, y) for x, y in zip(a, b) if x != y), None)


def same(a, b, what):
    for name in a:
        assert a[name] == b[name], (*what, name, first(a[name], b[name]))


def run(server, seed, turns, work):
    calls, done = Calls(seed), 0
    ports = cache.unused(), cache.unused()
    log = ["--appendonly", "yes", "--appendfilename", work / "log"]
    ours = Side([server, "--port", ports[0], *log], ports[0])
    other = ["redis-server", "--port", ports[1], "--save", "", "--dir", work]
    theirs = Side(other, ports[1])
    try:
        a, b = Line(ours), Line(theirs)
        for name in NAMES:
            for group in GROUPS:
                for line in (a, b):
                    line.ask([b"XGROUP", b"CREATE", name, group, b"0", b"MKSTREAM"])
        for turn in range(turns):
            for args in calls.some():
                x, y = (settled(args, line.ask(args)) for line in (a, b))
                assert x == y, (seed, turn, [z[:30] for z in args[:30]], first(x, y))
                done += 1
            if turn % 40 == 0 or turn == turns - 1:
                same(marks(a.ask), marks(b.ask), (seed, turn))
            if turn % 200 == 199:
                before = marks(a.ask)
                a.close()
                ours.stop()
                ours.start()
                a = Line(ours)
                same(before, marks(a.ask), (seed, turn, "after a restart"))
    finally:
        ours.stop()
        theirs.stop()
    return done


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("server")
    parser.add_argument("--turns", type=int, default=400)
    parser.add_argument("--seeds", type=int, default=3)
    parser.add_argument("--seed", type=int, default=1)
    options = parser.parse_args()
    done = 0
    for seed in range(options.seed, options.seed + options.seeds):
        with tempfile.TemporaryDirectory() as work:
            done += run(options.server, seed, options.turns, Path(work))
    print(f"{done} commands on groups agree with Redis")


if __name__ == "__main__":
    main()
