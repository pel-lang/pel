import argparse
import random
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

import cache
from storm import Line, Side

LISTS, SORTED, STREAMS = [b"l1", b"l2", b"l3"], [b"z1", b"z2"], [b"x1", b"x2"]


def waits(rng):
    p, a, b = rng.random(), *rng.sample(LISTS, 2)
    ends = rng.choice([b"LEFT", b"RIGHT"]), rng.choice([b"LEFT", b"RIGHT"])
    if p < 0.35:
        return [b"BLMOVE", a, rng.choice([b, b, b, a]), *ends, b"0"]
    if p < 0.45:
        return [b"BRPOPLPUSH", a, b, b"0"]
    if p < 0.7:
        keys = rng.choice([[a], [a], [a, b], [b, a]])
        return [rng.choice([b"BLPOP", b"BRPOP"]), *keys, b"0"]
    if p < 0.82:
        keys = rng.choice([[a], [a, b]])
        count = rng.choice([[], [b"COUNT", b"2"]])
        return [b"BLMPOP", b"0", b"%d" % len(keys), *keys, ends[0], *count]
    if p < 0.92:
        keys = rng.choice([[SORTED[0]], SORTED, SORTED[::-1]])
        return [rng.choice([b"BZPOPMIN", b"BZPOPMAX"]), *keys, b"0"]
    name = rng.choice(STREAMS)
    return [b"XREAD", b"BLOCK", b"0", b"STREAMS", name, b"0"]


def fills(rng, turn):
    p = rng.random()
    if p < 0.5:
        words = [b"%d" % rng.randrange(100) for _ in range(rng.choice([1, 1, 2, 4]))]
        return [rng.choice([b"RPUSH", b"LPUSH"]), rng.choice(LISTS), *words]
    if p < 0.65:
        return [b"SADD", b"s%d" % rng.randrange(9), b"%d" % rng.randrange(9)]
    if p < 0.75:
        return [b"ZADD", rng.choice(SORTED), b"%d" % rng.randrange(9), b"m%d" % turn]
    if p < 0.85:
        return [b"XADD", rng.choice(STREAMS), b"%d-1" % (turn + 1), b"a", b"b"]
    if p < 0.93:
        return [
            b"RENAME",
            rng.choice([b"s1", b"s2", b"full"]),
            rng.choice([b"s3", b"l1", b"l3"]),
        ]
    return rng.choice([[b"SET", b"t", b"v"], [b"DEL", b"t"]])


class Room:
    def __init__(self, side):
        self.side, self.line = side, Line(side)
        self.lines = [Line(side) for _ in range(5)]
        self.names = [line.ask([b"CLIENT", b"ID"])[1:] for line in self.lines]

    def ready(self, count):
        until = time.time() + 20
        while True:
            told = self.line.ask([b"INFO", b"clients"])[1]
            if b"blocked_clients:%d\r" % count in told:
                return
            assert time.time() < until, (self.side.name, count, told)
            time.sleep(0.0005)

    def play(self, waiting, commands, way):
        self.line.ask([b"FLUSHALL"])
        self.line.ask([b"RPUSH", b"full", b"f1", b"f2"])
        self.line.ask([b"SADD", b"s1", b"1"])
        lines = self.lines[: len(waiting)]
        for k, args in enumerate(waiting):
            lines[k].send(args)
            self.ready(k + 1)
        if way == "script":
            text = b"".join(
                b"redis.pcall(" + b",".join(b"'%s'" % x for x in one) + b")\n"
                for one in commands
            )
            self.line.ask([b"EVAL", text, b"0"])
        elif way == "exec":
            self.line.send([b"MULTI"], *commands, [b"EXEC"])
            for _ in range(len(commands) + 2):
                self.line.replies.read()
        else:
            self.line.send(*commands)
            for _ in commands:
                self.line.replies.read()
        self.line.ask([b"PING"])
        told = self.line.ask([b"INFO", b"clients"])[1]
        left = int(told.split(b"blocked_clients:")[1].split(b"\r")[0])
        found, served = [None] * len(lines), 0
        until = time.time() + 10
        while served < len(lines) - left and time.time() < until:
            for k, line in enumerate(lines):
                if found[k] is None and line.ready(0.0005):
                    found[k] = line.replies.read()
                    served += 1
        keys = [self.line.ask([b"LRANGE", x, b"0", b"-1"]) for x in LISTS]
        for k, line in enumerate(lines):
            if found[k] is None:
                self.line.ask([b"CLIENT", b"UNBLOCK", self.names[k]])
                line.replies.read()
        self.ready(0)
        return found, keys


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("server")
    parser.add_argument("--count", type=int, default=3000)
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--show", type=int, default=5)
    options = parser.parse_args()
    ports = cache.unused(), cache.unused()
    quiet = ["--save", "", "--appendonly", "no"]
    sides = [
        Side([options.server, "--port", str(ports[0])], ports[0]),
        Side(["redis-server", "--port", str(ports[1]), *quiet], ports[1]),
    ]
    bad = served = 0
    try:
        rooms = [Room(side) for side in sides]
        for turn in range(options.count):
            rng = random.Random(f"{options.seed}.{turn}")
            waiting = [waits(rng) for _ in range(rng.choice([1, 2, 3, 3, 4, 5]))]
            commands = [fills(rng, k) for k in range(rng.choice([1, 2, 3, 5]))]
            if rng.random() < 0.3:
                at = rng.randrange(len(commands) + 1)
                more = rng.choice([70, 200])
                commands[at:at] = [[b"SADD", b"n%d" % k, b"1"] for k in range(more)]
            way = rng.choice(["script", "exec", "batch"])
            ours, redis = (room.play(waiting, commands, way) for room in rooms)
            served += sum(x is not None for x in redis[0])
            if ours != redis:
                bad += 1
                if bad <= options.show:
                    print(f"{options.seed}.{turn} {way} {str(commands)[:900]}")
                    for args, a, b in zip(waiting, ours[0], redis[0]):
                        print("  ", "" if a == b else "DIFFERS", args, a, b)
                    print("   lists", ours[1], redis[1])
    finally:
        for side in sides:
            side.kill()
    print(f"{options.count} rounds, {served} waiting clients served, {bad} differ")
    sys.exit(bad != 0 or served < options.count // 4)


if __name__ == "__main__":
    main()
