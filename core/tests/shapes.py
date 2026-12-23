import argparse
import collections
import random
import re
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
import cache
from storm import Line, Side, Wrong, picture

KEYS = [f"{kind}{i}" for kind in ("s", "l", "h", "z", "u", "n") for i in range(2)]
EDGES = (256,) * 6 + (1024,) * 3 + (64, 128, 512, 2048, 4096, 8192, 16384)


def word(rng):
    return rng.choice(("a", "b", "err", "ok", "x" * rng.randrange(1, 90), f"m{rng.randrange(30)}"))


def command(rng):
    k, v = rng.choice(KEYS), word(rng)
    many = ",".join(f"'{word(rng)}{i}'" for i in range(rng.randrange(1, 6)))
    return rng.choice(
        (
            f"'SET','{k}','{v}'",
            f"'APPEND','{k}','{v}'",
            f"'INCR','{k}'",
            f"'RPUSH','{k}',{many}",
            f"'LPOP','{k}'",
            f"'LRANGE','{k}',0,-1",
            f"'HSET','{k}','{v}','{word(rng)}'",
            f"'HGET','{k}','{v}'",
            f"'ZADD','{k}',{rng.randrange(-9, 9)},'{v}'",
            f"'ZSCORE','{k}','{v}'",
            f"'SADD','{k}',{many}",
            f"'SREM','{k}','{v}'",
            f"'DEL','{k}'",
            f"'GET','{k}'",
            f"'TYPE','{k}'",
            "'nosuch'",
            "'GET'",
        )
    )


def value(rng, deep):
    pick = rng.randrange(15 if deep else 10)
    if pick == 0:
        return str(rng.choice((0, 1, -1, 7, 2**31, -(2**40))))
    if pick == 1:
        return rng.choice(("1.5", "-2.99", "0.1", "1e3"))
    if pick == 2:
        return rng.choice(("true", "false", "nil"))
    if pick == 3:
        return f"'{word(rng)}'"
    if pick == 4:
        return f"{{err='{word(rng)}'}}"
    if pick == 5:
        return f"{{ok='{word(rng)}'}}"
    if pick == 6:
        return f"{{a=1,{value(rng, 0)}}}"
    if pick == 7:
        return rng.choice(("redis.error_reply('E x')", "redis.status_reply('fine')", "{}"))
    if pick in (8, 9):
        return f"redis.pcall({command(rng)})"
    return "{" + ",".join(value(rng, deep - 1) for _ in range(rng.randrange(1, 6))) + "}"


def scripts(rng):
    edge, loop = rng.choice(EDGES), rng.random() < 0.5
    text = shape(rng)
    for n in range(edge - 24, edge + 3):
        if loop:
            yield [b"EVAL", f"for i=1,{n} do local s='q'..i end\n{text}".encode(), b"0"]
        else:
            yield [b"EVAL", text.encode(), b"0", *[b"q%d" % i for i in range(n)]]


def shape(rng):
    lines = []
    for _ in range(rng.randrange(4)):
        lines.append(f"local r=redis.{rng.choice(('pcall', 'pcall', 'call'))}({command(rng)})")
    end = rng.randrange(12)
    if end == 0:
        lines.append("error('stopped')")
    elif end == 1:
        lines.append("error({err='stopped'})")
    elif end == 2:
        lines.append("return nil + 1")
    else:
        lines.append(f"return {value(rng, rng.randrange(1, 6))}")
    return "\n".join(lines)


def same(a, b):
    if isinstance(a, list) and isinstance(b, list):
        return len(a) == len(b) and all(map(same, a, b))
    if isinstance(a, bytes) and isinstance(b, bytes) and a[:1] == b[:1] == b"-":
        return re.split(rb"[ .]", a)[0] == re.split(rb"[ .]", b)[0]
    return a == b


class Pair:
    def __init__(self, server, work, limits):
        a, b = cache.unused(), cache.unused()
        ours = [server, "--port", a, "--appendonly", "yes", "--appendfsync", "always"]
        self.ours = Side([*ours, "--appendfilename", Path(work) / "cache.log", *limits], a)
        self.redis = Side(["redis-server", "--port", b, "--save", "", "--dir", work], b)
        self.mine, self.other = Line(self.ours), Line(self.redis)

    def pictures(self):
        return picture(self.mine.ask), picture(self.other.ask)

    def restart(self):
        self.ours.stop()
        self.ours.start()
        self.mine = Line(self.ours)

    def close(self):
        self.ours.stop()
        self.redis.stop()


def replay(steps):
    port = cache.unused()
    side = Side(["redis-server", "--port", port, "--save", ""], port)
    try:
        line = Line(side)
        for step in steps:
            line.ask(step)
        return picture(line.ask)
    finally:
        side.stop()


def apart(a, b):
    return [(k, a.get(k), b.get(k)) for k in {**a, **b} if a.get(k) != b.get(k)]


def batch(options, seed, found):
    rng = random.Random(f"shapes {seed}")
    steps = []

    def note(kind, more):
        found[kind] += 1
        if found[kind] <= options.show:
            print(f"== {kind}, seed {seed}, step {len(steps)}, {len(steps[-1]) - 3} arguments")
            print("  ", steps[-1][1].decode()[:400].replace("\n", "\n   "))
            print("  ", str(more)[:400], flush=True)

    with tempfile.TemporaryDirectory(dir=options.work) as work:
        pair = Pair(options.server, work, options.limits.split())
        try:
            for step in (x for _ in range(options.steps) for x in scripts(rng)):
                steps.append(step)
                want = pair.other.ask(steps[-1])
                found["scripts"] += 1
                pair.mine.send(steps[-1])
                try:
                    got = pair.mine.replies.read()
                    if not same(got, want):
                        note("another reply", (got, want))
                except Wrong as e:
                    note("broken reply", e)
                    pair.mine = Line(pair.ours)
                except (OSError, EOFError) as e:
                    note("server ended", (repr(e), pair.ours.process.wait(10)))
                    pair.restart()
                    ours, redis = pair.pictures()
                    if ours == redis:
                        found["ended, all data as Redis"] += 1
                    elif ours == replay(steps[:-1]):
                        found["ended, only the last script is missing"] += 1
                    else:
                        note("DATA after the end", apart(ours, redis))
                    return
                if len(steps) % 27 == 0:
                    ours, redis = pair.pictures()
                    if ours != redis:
                        note("DATA", apart(ours, redis))
                        return
                    found["comparisons of all keys"] += 1
            pair.restart()
            ours, redis = pair.pictures()
            if ours != redis:
                note("DATA after a restart", apart(ours, redis))
            found["comparisons after a restart"] += 1
        finally:
            pair.close()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("server")
    parser.add_argument("--batches", type=int, default=5)
    parser.add_argument("--steps", type=int, default=30)
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--show", type=int, default=3)
    parser.add_argument("--limits", default="")
    parser.add_argument("--work")
    options = parser.parse_args()
    found = collections.Counter()
    for seed in range(options.seed, options.seed + options.batches):
        batch(options, seed, found)
    print(dict(found))
    faults = ("another reply", "broken reply", "server ended", "DATA")
    sys.exit(any(k.startswith(faults) for k in found))


if __name__ == "__main__":
    main()
