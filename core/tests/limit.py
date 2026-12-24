import argparse
import random
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from cache import Replies, Server, encode, unused


class Side:
    def __init__(self, command, port):
        self.server = Server(command, port)
        self.sock = self.server.connect()
        self.replies = Replies(self.sock)

    def ask(self, *args):
        start = time.monotonic()
        self.sock.sendall(encode([x if isinstance(x, bytes) else str(x).encode() for x in args]))
        reply = self.replies.read()
        assert time.monotonic() - start < 5, f"{args[0]} took too long"
        return reply

    def told(self, part, name):
        text = self.ask("INFO", part)[1]
        return int(text.split(name.encode() + b":")[1].split(b"\r\n")[0])

    def gone(self):
        return self.told("stats", "evicted_keys")


def size_of(rng, left):
    if rng.random() < 0.5:
        return max(1, left + rng.choice((-200, -40, -1, 0, 1, 40, 200)))
    return rng.choice((1, 100, 1000, 3000, 9000))


def pressed(side, rng, policy, left):
    side.ask("FLUSHALL")
    side.ask("CONFIG", "SET", "maxmemory", 0)
    assert side.ask("CONFIG", "SET", "maxmemory-policy", policy) == b"+OK"
    for i in range(3000):
        side.ask("SET", f"old:{i}", b"v" * 1000)
    limit = side.told("memory", "used_memory") + left
    assert side.ask("CONFIG", "SET", "maxmemory", limit) == b"+OK"
    first = before = side.gone()
    most = low = 0
    for i in range(500):
        size = size_of(rng, left)
        assert side.ask("SET", f"new:{i}", b"v" * size) == b"+OK"
        now = side.gone()
        most = max(most, now - before)
        before = now
        low = max(low, limit - side.told("memory", "used_memory"))
    return before - first, most, low


def tiny(side, policy, limit):
    side.ask("CONFIG", "SET", "maxmemory", 0)
    side.ask("FLUSHALL")
    side.ask("CONFIG", "SET", "maxmemory-policy", policy)
    for i in range(20):
        side.ask("SET", f"k{i}", b"v" * 100)
        side.ask("RPUSH", f"l{i}", *range(40))
    side.ask("CONFIG", "SET", "maxmemory", limit)
    out = [side.ask("SET", "x", "y"), side.ask("RPUSH", "y", "z"), side.ask("GET", "none")]
    side.ask("CONFIG", "SET", "maxmemory", 0)
    return [str(x)[:6] for x in out] + [side.ask("SET", "x", "y")]


def main():
    p = argparse.ArgumentParser()
    p.add_argument("server")
    p.add_argument("--seed", type=int, default=1)
    options = p.parse_args()
    port, other = unused(), unused()
    sides = [
        Side([options.server, "--port", str(port), "--memory", "64"], port),
        Side(["redis-server", "--port", str(other), "--save", "", "--appendonly", "no"], other),
    ]
    try:
        for policy in ("allkeys-lru", "noeviction"):
            for limit in (1, 4095):
                a, b = (tiny(side, policy, limit) for side in sides)
                assert a == b, f"{policy} with {limit} bytes: {a} instead of {b}"
        for left in (0, 1, 500, 4000, 4095, 4096, 4097, 9000):
            pairs = [pressed(side, random.Random(options.seed), "allkeys-lru", left) for side in sides]
            (ours, most, low), (theirs, _, other) = pairs
            text = f"{left} bytes left: {ours} keys evicted, redis {theirs}"
            assert ours <= 2 * theirs + 30, text
            assert most <= 16, f"{text}, {most} by one command"
            assert low <= left + 12000, f"{text}, {low} bytes below the limit"
            print(f"{text}, at most {most} at once, {low} bytes below the limit, redis {other}")
    finally:
        for side in sides:
            side.server.close()


if __name__ == "__main__":
    main()
