import argparse
import random
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from cache import Replies, Server, encode, unused

KEYS = [b"h1", b"h2", b"h3", b"h4", b"h5"]
SIZE = 12304


def packed(registers):
    whole = 0
    for i, x in enumerate(registers):
        whole |= x << 6 * i
    return whole.to_bytes(SIZE - 16, "little")


def crafted(rng):
    head = b"HYLL" + bytes([rng.choice([0, 0, 0, 1, 1, 1, 1, 2])]) + bytes(3) + bytes(7) + b"\x80"
    if head[4] == 0:
        high = rng.choice([1, 2, 5, 12, 30, 51, 63])
        low = rng.choice([0, 0, high, high - 1])
        share = rng.choice([0.0001, 0.01, 0.5, 0.999, 1])
        body = packed(rng.randint(low, high) if rng.random() < share else low for _ in range(16384))
        return head + body[: rng.choice([len(body)] * 9 + [100])]
    body, left = b"", 16384 + rng.choice([0] * 8 + [1, -1])
    while left > 0:
        size = min(left, rng.choice([1, 2, 3, 4, 30, 64, 65, 300, 5000]))
        left -= size
        if size <= 4 and rng.random() < 0.8:
            body += bytes([128 | rng.randrange(32) << 2 | size - 1])
        elif size <= 64 and rng.random() < 0.9:
            body += bytes([size - 1])
        else:
            body += bytes([64 | size - 1 >> 8, size - 1 & 255])
    return head + body + rng.choice([b""] * 9 + [b"@"])


def commands(rng, names):
    key = rng.choice(KEYS)
    pick = rng.random()
    if pick < 0.5:
        many = rng.choice([0, 1, 1, 2, 5, 40, 300])
        fresh = [b"%s:%d" % (rng.choice([b"a", b"b", b"longer name of a member"]), rng.randrange(names)) for _ in range(many)]
        yield b"PFADD", key, *fresh, *([rng.randbytes(rng.randrange(40))] if many else [])
    elif pick < 0.7:
        yield b"PFCOUNT", *rng.choices([*KEYS, b"none"], k=rng.choice([1, 1, 2, 3, 6]))
    elif pick < 0.82:
        yield b"PFMERGE", *rng.choices([*KEYS, b"none"] if rng.random() < 0.1 else KEYS, k=rng.choice([1, 2, 2, 3, 5]))
    elif pick < 0.92:
        yield b"PFDEBUG", rng.choice([b"ENCODING", b"decode", b"GETREG", b"TODENSE", b"what"]), key, *[b"x"] * (rng.random() < 0.05)
    elif pick < 0.96:
        yield b"SET", key, crafted(rng)
    elif pick < 0.97:
        yield b"SETRANGE", key, b"%d" % rng.randrange(20), rng.randbytes(2)
    elif pick < 0.98:
        yield b"DEL", b"none"
        yield b"LPUSH", b"none", b"x"
        yield b"PFADD", b"none", b"x"
        yield b"DEL", b"none"
    else:
        yield b"DEL", key
        yield b"PFADD", key
        yield b"EXPIREAT", key, b"9999999999"
    yield b"GET", key
    yield b"EXPIRETIME", key


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("server")
    parser.add_argument("--count", type=int, default=1500, help="commands to compare at least")
    parser.add_argument("--seconds", type=float, default=0, help="go on for at least this time")
    parser.add_argument("--seed", type=int, default=1)
    options = parser.parse_args()
    rng, port, other = random.Random(options.seed), unused(), unused()
    ours = Server([options.server, "--port", str(port), "--memory", "256"], port)
    theirs = Server(["redis-server", "--port", str(other), "--save", "", "--appendonly", "no"], other)
    try:
        socks = [ours.connect(), theirs.connect()]
        replies = [Replies(s) for s in socks]
        count, end = 0, time.monotonic() + options.seconds
        while count < options.count or time.monotonic() < end:
            names = rng.choice([100, 5000, 1000000])
            for args in commands(rng, names):
                for s in socks:
                    s.sendall(encode(args))
                a, b = (r.read() for r in replies)
                assert a == b, (count, args[:6], a if len(repr(a)) < 300 else repr(a)[:300], b if len(repr(b)) < 300 else repr(b)[:300])
                count += 1
        print(f"{count} commands on HyperLogLogs agree")
    finally:
        ours.close()
        theirs.close()


if __name__ == "__main__":
    main()
