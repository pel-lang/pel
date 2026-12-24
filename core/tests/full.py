import argparse
import os
import random
import shutil
import sys
import tempfile
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
import cache
import storm
from storm import Line, Side, Wrong

LAST = Path(tempfile.gettempdir()) / f"full-{os.getpid()}.log"


def picture(ask):
    found = storm.picture(ask)
    return {
        name: value
        for name, value in found.items()
        if value[0] != b"+none" and value[1]
    }


def request(rng, kind, count, size):
    key = b"%d" % rng.randrange(400 if kind in ("mixed", "timed") else 1)
    names = [b"%d" % rng.randrange(1 << 40) for _ in range(count)]
    text = b"v" * size
    form = (
        rng.choice(("set", "hash", "zset", "list", "stream", "text"))
        if kind in ("mixed", "timed")
        else kind
    )
    if form == "text":
        return [b"SET", b"%d" % rng.randrange(1 << 40), text * count]
    if form == "set":
        return [b"SADD", b"s" + key, *[x + text for x in names]]
    if form == "hash":
        return [b"HSET", b"h" + key, *[y for x in names for y in (x, text)]]
    if form == "zset":
        return [b"ZADD", b"z" + key, *[y for x in names for y in (x[:5], x + text)]]
    if form == "stream":
        pairs = [y for x in names for y in (x[:4], text)]
        return [b"XADD", b"x" + key, b"*", *pairs]
    return [b"RPUSH", b"l" + key, *[x + text for x in names]]


def change(rng, count, size):
    name = b"%s%d" % (rng.choice((b"s", b"h", b"z", b"l")), rng.randrange(400))
    form = rng.randrange(8)
    if form == 0:
        return [b"PEXPIRE", name, b"%d" % rng.choice((1, 20, 200))]
    if form == 1:
        field = b"%d" % rng.randrange(1 << 40)
        text = b"v" * size
        return [b"HSETEX", b"h" + name[1:], b"PX", b"30", b"FIELDS", b"1", field, text]
    if form == 2:
        return [b"SET", name, b"v" * size, b"PX", b"%d" % rng.choice((1, 50, 500))]
    if form == 3:
        return [b"DEL", name]
    if form == 4:
        return [b"RENAME", name, name[:1] + b"%d" % rng.randrange(400)]
    if form == 5:
        return [b"COPY", name, name[:1] + b"%d" % rng.randrange(400), b"REPLACE"]
    if form == 6:
        a, b = (b"s%d" % rng.randrange(400) for _ in range(2))
        return [b"SUNIONSTORE", a, a, b]
    return request(rng, "mixed", count, size)


def fill(line, rng, kind, count, size, evict, bytes):
    sent = 0
    while True:
        some = [request(rng, kind, count, size) for _ in range(100)]
        if kind == "timed":
            some = [change(rng, count, size) for _ in range(100)]
        line.send(*some)
        bad = sum(line.replies.read()[:1] == b"-" for _ in some)
        sent += sum(len(x) for r in some for x in r)
        full = 12 if kind == "timed" else 60
        if not evict and bad > full or evict and sent > bytes:
            return


def work_on(line, had, kind, policy):
    more = []
    while len(more) < 60000:
        first = (
            [b"SET", b"more%d" % len(more)] if kind == "text" else [b"RPUSH", b"more"]
        )
        more.append(line.ask([*first, b"v" * 1500]))
        if more[-1][:4] == b"-OOM" or policy != "noeviction" and len(more) == 3000:
            break
    if policy == "noeviction":
        assert more[-1][:4] == b"-OOM", more[-1]
    for name in list(had)[: max(1, len(had) // 2)]:
        gone = line.ask([b"DEL", name])
        assert gone == b":1" or policy != "noeviction", name
    line.ask([b"DEL", b"more", *[b"more%d" % i for i in range(len(more))]])
    until = time.time() + 20
    while line.ask([b"SADD", b"again", b"x" * 100])[:1] != b":":
        assert time.time() < until, "there is no room after half of it was removed"
        time.sleep(0.01)


def apart(changed, had, now):
    told = [f"{len(changed)} keys changed, {len(had)} before, {len(now)} after"]
    for name in changed[:3]:
        a, b = had.get(name), now[name]
        if a and type(a[1]) is type(b[1]) is list:
            gone = [x for x in a[1] if x not in b[1]][:5]
            new = [x for x in b[1] if x not in a[1]][:5]
            told.append(f"{name}: gone {gone}, new {new}, times {a[2:]} {b[2:]}")
        else:
            told.append(f"{name}: {a} is now {b}")
    return "\n".join(x[:1500] for x in told)


def start(side, had, evicts):
    side.kill()
    shutil.copy(side.command[side.command.index("--appendfilename") + 1], LAST)
    side.start()
    line = Line(side)
    now = picture(line.ask)
    changed = [name for name in now if now[name] != had.get(name)]
    assert not changed, apart(changed, had, now)
    assert evicts or len(now) == len(had), f"{len(now)} keys instead of {len(had)}"
    return line, now


def shorten(line, log):
    before, until = log.stat().st_ino, time.time() + 60
    line.ask([b"BGREWRITEAOF"])
    while log.stat().st_ino == before:
        assert time.time() < until, "the log of a full server was not rewritten"
        line.ask([b"PING"])
        time.sleep(0.01)


def once(server, seed, kind, count, size, policy, bytes):
    rng, evicts = random.Random(seed), policy != "noeviction"
    with tempfile.TemporaryDirectory() as work:
        port, log = cache.unused(), Path(work) / "log"
        files = ["--appendonly", "yes", "--appendfsync", "no", "--appendfilename", log]
        side = Side(
            [server, "--port", port, *files, "--maxmemory-policy", policy], port
        )
        try:
            line = Line(side)
            fill(line, rng, kind, count, size, evicts, bytes)
            if kind == "timed":
                time.sleep(0.6)
            had = picture(line.ask)
            for _ in range(2):
                line, had = start(side, had, evicts)
            work_on(line, had, kind, policy)
            line, had = start(side, picture(line.ask), evicts)
            fill(line, rng, kind, count, size, evicts, bytes // 4)
            shorten(line, log)
            if kind == "timed":
                time.sleep(0.6)
            start(side, picture(line.ask), evicts)
        finally:
            side.stop()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("server", type=Path)
    parser.add_argument("--seeds", type=int, default=1)
    parser.add_argument("--megabytes", type=int, default=8)
    options = parser.parse_args()
    kinds = ("text", "set", "hash", "zset", "stream", "mixed", "timed")
    runs = 0
    for seed in range(options.seeds):
        for policy in ("noeviction", "allkeys-lru"):
            for kind in kinds:
                for count, size in ((10, 20), (3, 400)):
                    bytes = options.megabytes << 21
                    try:
                        once(options.server, seed, kind, count, size, policy, bytes)
                    except (AssertionError, Wrong) as e:
                        name = f"{policy}, {kind}, {count} of {size}, seed {seed}"
                        sys.exit(f"{name}: {type(e).__name__} {e}\nits log is {LAST}")
                    runs += 1
    LAST.unlink()
    print(f"{runs} full servers started again with the same contents")


if __name__ == "__main__":
    main()
