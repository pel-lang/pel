import argparse
import hashlib
import re
import sys
import tempfile
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
import cache
from storm import Line, Side, Wrong, picture

MORE = b"serve: the log needs more memory than maxmemory, load it with more\n"
NEVER = b"serve: the log does not fit into the memory of this server, it is unchanged\n"


def used(line):
    return int(re.search(r"used_memory:(\d+)", str(line.ask([b"INFO", b"memory"])))[1])


def many(line, requests):
    refused = 0
    for at in range(0, len(requests), 200):
        line.send(*requests[at : at + 200])
        refused += sum(line.replies.read()[:1] == b"-" for _ in requests[at : at + 200])
    return refused


def fill(line, limit, part):
    n = turn = 0
    while used(line) < limit * part:
        many(line, [[b"SET", b"s%d" % i, b"x" * 100] for i in range(n, n + 200)])
        n += 200
    wide = [x for i in range(40) for x in (b"f%d" % i, b"v" * 20)]
    less = [b"f%d" % i for i in range(3, 40)]
    refused = 0
    while not refused:
        names = [b"h%d" % i for i in range(turn, turn + 20)]
        refused = many(
            line,
            [
                x
                for name in names
                for x in ([b"HSET", name, *wide], [b"HDEL", name, *less])
            ],
        )
        turn += 20
    return n


def said(side):
    side.errors.seek(0)
    return side.errors.read()


def rewrite(line):
    line.ask([b"BGREWRITEAOF"])
    until = time.time() + 60
    while (
        b"aof_rewrite_in_progress:0"
        not in str(line.ask([b"INFO", b"persistence"])).encode()
    ):
        assert time.time() < until
        time.sleep(0.02)


def grown(server, limit, part, policy, work):
    log, port = Path(work) / "cache.log", cache.unused()
    common = [server, "--port", port, "--appendonly", "yes", "--appendfilename", log]
    side = Side([*common, "--maxmemory", limit, "--maxmemory-policy", policy], port)
    try:
        line = Line(side)
        strings = fill(line, limit, part) if policy == "noeviction" else 0
        if not strings:
            many(line, [[b"SET", b"s%d" % i, b"x" * 100] for i in range(limit // 60)])
        had = picture(line.ask)
        for _ in range(3):
            rewrite(line)
            side.kill()
            side.start()
            line = Line(side)
            now = picture(line.ask)
            assert now == had, f"{len(now)} keys instead of {len(had)}"
        if strings:
            line.ask([b"DEL", *[b"s%d" % i for i in range(strings // 2)]])
        assert line.ask([b"SET", b"new", b"x"]) == b"+OK"
        return len(had), MORE in said(side), log
    finally:
        side.stop()


def pressed(server, limits, size, work):
    log, port = Path(work) / "cache.log", cache.unused()
    side = Side(
        [
            server,
            "--port",
            port,
            "--appendonly",
            "yes",
            "--appendfilename",
            log,
            *limits,
        ],
        port,
    )
    piece = b"x" * 100
    n = size // 100
    many = [b"%x" % i for i in range(size // 12)]
    acts = [
        [[b"RPUSH", b"l", *[piece] * n]],
        [
            [b"MULTI"],
            *[[b"SET", b"k", piece + b"%d" % i] for i in range(2 * n)],
            [b"EXEC"],
        ],
        [[b"SADD", b"s", *many], [b"SPOP", b"s", b"%d" % (len(many) - 5)]],
        [[b"DEL", b"l"], [b"SET", b"last", b"1"]],
        [
            [b"MULTI"],
            *[[b"RPUSH", b"m", piece]] * n,
            *[[b"SET", b"k", piece]] * n,
            [b"EXEC"],
        ],
    ]
    try:
        for way in (0, 1):
            line = Line(side)
            if way:
                line.ask([b"FLUSHALL"])
                line.ask([b"CONFIG", b"SET", b"appendonly", b"no"])
                line.ask([b"CONFIG", b"SET", b"appendonly", b"yes"])
            for i, act in enumerate(acts):
                if way:
                    line.ask([b"BGREWRITEAOF"])
                line.ask([b"FLUSHALL"])
                line.send(*act)
                got = [line.replies.read() for _ in act][-1]
                assert got[:1] != b"-", got
                had = picture(line.ask)
                side.kill()
                side.start()
                line = Line(side)
                now = picture(line.ask)
                assert now == had, (
                    f"after act {i}, {len(now)} keys instead of {len(had)}"
                )
    except (EOFError, OSError):
        time.sleep(0.2)
        sys.exit(f"the server ended: {side.ended()}")
    finally:
        side.stop()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("server")
    parser.add_argument("--small", help="a server with less memory than the log needs")
    parser.add_argument("--megabytes", type=int, default=1)
    options = parser.parse_args()
    helped = 0
    for policy, parts in (("noeviction", (0.7, 0.8, 0.85)), ("allkeys-lru", (1,))):
        for part in parts:
            with tempfile.TemporaryDirectory() as work:
                keys, more, log = grown(
                    options.server, options.megabytes << 20, part, policy, work
                )
                helped += more
                print(
                    f"{policy}, {part}: {keys} keys are back three times{', loaded with more' if more else ''}"
                )
                if options.small and more:
                    before, port = (
                        hashlib.sha256(log.read_bytes()).digest(),
                        cache.unused(),
                    )
                    start = [
                        options.small,
                        "--port",
                        port,
                        "--appendonly",
                        "yes",
                        "--appendfilename",
                        log,
                    ]
                    try:
                        Side([*start, "--maxmemory", 100000], port).stop()
                        sys.exit("a log that does not fit was loaded")
                    except Wrong as e:
                        assert NEVER.decode().strip() in str(e), e
                    assert hashlib.sha256(log.read_bytes()).digest() == before, (
                        "the log was changed"
                    )
                    print("a log that does not fit is left as it is")
    assert helped, "no log needed more than the limit"
    policies = ("noeviction", "allkeys-lru")
    cases = [
        (options.server, ["--maxmemory", 100000 << 3, "--maxmemory-policy", x], 2 << 20)
        for x in policies
    ]
    if options.small:
        cases.append((options.small, [], 700000))
    for server, limits, size in cases:
        with tempfile.TemporaryDirectory() as work:
            pressed(server, limits, size, work)
            print(
                f"commands and transactions of {size} bytes, {limits or 'little memory'}: the log is complete"
            )


if __name__ == "__main__":
    main()
