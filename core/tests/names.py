import argparse
import random
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from cache import Replies, Server, encode, unused

ABSENT = {"acl", "cluster", "debug", "failover", "function", "latency", "module", "slowlog"}
WORDS = [b"a", b"b", b"c", b"0", b"1", b"2", b"3", b"-1", b"99999999999", b"STORE", b"storedist", b"STREAMS", b"LIMIT", b"BY", b"get", b"COUNT", b"", b"x" * 70]


def listed(reply):
    return {x[1].decode() for x in reply}


def main():
    parser = argparse.ArgumentParser(description="Compare what COMMAND tells about the commands with redis-server")
    parser.add_argument("server")
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--count", type=int, default=20000, help="requests to compare at least")
    options = parser.parse_args()
    rng, port, other = random.Random(options.seed), unused(), unused()
    ours = Server([options.server, "--port", str(port), "--memory", "0"], port)
    theirs = Server(["redis-server", "--port", str(other), "--save", "", "--appendonly", "no", "--enable-debug-command", "yes"], other)
    try:
        socks = [ours.connect(), theirs.connect()]
        replies = [Replies(s) for s in socks]

        def ask(which, *args):
            socks[which].settimeout(20)
            socks[which].sendall(encode(args))
            return replies[which].read()

        def both(*args):
            a, b = ask(0, *args), ask(1, *args)
            assert a == b, (args, str(a)[:300], str(b)[:300], options.seed)
            return b

        known, whole = listed(ask(0, b"COMMAND", b"LIST")), listed(ask(1, b"COMMAND", b"LIST"))
        assert known <= whole, known - whole
        top = {x for x in known if "|" not in x}
        assert ask(0, b"COMMAND", b"COUNT") == b":%d" % len(top), len(top)
        quiet = {"monitor", "psubscribe", "psync", "quit", "replconf", "reset", "shutdown", "ssubscribe", "subscribe", "sync", "unsubscribe", "punsubscribe", "sunsubscribe"}
        for name in sorted(x for x in whole if "|" not in x and x not in quiet):
            reply = str(ask(0, name.encode(), *[b"x"] * 12))
            assert ("unknown command" in reply) == (name not in top) or name in ABSENT, (name, name in top, reply[:200])
        for name in sorted(x for x in known if x.endswith("|help")):
            assert type(ask(0, *name.encode().split(b"|"))) is list, name
            assert ask(0, b"PING") == b"+PONG", name
        for pattern in (b"*", b"GEO*", b"x[a-g]*", b"object|*", b"nothing", b"?et", b"*|get*"):
            a, b = (listed(ask(i, b"COMMAND", b"LIST", b"FILTERBY", b"PATTERN", pattern)) for i in (0, 1))
            assert a == b & known, pattern
        for args in ([], [b"x"], [b"FILTERBY", b"x", b"y"], [b"FILTERBY", b"PATTERN"], [b"FILTERBY", b"MODULE", b"x"]):
            if args:
                both(b"COMMAND", b"LIST", *args)
        def details(which, *names):
            rows = ask(which, b"COMMAND", b"INFO", *names)
            return [[row[0], row[1], sorted(row[2]), *row[3:6]] if type(row) is list else row for row in rows]

        for some in (sorted(known), [b"GET", b"nope", b"", b"Object|Encoding", b"get|x"], [b"x" * 300]):
            some = [x if isinstance(x, bytes) else x.encode() for x in some]
            for x, y in zip(details(0, *some), details(1, *some), strict=True):
                assert x == y, (x, y)
        rows = {row[0][1].decode(): row for row in ask(0, b"COMMAND")}
        assert rows.keys() == top and [rows[x] for x in sorted(top)] == ask(0, b"COMMAND", b"INFO", *(x.encode() for x in sorted(top)))
        assert len(ask(0, b"COMMAND", b"INFO")) == len(top)
        both(b"COMMAND", b"nothing")
        both(b"COMMAND", b"COUNT", b"x")
        both(b"COMMAND", b"GETKEYS")
        names = sorted(known)
        good = {}
        for count in range(options.count):
            words = [x.encode() for x in rng.choice(names).split("|")]
            if rng.random() < 0.3:
                words[0] = words[0].upper()
            size = rng.choice([0, 1, 2, 3, 3, 4, 5, 6, 8, 12])
            reply = both(b"COMMAND", b"GETKEYS", *words, *rng.choices(WORDS, k=size))
            if type(reply) is list:
                good[words[0].lower()] = len(reply)
        keyed = {x for x in top if x not in known or type(ask(1, b"COMMAND", b"GETKEYS", x.encode(), *[b"1"] * 9)) is list}
        assert {x.encode() for x in keyed} <= good.keys(), keyed
        for args in ([b"SET", b"o", b"12"], [b"SET", b"o", b"x" * 20], [b"SET", b"o", b"x" * 70000], [b"RPUSH", b"o", b"a"], [b"SADD", b"o", b"5"],
                     [b"HSET", b"o", b"f", b"v" * 100], [b"ZADD", b"o", b"1", b"a"], [b"XADD", b"o", b"1-1", b"a", b"b"]):
            both(*args)
            a, b = (re.sub(rb"0x[0-9a-f]+|serialized.*", b"", ask(i, b"DEBUG", b"OBJECT", b"o")) for i in (0, 1))
            assert a == b, (args, a, b)
            both(b"DEL", b"o")
        both(b"DEBUG", b"OBJECT", b"o")
        for args in ([], [b"foo"], [b"USAGE"], [b"USAGE", b"o"], [b"USAGE", b"o", b"SAMPLES"], [b"USAGE", b"o", b"SAMPLES", b"-1"], [b"USAGE", b"o", b"x", b"1"],
                     [b"USAGE", b"o", b"samples", b"y"]):
            both(b"MEMORY", *args)
        for verb, *rest in ([b"HSET", b"a", b"1"], [b"RPUSH", b"a"], [b"SADD", b"a"], [b"ZADD", b"1", b"a"]):
            both(verb, b"o", *rest)
            both(b"HSET", b"p", b"f", b"v")
            both(b"MULTI")
            for call in ([b"HGET", b"p", b"f"], [b"MEMORY", b"USAGE", b"o"], [b"HINCRBY", b"p", b"n", b"1"], [b"MEMORY", b"USAGE", b"p"], [b"HGET", b"p", b"f"]):
                both(*call)
            x, y = ask(0, b"EXEC"), ask(1, b"EXEC")
            assert [x[0], x[2], x[4]] == [y[0], y[2], y[4]], (verb, x, y)
            both(b"HGETALL", b"p")
            both(b"TYPE", b"o")
            both(b"DEL", b"o", b"p")
        for word in (b"1b", b"x", b"0"):
            both(b"DEBUG", b"quicklist-packed-threshold", word)
        for verb, *pair in ([b"SET"], [b"RPUSH"], [b"SADD"], [b"HSET", b"f"], [b"ZADD", b"1"]):
            for size in (1, 1000, 100000):
                both(verb, b"o", *pair, b"v" * size)
                used = int(ask(0, b"MEMORY", b"USAGE", b"o", b"SAMPLES", b"0")[1:])
                assert size < used < 3 * size + 500, (verb, size, used)
                both(b"DEL", b"o")
        print(f"{len(known)} commands known, {options.count} requests for their keys agree")
    finally:
        ours.close()
        theirs.close()


if __name__ == "__main__":
    main()
