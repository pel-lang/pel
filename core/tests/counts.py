import argparse
import random
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from cache import Replies, Server, encode, unused

KEYS = [b"text", b"list", b"set", b"hash", b"zset", b"stream", b"none"]
FIXED = [
    [b"SET", b"text", b"1"], [b"RPUSH", b"list", b"a", b"b"], [b"SADD", b"set", b"a"], [b"HSET", b"hash", b"a", b"1"],
    [b"ZADD", b"zset", b"1", b"a"], [b"XADD", b"stream", b"*", b"a", b"1"],
]
SHAPES = [
    [b"GET", 0], [b"get", 0], [b"SET", 0, b"7"], [b"LPUSH", 0, b"x"], [b"SADD", 0, b"x"], [b"HGETALL", 0], [b"ZINCRBY", 0, b"1", b"a"], [b"INCR", 0],
    [b"ZREVRANGEBYSCORE", 0, b"9", b"1"], [b"GEORADIUSBYMEMBER_RO", 0, b"a", b"1", b"m"], [b"OBJECT", b"ENCODING", 0], [b"object", b"nothing", 0],
    [b"XGROUP", b"CREATE", 0, b"g", b"$"], [b"XGROUP", b"CREATECONSUMER", 0, b"g", b"c"], [b"XINFO", b"STREAM", 0], [b"XREADGROUP", b"GROUP", b"no", b"c", b"STREAMS", 0, b">"],
    [b"DEL", 0], [b"EXPIRE", 0, b"100"], [b"TYPE", 0], [b"NOPE", 0], [b"CLIENT", b"GETNAME"], [b"CLIENT", b"nothing"], [b"CONFIG", b"GET", b"port"],
    [b"BLPOP", b"none", b"0.01"], [b"BLPOP", b"list", b"0.01"], [b"PING"], [b"ECHO", b"x"], [b"SCRIPT", b"EXISTS", b"x"], [b"EVALSHA", b"0" * 40, b"0"],
    [b"EVAL", b"return redis.call('get', KEYS[1])", b"1", 0], [b"EVAL", b"return redis.pcall('get', KEYS[1])", b"1", 0],
    [b"EVAL", b"redis.pcall('lpush', KEYS[1], 'x') return 1", b"1", 0], [b"EVAL", b"return redis.error_reply('MINE own words')", b"0"],
    [b"EVAL", b"return redis.call('nope')", b"0"], [b"EVAL", b"nonsense(", b"0"], [b"MULTI"], [b"EXEC"], [b"DISCARD"], [b"WATCH", 0], [b"UNWATCH"],
]


def counts(ask):
    text = ask(b"INFO", b"commandstats", b"errorstats")[1].decode()
    rows = {}
    for line in text.split():
        m = re.fullmatch(r"cmdstat_([^:]+):calls=(\d+),usec=\d+,usec_per_call=[\d.]+,rejected_calls=(\d+),failed_calls=(\d+)", line)
        if m:
            rows[m[1]] = tuple(map(int, m.groups()[1:]))
        m = re.fullmatch(r"(errorstat_[^:]+):count=(\d+)", line)
        if m:
            rows[m[1]] = int(m[2])
    return rows


def main():
    parser = argparse.ArgumentParser(description="Compare the counters of commands and errors with redis-server")
    parser.add_argument("server")
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--rounds", type=int, default=400)
    options = parser.parse_args()
    rng, port, other = random.Random(options.seed), unused(), unused()
    ours = Server([options.server, "--port", str(port), "--memory", "0"], port)
    theirs = Server(["redis-server", "--port", str(other), "--save", "", "--appendonly", "no"], other)
    try:
        socks = [ours.connect(), theirs.connect()]
        replies = [Replies(s) for s in socks]

        def ask(which, *args):
            socks[which].settimeout(20)
            socks[which].sendall(encode(args))
            return replies[which].read()

        def compare(done):
            a, b = (counts(lambda *args, i=i: ask(i, *args)) for i in (0, 1))
            wrong = {x: (a.get(x), b.get(x)) for x in a.keys() | b.keys() if a.get(x) != b.get(x)}
            assert not wrong, f"{wrong} after {done} (seed {options.seed}), ours first"

        total = 0
        for _ in range(options.rounds):
            for i in (0, 1):
                ask(i, b"DISCARD")
                ask(i, b"FLUSHALL")
                for args in FIXED:
                    ask(i, *args)
                assert ask(i, b"CONFIG", b"RESETSTAT") == b"+OK"
            done = []
            for _ in range(rng.randrange(1, 12)):
                args = [x if isinstance(x, bytes) else rng.choice(KEYS) for x in rng.choice(SHAPES)]
                if rng.random() < 0.15:
                    args = args[: rng.randrange(1, len(args) + 1)]
                done.append(b" ".join(args).decode())
                for i in (0, 1):
                    ask(i, *args)
            for i in (0, 1):
                ask(i, b"DISCARD")
            compare(done)
            total += len(done)
        for step in ([b"SCRIPT", b"FLUSH"], [b"SCRIPT", b"LOAD", b"return 1"], [b"SCRIPT", b"LOAD", b"return 2"], [b"SCRIPT", b"LOAD", b"return 2"],
                     [b"FUNCTION", b"LOAD", b"#!lua name=one\nredis.register_function('f', function() end) redis.register_function('g', function() end)"], [b"SCRIPT", b"FLUSH"],
                     [b"SCRIPT", b"LOAD", b"return 3"], [b"FCALL", b"f", b"0"], [b"FUNCTION", b"FLUSH"]):
            told = []
            for i in (0, 1):
                ask(i, *step)
                text = ask(i, b"INFO", b"memory")[1].decode()
                told.append({x: re.search(rf"^{x}:(\d+)", text, re.M)[1] for x in ("number_of_cached_scripts", "number_of_functions", "number_of_libraries", "lazyfree_pending_objects")})
            assert told[0] == told[1], (step, told)
        for words in ([], [b"all"], [b"default"], [b"cluster"], [b"everything"], [b"stats", b"cluster"]):
            told = [[x for x in ask(i, b"INFO", *words)[1].decode().split("\r\n") if x[:1] == "#" or x[:8] == "cluster_"] for i in (0, 1)]
            known = {x for x in told[0]}
            assert told[0] == [x for x in told[1] if x in known] and "# Cluster" in known, (words, told)
        for i in (0, 1):
            ask(i, b"CONFIG", b"RESETSTAT")
        for k in range(140):
            for i in (0, 1):
                ask(i, b"EVAL", b"return redis.error_reply(ARGV[1])", b"0", b"KIND%d text" % k)
        compare(["many kinds of errors"])
        print(f"{total} commands and 140 kinds of errors are counted as in redis-server")
    finally:
        ours.close()
        theirs.close()


if __name__ == "__main__":
    main()
