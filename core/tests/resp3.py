import argparse
import random
import shutil
import sys
import tempfile
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from cache import Replies, Server, case, encode, unused

NAMES = [b"a", b"b", b"none", b"withscores"]
PARTS = [b"", b"1", b"2", b"withscores", b"x" * 12, b"y" * 130, b"z" * 5000, b"\r\n", b"*2\r\n$-1\r\n", b"$-1", b"_"]
SCORES = [b"1", b"-2.5", b"3e40", b"inf", b"-inf", b"0.1", b"17179869184", b"3.0000000000000004"]

MOVING = {b"idle", b"inactive", b"seen-time", b"active-time", b"radix-tree-keys", b"radix-tree-nodes"}


def steady(name, value):
    if name[1] in MOVING:
        return type(value)
    if name[1] == b"pending" and value[0] == "*":
        return [(kind, row[:-2], row[-1]) for kind, row in value[1]]
    return value


class Typed(Replies):
    def read(self):
        line = self.line()
        kind, rest = line[:1], line[1:]
        if kind in b"$=":
            n = int(rest)
            if n < 0:
                return "old nil"
            while len(self.data) < n + 2:
                self.fill()
            text, self.data = self.data[:n], self.data[n + 2 :]
            return kind.decode(), text
        if kind == b"%":
            pairs = [(self.read(), self.read()) for _ in range(int(rest))]
            return "%", sorted((repr(k), repr(steady(k, v))) for k, v in pairs)
        if kind == b"~":
            return "~", sorted(repr(self.read()) for _ in range(int(rest)))
        if kind in b"*>":
            return (kind.decode(), [self.read() for _ in range(int(rest))]) if rest != b"-1" else "old nil"
        assert kind in b"+-:,_#(", line
        return line


def command(rng):
    pick, some = rng.choice, rng.randrange
    hash, group, list, sort, text = (k + pick(NAMES) for k in (b"h:", b"s:", b"l:", b"z:", b"t:"))
    part, score = pick(PARTS), pick(SCORES)
    low, high = b"%d" % (some(7) - 3), b"%d" % (some(9) - 3)
    more = pick(((), (b"withscores",), (b"WITHSCORES",)))
    two = (b"2", b"z:" + pick(NAMES), b"z:" + pick(NAMES))
    stream = b"x:" + pick((b"a", b"b"))
    return pick((
        lambda: (b"hset", hash, part, pick(PARTS)),
        lambda: (b"hdel", hash, part),
        lambda: (b"hgetall", hash),
        lambda: (b"hmget", hash, part, pick(PARTS)),
        lambda: (b"hget", hash, part),
        lambda: (b"hkeys", b"h:empty"),
        lambda: (b"sadd", group, part, pick(PARTS)),
        lambda: (b"srem", group, part),
        lambda: (b"smembers", group),
        lambda: (pick((b"sinter", b"sunion", b"sdiff")), group, b"s:" + pick(NAMES)),
        lambda: (b"spop", group, b"100"),
        lambda: (b"smismember", group, part, b"1"),
        lambda: (b"rpush", list, part, pick(PARTS)),
        lambda: (b"lrange", list, low, high),
        lambda: (b"lpop", list, *pick(((), (b"2",)))),
        lambda: (b"lpos", list, part),
        lambda: (b"lmpop", b"2", list, b"l:" + pick(NAMES), b"left"),
        lambda: (b"zadd", sort, score, part, pick(SCORES), pick(PARTS)),
        lambda: (b"zadd", sort, *pick(((), (b"nx",))), b"incr", b"1", part),
        lambda: (b"zincrby", sort, b"1.5", part),
        lambda: (b"zscore", sort, part),
        lambda: (b"zmscore", sort, part, pick(PARTS)),
        lambda: (pick((b"zrank", b"zrevrank")), sort, part, *pick(((), (b"withscore",)))),
        lambda: (b"zrange", sort, low, high, *more),
        lambda: (b"zrevrange", sort, low, high, *more),
        lambda: (b"zrange", sort, b"-inf", b"+inf", b"byscore", *more, b"limit", b"0", b"3"),
        lambda: (b"zrangebyscore", sort, b"-inf", b"5", *more),
        lambda: (b"zrevrangebyscore", sort, b"5", b"-inf", *more),
        lambda: (b"zrangebylex", sort, b"-", b"+"),
        lambda: (pick((b"zunion", b"zinter")), *two, *more),
        lambda: (b"zdiff", *two, *more),
        lambda: (pick((b"zpopmin", b"zpopmax")), sort, *pick(((), (b"0",), (b"2",)))),
        lambda: (b"zmpop", *two, pick((b"min", b"max")), b"count", b"2"),
        lambda: (b"set", text, part, *pick(((), (b"nx",), (b"xx", b"get")))),
        lambda: (b"lcs", text, b"t:" + pick(NAMES), *pick(((), (b"len",), (b"idx",), (b"IDX", b"withmatchlen")))),
        lambda: (b"bitfield", text, b"overflow", b"fail", b"incrby", b"u2", b"0", b"1", b"get", b"u8", b"0"),
        lambda: (b"sort", list, b"by", b"nosort", b"get", b"t:*", b"get", b"#"),
        lambda: (b"geoadd", b"g", *pick(((b"13.5", b"38.1", b"a"), (b"15.08", b"37.5", b"b"), (b"-70", b"-33.4", b"c")))),
        lambda: (b"geopos", b"g", pick(PARTS), b"a", b"none"),
        lambda: (b"geosearch", b"g", b"fromlonlat", b"15", b"37", b"byradius", pick((b"1", b"200", b"20000")), b"km", b"asc",
                 *pick(((), (b"withdist",), (b"withcoord",), (b"withcoord", b"withhash", b"withdist")))),
        lambda: (b"georadius", b"g", b"15", b"37", b"20000", b"km", b"desc", *pick(((), (b"withcoord",), (b"withdist", b"withcoord")))),
        lambda: (b"mget", text, b"t:none", hash),
        lambda: (b"get", pick((text, hash))),
        lambda: (b"getdel", text),
        lambda: (b"incrbyfloat", b"t:float", b"0.5"),
        lambda: (b"object", b"encoding", b"none"),
        lambda: (b"type", hash),
        lambda: (b"nosuch", part),
        lambda: (b"xadd", stream, b"%d-*" % some(4000), part, pick(PARTS)),
        lambda: (b"xadd", stream, b"%d-*" % some(4000), part, pick(PARTS)),
        lambda: (b"xrange", stream, b"-", b"+", b"count", b"3"),
        lambda: (b"xread", b"count", b"2", b"streams", stream, b"x:b", b"0", pick((b"0", b"$"))),
        lambda: (b"del", stream),
        lambda: (b"xgroup", b"create", stream, pick((b"g", b"name")), pick((b"0", b"$")), *pick(((), (b"mkstream",)))),
        lambda: (b"xgroup", b"createconsumer", stream, b"g", pick((b"c", b"groups"))),
        lambda: (b"xreadgroup", b"group", pick((b"g", b"name")), pick((b"c", b"consumers")), b"count", b"2", b"streams", stream, b">"),
        lambda: (b"xadd", stream, b"%d-*" % some(4000), b"name", b"groups", b"consumers", b"1"),
        lambda: (b"xinfo", b"stream", stream, *pick(((), (b"full",), (b"FULL", b"count", b"1"), (b"full", b"count", b"0")))),
        lambda: (b"xinfo", b"groups", stream),
        lambda: (b"xinfo", b"consumers", stream, pick((b"g", b"name", b"none"))),
        lambda: (pick((b"blpop", b"brpop")), list, b"0.001"),
        lambda: (pick((b"bzpopmin", b"bzpopmax")), sort, b"0.001"),
        lambda: (b"bzmpop", b"0.001", *two, pick((b"min", b"max"))),
        lambda: (b"hello", b"3", part[:9].strip(b"\r\n") or b"x"),
    ))()


def main():
    options = argparse.ArgumentParser()
    options.add_argument("server")
    options.add_argument("--seconds", type=float, default=5)
    options.add_argument("--seed", type=int, default=1)
    options = options.parse_args()
    redis = shutil.which("redis-server")
    if not redis:
        sys.exit("redis-server is not installed")
    rng = random.Random(options.seed)
    with tempfile.TemporaryDirectory() as work:
        port, other = unused(), unused()
        ours = Server([options.server, "--port", str(port)], port)
        theirs = Server([redis, "--port", str(other), "--save", "", "--dir", work], other)
        try:
            pairs = []
            for server in (ours, theirs):
                s = server.connect()
                r = Typed(s)
                s.sendall(encode((b"HELLO", b"3")))
                assert r.read()[0] == "%"
                pairs.append((s, r))
            count, until = 0, time.time() + options.seconds
            while time.time() < until:
                batch = [command(rng) for _ in range(rng.choice((1, 1, 5, 40)))]
                if rng.random() < 0.3:
                    batch = [(b"multi",), *batch, (b"exec",)]
                batch = [(case(rng, args[0]), *args[1:]) for args in batch]
                data = b"".join(map(encode, batch))
                for s, _ in pairs:
                    s.sendall(data)
                for args in batch:
                    a, b = (r.read() for _, r in pairs)
                    if a != b:
                        raise SystemExit(f"{args}: {str(a)[:600]} instead of {str(b)[:600]} (seed {options.seed}, after {count})")
                    count += 1
        finally:
            ours.close()
            theirs.close()
    print(f"{count} replies of the third protocol agree")


if __name__ == "__main__":
    main()
