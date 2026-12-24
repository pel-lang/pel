import argparse
import itertools
import random
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from cache import Replies, Server, encode, unused
from storm import bare, content

CALLS = """
append K v|setrange K 2 v|setbit K 7 1|getbit K 7|incr K|decr K|incrby K 5|decrby K 5|incrbyfloat K 1.5|get K|set K v|set K v xx keepttl|set K v get
setnx K v|setex K 1000 v|psetex K 100000 v|getset K v|getdel K|getex K ex 1000|delex K|delex K ifeq 10|digest K|mget K O D|mset K v D w|msetnx K v D w
msetex 1 K v ex 1000|getrange K 0 3|substr K 1 2|strlen K|lcs K K|lcs K D len|bitcount K|bitpos K 1|bitop not D K|bitfield K set u8 0 5|bitfield_ro K get u8 0
del K|unlink K O|exists K O|touch K|type K|rename K D|renamenx K O|copy K D|copy K O replace|expire K 1000|pexpire K 1000000 nx|expireat K 4000000000
pexpireat K 4000000000000|expire K 0|persist K|expiretime K|pexpiretime K|object encoding K|object refcount K|dump K|pfadd K a b|pfcount K|pfmerge D K|pfmerge K D
hset K e1 v e9 w|hsetnx K e1 v|hmset K e8 v|hget K e1|hmget K e1 e9|hgetall K|hkeys K|hvals K|hlen K|hexists K e1|hstrlen K e1|hdel K e1 e9|hincrby K e9 5
hincrbyfloat K e9 1.5|hscan K 0 count 1000|hexpire K 1000 fields 2 e1 e9|hpexpireat K 4000000000000 fields 1 e1|hexpiretime K fields 1 e1|hpersist K fields 1 e1
hgetdel K fields 1 e1|hgetex K ex 1000 fields 1 e1|hsetex K ex 1000 fields 1 e1 v|lpush K e1 e2|rpush K e1 e2|lpushx K e4|rpushx K e4|lpop K|rpop K 2|lpop K 999
llen K|lrange K 0 -1|lrange K 1 2|lindex K 1|lpos K e2|ltrim K 1 1|lset K 0 e9|linsert K before e2 e9|lrem K 0 e2|lmove K D left right|lmove K K left right|rpoplpush K D
lmpop 2 D K left count 2|blpop K D 0.01|brpop D K 0.01|blmove K D left right 0.01|brpoplpush K D 0.01|blmpop 0.01 2 D K right|sadd K e1 e9|srem K e1 e8|sismember K e1
smismember K e1 e9|scard K|smembers K|spop K 999|sscan K 0 count 1000|smove K D e1|smove D K e1|sinter K K|sunion K D|sdiff K D|sintercard 1 K|sinterstore D K K
sunionstore D K|sdiffstore D K D|sunionstore K D|zadd K 1 e1 7 e9|zadd K gt ch 9 e1|zincrby K 1 e1|zrem K e1 e9|zscore K e1|zmscore K e1 e9|zcard K|zcount K 1 2|zrank K e2
zrevrank K e2 withscore|zrange K 0 -1 withscores|zrange K 1 3 byscore|zrangebyscore K 1 2|zrevrange K 0 1|zlexcount K - +|zpopmin K|zpopmax K 2|zmpop 1 K min|bzpopmin K 0.01
bzpopmax D K 0.01|bzmpop 0.01 1 K max|zunion 1 K withscores|zinter 2 K K|zdiff 1 K|zintercard 1 K|zunionstore D 1 K|zinterstore D 2 K K|zdiffstore D 1 K|zrangestore D K 0 -1
zremrangebyrank K 0 0|zremrangebyscore K 1 1|zremrangebylex K [e1 [e1|zscan K 0 count 1000|geoadd K 13.4 52.5 e9|geopos K e1 e9|geodist K e1 e2|geohash K e1
geosearch K fromlonlat 13 52 byradius 2000 km asc|geosearchstore D K fromlonlat 13 52 byradius 2000 km|georadius K 13 52 2000 km asc|georadiusbymember K e1 2000 km asc
sort K alpha|sort K by nosort|sort K alpha store D|sort_ro K alpha desc|xadd K 9-1 f v|xlen K|xrange K - +|xrevrange K + - count 1|xdel K 1-1|xtrim K maxlen 1|xsetid K 900-9
xinfo stream K|xinfo groups K|xinfo consumers K G|xgroup create K H 0|xgroup create K H 0 mkstream|xgroup destroy K G|xgroup setid K G 0|xgroup createconsumer K G C
xgroup delconsumer K G C|xread count 2 streams K 0|xreadgroup group G C count 2 streams K >|xack K G 1-1|xackdel K G ids 1 1-1|xdelex K ids 1 1-1|xpending K G|xpending K G - + 9
xclaim K G E 0 1-1|xautoclaim K G E 0 0|xcfgset K idmp-duration 200|scan 0 count 1000|keys K*|dbsize|randomkey|hrandfield K 999|srandmember K 999|zrandmember K 999
restore D 0 DUMPED|restore K 0 DUMPED replace|debug object K|command getkeys get K|memory usage K samples 0|flushall
"""
LOOSE = "smembers sunion sdiff sinter spop hgetall hkeys hvals hscan sscan zscan scan keys hrandfield srandmember zrandmember"
VAGUE = "randomkey memory debug dump expiretime pexpiretime"
SMALL, LARGE = range(1, 4), range(1, 400)


def filled(kind, some):
    if kind == "text":
        return [["SET", "K", "some text" * len(some)]]
    if kind == "number":
        return [["SET", "K", 10]]
    if kind == "hash":
        return [["HSET", "K", *(x for i in some for x in (f"e{i}", f"v{i}"))]]
    if kind == "dated":
        return [*filled("hash", some), ["HPEXPIREAT", "K", 4000000000000, "FIELDS", 1, "e1"]]
    if kind == "list":
        return [["RPUSH", "K", *(f"e{i}" for i in some)]]
    if kind == "set":
        return [["SADD", "K", *(f"e{i}" for i in some)]]
    if kind == "numbers":
        return [["SADD", "K", *some]]
    if kind == "sorted":
        return [["ZADD", "K", *(x for i in some for x in (i, f"e{i}"))]]
    if kind == "stream":
        rows = [["XADD", "K", f"{i}-1", "f", f"v{i}"] for i in some]
        return [*rows, ["XGROUP", "CREATE", "K", "G", 0], ["XREADGROUP", "GROUP", "G", "C", "COUNT", 2, "STREAMS", "K", ">"]]
    return []


class Side:
    def __init__(self, command, port):
        self.server = Server(command, port)
        self.sock = self.server.connect()
        self.replies = Replies(self.sock)

    def many(self, calls):
        rows = [[x if isinstance(x, bytes) else str(x).encode() for x in call] for call in calls]
        self.sock.sendall(b"".join(encode(row) for row in rows))
        return [self.replies.read() for _ in rows]

    def ask(self, args):
        return self.many([args])[0]


def tidy(call, reply):
    name, text = call[0], str(reply)
    if name in VAGUE.split():
        return text[2:6] == "-ERR"
    if "-ERR" in text or "-WRONGTYPE" in text:
        return text
    if name in LOOSE.split() or "nosort" in call:
        return sorted(str(x) for x in flat(bare(reply)))
    if call[:2] == ["xinfo", "stream"]:
        rows = dict(zip(map(str, bare(reply)[::2]), reply[1::2], strict=True))
        return {k: v for k, v in rows.items() if "radix" not in k}
    if name in ("xinfo", "xpending"):
        return len(reply)
    return reply


def flat(x):
    return [z for y in x for z in flat(y)] if isinstance(x, list) else [x]


def ways(call, way):
    spy = ["MEMORY", "USAGE", "O"]
    if way == "plain":
        return [spy, call, spy]
    if way == "multi":
        return [["MULTI"], spy, ["HGET", "O", "a"], spy, call, spy, ["HGET", "O", "b"], ["EXEC"]]
    body = "local spy = function() return redis.call('MEMORY', 'USAGE', 'O') end; local a = spy(); local one = redis.call('HGET', 'O', 'a'); spy(); "
    body += "local got = redis.pcall(unpack(ARGV)); spy(); if redis.call('TYPE', 'O').ok == 'hash' then return {one, got, redis.call('HGET', 'O', 'b')} end; return {one, got}"
    return [["EVAL", body, 0, *call]]


def read(call, way, got):
    if way == "plain":
        return tidy(call, got[1])
    inner = got[-1]
    if not isinstance(inner, list):
        return str(inner)
    if way == "multi":
        return [inner[1], tidy(call, inner[3]), inner[5]]
    return [inner[0], tidy(call, inner[1]) if len(inner) > 1 else None, *inner[2:]]


def main():
    p = argparse.ArgumentParser()
    p.add_argument("server")
    p.add_argument("--seed", type=int, default=1)
    p.add_argument("--count", type=int, default=2500)
    options = p.parse_args()
    calls = [row.split() for row in CALLS.replace("\n", "|").split("|") if row]
    kinds = ["text", "number", "hash", "dated", "list", "set", "numbers", "sorted", "stream", "none"]
    cases = list(itertools.product(calls, kinds, (SMALL, LARGE), ("plain", "multi", "eval")))
    random.Random(options.seed).shuffle(cases)
    port, other = unused(), unused()
    redis = ["redis-server", "--port", str(other), "--save", "", "--appendonly", "no", "--enable-debug-command", "yes"]
    sides = [Side([options.server, "--port", str(port)], port), Side(redis, other)]
    wrong = 0
    try:
        sides[1].ask(["SET", "D", "moved"])
        dumped = sides[1].ask(["DUMP", "D"])[1]
        for call, kind, some, way in cases[: options.count or None]:
            if way == "eval" and call[0] in ("debug", "command") or way == "multi" and call[0] == "debug":
                continue
            words = [dumped if x == "DUMPED" else x for x in call]
            start = [["FLUSHALL"], ["HSET", "O", "a", "1", "b", "2"], ["SADD", "D", "e1", "d2"], *filled(kind, some)]
            out = []
            for side in sides:
                side.many(start)
                got = side.many(ways(words, way))
                left = {name: content(side.ask, name.encode()) for name in ("K", "O", "D")}
                left = {k: (v[0], v[1], v[2] > 0, [x // 4000 if x > 0 else x for x in v[3]]) for k, v in left.items()}
                out.append((read(words, way, got), left))
            if out[0] != out[1]:
                wrong += 1
                if wrong <= 25:
                    print(" ".join(call), kind, len(some), way, str(out[0])[:260], "| redis", str(out[1])[:260])
    finally:
        for side in sides:
            side.server.close()
    if wrong:
        sys.exit(f"{wrong} cases differ")
    print(f"{len(calls)} commands on {len(kinds)} types: {options.count or len(cases)} cases agree")


if __name__ == "__main__":
    main()
