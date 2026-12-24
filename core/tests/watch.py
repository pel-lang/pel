import argparse
import shutil
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from cache import Replies, Server, encode, unused

HASH = "hset H f1 v1 f2 v2"
DATED = [HASH, "hpexpire H 1000000 fields 1 f1"]
LIST = "rpush L e1 e2 e3"
LISTS = [LIST, "rpush M g1 g2"]
SET = "sadd S a1 a2 a3"
SETS = [SET, "sadd U a2 b2"]
SORTED = "zadd Z 1 m1 2 m2 3 m3"
SORTEDS = [SORTED, "zadd Y 5 n1"]
STREAM = ["xadd X 1-1 fx vx", "xadd X 2-2 fy vy", "xgroup create X G 0"]
READ = [*STREAM, "xreadgroup group G C count 5 streams X >"]
GEO = "geoadd P 13.4 52.5 berlin 2.35 48.85 paris"
TEXT = "set T 10"
EXAMPLES = [
    ([], "append T v"), ([TEXT], "append T v"), ([], "setrange T 2 v"), ([], "setbit T 7 1"), ([TEXT], "incr T"), ([TEXT], "decr T"),
    ([TEXT], "incrby T 5"), ([TEXT], "decrby T 5"), ([TEXT], "incrbyfloat T 1.5"), ([], "set T v"), ([TEXT], "set T v xx keepttl"), ([], "setnx T v"),
    ([TEXT], "setnx T v"), ([], "setex T 1000 v"), ([], "psetex T 100000 v"), ([TEXT], "getset T v"), ([TEXT], "getdel T"), ([TEXT], "getex T ex 1000"),
    ([TEXT], "getex T"), ([TEXT], "delex T"), ([TEXT], "delex T ifeq 10"), ([TEXT], "delex T ifeq 11"), ([], "mset T v1 V v2"), ([], "msetnx T v1 V v2"),
    ([TEXT], "msetnx T v1 V v2"), ([], "msetex 2 T v1 V v2 ex 1000"), ([TEXT], "del T V"), ([TEXT], "unlink T V"), ([TEXT], "rename T V"), ([TEXT], "renamenx T V"),
    ([TEXT, "set V 1"], "renamenx T V"), ([TEXT], "copy T V"), ([TEXT, "set V 1"], "copy T V replace"), ([TEXT], "expire T 1000"), ([TEXT], "expire T 1000 xx"),
    ([TEXT], "pexpire T 1000000"), ([TEXT], "expireat T 4000000000"), ([TEXT], "pexpireat T 4000000000000"), ([TEXT], "expire T 0"), (["set T 1 ex 1000"], "persist T"),
    ([TEXT], "persist T"), ([TEXT], "bitop not V T"), ([TEXT], "bitfield T set u8 0 5"), ([TEXT], "bitfield T get u8 0"), ([TEXT], "touch T"), ([], "pfadd Q a b"),
    (["pfadd Q a b"], "pfadd Q a"), (["pfadd Q a"], "pfmerge R Q"), (["pfadd Q a"], "pfcount Q"), ([], HASH), ([HASH], "hsetnx H f3 v3"), ([HASH], "hsetnx H f1 v3"),
    ([], "hmset H f1 v1"), ([], "hincrby H f1 5"), ([], "hincrbyfloat H f1 1.5"), ([HASH], "hdel H f1 f9"), ([HASH], "hdel H f9"),
    ([HASH], "hexpire H 1000 fields 2 f1 f9"), ([HASH], "hpexpire H 1000000 fields 1 f1"), ([HASH], "hexpireat H 4000000000 fields 1 f1"),
    ([HASH], "hpexpireat H 4000000000000 fields 1 f1"), ([HASH], "hpexpire H 0 fields 1 f1"), (DATED, "hpersist H fields 1 f1"), ([HASH], "hpersist H fields 1 f1"),
    ([HASH], "hgetdel H fields 1 f1"), ([HASH], "hgetdel H fields 1 f9"), ([HASH], "hgetex H ex 1000 fields 1 f1"), (DATED, "hgetex H persist fields 1 f1"),
    ([HASH], "hgetex H fields 1 f1"), ([], "hsetex H ex 1000 fields 1 f1 v1"), ([], "lpush L e1 e2"), ([], "rpush L e1 e2"), ([LIST], "lpushx L e4"), ([LIST], "rpushx L e4"),
    ([], "lpushx L e4"), ([LIST], "lpop L"), ([LIST], "rpop L 2"), ([LIST], "ltrim L 1 1"), ([LIST], "ltrim L 0 -1"), ([LIST], "lset L 0 e9"), ([LIST], "linsert L before e2 e9"),
    ([LIST], "linsert L before e8 e9"), ([LIST], "lrem L 0 e2"), ([LIST], "lrem L 0 e8"), (LISTS, "lmove L M left right"), ([LIST], "lmove L L left right"), (LISTS, "rpoplpush L M"),
    (LISTS, "lmpop 2 L M left"), (["rpush M g1"], "lmpop 2 L M left"), (LISTS, "blpop L M 0"), (["rpush M g1"], "blpop L M 0"), (LISTS, "brpop L M 0"), (LISTS, "blmove L M left right 0"),
    (LISTS, "brpoplpush L M 0"), (LISTS, "blmpop 0 2 L M right count 2"), (["rpush M g1"], "blmpop 0 2 L M right"), ([], "sadd S a1 a2"), ([SET], "sadd S a1"), ([SET], "srem S a1 a9"), ([SET], "srem S a9"),
    ([SET], "spop S"), ([SET], "spop S 9"), (SETS, "smove S U a1"), (SETS, "smove S U a9"), (SETS, "smove S U a2"), (SETS, "sinterstore D S U"), (SETS, "sunionstore D S U"), (SETS, "sdiffstore D S U"),
    ([SET, "set D 1"], "sinterstore D S N"), ([SET], "sinterstore D S N"), ([], SORTED), ([SORTED], "zadd Z 1 m1"), ([SORTED], "zadd Z nx 9 m1"), ([SORTED], "zincrby Z 1 m1"), ([SORTED], "zrem Z m1 m9"),
    ([SORTED], "zrem Z m9"), ([SORTED], "zpopmin Z"), ([SORTED], "zpopmax Z 2"), (SORTEDS, "zmpop 2 Z Y min"), (["zadd Y 5 n1"], "zmpop 2 Z Y min"), (SORTEDS, "bzpopmin Z Y 0"),
    (["zadd Y 5 n1"], "bzpopmin Z Y 0"), (SORTEDS, "bzpopmax Z Y 0"), (SORTEDS, "bzmpop 0 2 Z Y max count 1"), (["zadd Y 5 n1"], "bzmpop 0 2 Z Y max"), (SORTEDS, "zunionstore D 2 Z Y weights 2 3"),
    (SORTEDS, "zinterstore D 2 Z Y"), (SORTEDS, "zdiffstore D 2 Z Y"), ([SORTED], "zrangestore D Z 0 -1"), ([SORTED], "zremrangebyrank Z 0 0"), ([SORTED], "zremrangebyscore Z 1 1"),
    ([SORTED], "zremrangebylex Z [m1 [m1"), ([SORTED], "zremrangebyscore Z 8 9"), ([], GEO), ([GEO], "geosearchstore D P frommember berlin byradius 2000 km"),
    ([GEO], "georadius P 13 52 2000 km store D"), ([GEO], "georadius P 13 52 2000 km"), ([GEO], "georadiusbymember P berlin 2000 km store D"), ([LIST], "sort L alpha store D"), ([LIST], "sort L alpha"),
    ([], "xadd X 1-1 fx vx"), (STREAM, "xdel X 1-1"), (STREAM, "xdel X 9-9"), (STREAM, "xtrim X maxlen 1"), (STREAM, "xtrim X maxlen 9"), (STREAM, "xsetid X 9-9"), (STREAM, "xgroup create X K 0"),
    ([], "xgroup create X K 0 mkstream"), (STREAM, "xgroup destroy X G"), (STREAM, "xgroup setid X G 0"), (STREAM, "xgroup createconsumer X G C"), (READ, "xgroup delconsumer X G C"),
    (STREAM, "xreadgroup group G C streams X >"), (STREAM, "xreadgroup group G C noack streams X >"), (READ, "xreadgroup group G C streams X 0"), (READ, "xack X G 1-1"), (READ, "xackdel X G ids 1 1-1"),
    (STREAM, "xdelex X ids 1 1-1"), (READ, "xclaim X G E 0 1-1"), (READ, "xautoclaim X G E 0 0"), (STREAM, "xcfgset X idmp-duration 200"), ([TEXT], "flushdb"), ([TEXT], "flushall"),
    ([TEXT, "set V 1"], "eval return(redis.call('incr',KEYS[1])) 2 T V"), ([TEXT], "eval return(redis.call('get',KEYS[1])) 1 T"), ([HASH], "eval return(redis.call('hexpire','H',99,'fields',1,ARGV[1])) 0 f1"),
    ([TEXT, "set V 1"], "script flush"), (["pfadd Q a"], "pfdebug todense Q"), ([LIST, "set D 1"], "sort L by store store D"), (SORTEDS, "bzmpop 0 2 Z Y min count 2"),
    (["set L 1", "rpush M g1"], "blpop L M 0"), ([GEO], "georadius P 13 52 2000 km storedist D"), ([HASH], "hexpire H 1000 nx fields 1 f1"), ([], "msetex 1 T v1 xx px 1000"), ([], "restore T 0 DUMPED"), ([TEXT], "restore T 0 DUMPED replace"),
]
ONE = "hset H f1 v1"
SOON = [HASH, "hpexpire H 20 fields 1 f1"]
GONE = [
    ([], "hsetex H ex 0 fields 1 f1 v1"), ([HASH], "hsetex H ex 0 fields 1 f1 v1"), ([ONE], "hsetex H ex 0 fields 1 f1 v1"), ([], "hsetex H pxat 1 fields 1 f1 v1"),
    ([HASH], "hsetex H exat 1 fields 1 f1 v1"), ([ONE], "hsetex H fxx exat 1 fields 1 f1 v1"), ([HASH], "hsetex H fnx exat 1 fields 1 f3 v1"), ([HASH], "hexpire H 0 fields 1 f1"),
    ([ONE], "hexpire H 0 fields 1 f1"), ([HASH], "hexpire H 0 fields 1 f9"), ([HASH], "hexpireat H 1 fields 1 f1"), ([ONE], "hpexpireat H 1 fields 1 f1"),
    ([ONE], "hgetdel H fields 1 f1"), ([HASH], "hgetex H exat 1 fields 1 f1"), ([ONE], "hgetex H pxat 1 fields 1 f1"), ([HASH], "hdel H f1 f2"),
    ([TEXT], "getex T exat 1"), ([TEXT], "getex T pxat 1"), ([TEXT], "set T v exat 1"), ([], "set T v exat 1"), ([], "set T v pxat 1"), ([TEXT], "expire T -1"),
    ([TEXT], "pexpire T 0"), ([TEXT], "expireat T 1"), ([TEXT], "pexpireat T 1"), ([], "msetex 1 T v exat 1"), ([TEXT], "msetex 1 T v pxat 1"), ([TEXT], "restore T 1 DUMPED replace absttl"),
    ([], "restore T 1 DUMPED absttl"), ([TEXT, "set V 1"], "copy T V replace"), (["set T v px 20"], "sleep 60"), (["set T v px 20"], "sleep 60;get T"), (["set T v px 20"], "sleep 60;set T w"),
    (["set T v px 20"], "sleep 60;del T"), (["set T v px 20", "sleep 60"], "get T"), (["set T v px 20", "sleep 60"], "sleep 1"), (["set T v px 20", "sleep 60"], "set T w"),
    (["set T v px 20", "sleep 60"], "del T"), (SOON, "sleep 300"), (SOON, "sleep 300;hget H f1"), (SOON, "sleep 300;hlen H"), (SOON, "sleep 300;hgetall H"), ([ONE, "hpexpire H 20 fields 1 f1"], "sleep 300"),
    ([ONE, "hpexpire H 20 fields 1 f1"], "sleep 300;hget H f1"), ([*SOON, "sleep 300"], "hget H f1"), ([*SOON, "sleep 300"], "hset H f1 w"), ([LIST], "lpop L 3"), ([LIST], "lpop L 0"),
    ([LIST], "ltrim L 5 9"), ([LIST], "lrem L 0 e2"), (["rpush L e1"], "lmove L M left left"), (["rpush L e1"], "rpoplpush L L"), (["rpush L e1"], "lmpop 1 L left"), ([SET], "spop S 3"), ([SET], "srem S a1 a2 a3"),
    (["sadd S a1"], "smove S U a1"), (["sadd S a1", "sadd U a1"], "smove S U b1"), ([SORTED], "zpopmin Z 3"), ([SORTED], "zremrangebyrank Z 0 -1"), ([SORTED], "zrem Z m1 m2 m3"), (STREAM, "xtrim X maxlen 0"),
    (STREAM, "xdel X 1-1 2-2"), ([], "flushall"), ([], "flushdb"), (["set V 1"], "flushall"), (["set V 1", TEXT], "rename V T"), ([TEXT], "rename T T"), ([TEXT], "self set T v"), ([], "self set T v"),
    ([TEXT], "self get T"), ([TEXT], "self del T"), ([TEXT], "set T v;set T 10"), ([TEXT], "del T;set T 10"), ([], "set T 10;del T"), ([LIST], "rpush L e4;rpop L"), ([SET, "sadd D x"], "sinterstore D S N"),
    ([SET], "sort S by nosort store D"), ([], "sort S store D"), (["set D 1"], "sort S store D"), ([TEXT], "eval return(redis.call('expire',KEYS[1],0)) 1 T"), ([TEXT], "eval return(redis.pcall('set',KEYS[1],'v','exat',1)) 1 T"),
    ([HASH], "eval return(redis.call('hexpire',KEYS[1],0,'fields',1,'f1')) 1 H"), ([TEXT], "multi;set T v;discard"), ([TEXT], "multi;set T v;exec"),
]
WAITING = [
    ("blpop L M 0", "rpush M g1"), ("brpop L M 0", "rpush L g1"), ("blmpop 0 2 L M left", "rpush M g1"), ("bzpopmin Z Y 0", "zadd Y 1 n1"), ("bzmpop 0 2 Z Y max", "zadd Z 1 n1"),
    ("blmove L M left right 0", "rpush L g1"), ("brpoplpush L M 0", "rpush L g1"),
]

MORE = {("smove S U a2", "U"), ("sort L by store store D", "store")}


def plain(x):
    if isinstance(x, tuple):
        return x[1]
    return [plain(y) for y in x] if isinstance(x, list) else x


class Pair:
    def __init__(self, server, redis):
        self.sides = []
        for start in ([server], [redis, "--save", ""]):
            port = unused()
            side = Server([*start, "--port", str(port)], port)
            self.sides.append((side, [self.line(side) for _ in range(4)]))
        self.dumped = self.sides[1][1][0]
        self.ask(self.dumped, "set", "T", "dumped")
        self.dumped = self.ask(self.dumped, "dump", "T")

    def line(self, side):
        s = side.connect()
        return s, Replies(s)

    def words(self, text):
        return [self.dumped if x == "DUMPED" else x for x in text.split()]

    def ask(self, line, *args):
        s, read = line
        s.sendall(encode([x if isinstance(x, bytes) else str(x).encode() for x in args]))
        return plain(read.read())

    def step(self, line, text):
        if text.startswith("sleep "):
            return time.sleep(int(text[6:]) / 1000)
        return self.ask(line, *self.words(text))

    def aborted(self, side, before, watched, waits, runs):
        _, (setup, watcher, other, waiter) = self.sides[side]
        self.ask(setup, "flushall")
        for text in before:
            got = self.step(setup, text)
            if str(got)[2:3] == "-":
                sys.exit(f"{text}: {got}")
        if waits:
            waiter[0].sendall(encode([x.encode() for x in waits.split()]))
            while b"blocked_clients:1" not in self.ask(setup, "info", "clients"):
                pass
        self.ask(watcher, "watch", watched)
        for text in runs.split(";"):
            got = self.step(watcher if text.startswith("self ") else other, text.removeprefix("self "))
        if waits:
            waiter[1].read()
        self.ask(watcher, "multi")
        return self.ask(watcher, "exec") == b"*-1", got

    def close(self):
        for side, _ in self.sides:
            side.close()


def crowd(server):
    port, faults = unused(), 0
    side = Server([server, "--port", str(port)], port)
    try:
        socks = [side.connect() for _ in range(3)]
        lines = [(sock, Replies(sock)) for sock in socks]

        def many(who, *requests):
            sock, replies = lines[who]
            got = []
            for at in range(0, len(requests), 500):
                sock.sendall(b"".join(encode(x) for x in requests[at : at + 500]))
                got += [replies.read() for _ in requests[at : at + 500]]
            return got

        def others():
            sock, _ = lines[1]
            for part in parts:
                sock.sendall(part)
                left = 5 * part.count(b"SET")
                while left:
                    left -= len(sock.recv(left))

        rows = [encode([b"SET", b"other:%d" % i, b"v"]) for i in range(400000)]
        parts = [b"".join(rows[at : at + 2000]) for at in range(0, len(rows), 2000)]
        other = b"others"
        for size, exact in ((1, True), (8, True), (20, True), (103, True), (104, True), (105, False), (3000, False)):
            key = b"k" * size
            touch, close = [b"SET", key, b"w"], [b"UNWATCH"]
            crowd = [[b"WATCH", *(b"seat:%d:%d" % (i, j) for j in range(500))] for i in range(40)]
            scenes = {
                "only other keys": ([other], False),
                "other keys, then this one": ([other, [touch]], True),
                "this one, then other keys": ([[touch], other], True),
                "displaced, then written": ([crowd, close, [touch]], True),
                "written, displaced, watched again": ([[touch], crowd, close, [[b"WATCH", key]], close, other], True),
                "written, watched again": ([[touch], [[b"WATCH", key]], close], True),
                "only read": ([[[b"GET", key], [b"SETNX", key, b"x"]]], False),
            }
            for name, (acts, stops) in scenes.items():
                many(0, [b"SET", key, b"v"], [b"WATCH", key])
                for act in acts:
                    if act == other:
                        others()
                    else:
                        many(1, *([act] if act == close else act))
                got = many(0, [b"MULTI"], [b"PING"], [b"EXEC"])[-1]
                stopped = got == b"*-1"
                if stopped != stops and not (stopped and not exact):
                    faults += 1
                    print(f"a key of {size} bytes, {name}: {'stopped' if stopped else 'ran'}")
    finally:
        side.close()
    return faults


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("server")
    parser.add_argument("--all", action="store_true")
    options = parser.parse_args()
    redis = shutil.which("redis-server")
    if not redis:
        sys.exit("redis-server is not installed")
    pair, faults, checks = Pair(options.server, redis), 0, 0
    try:
        ours, theirs = (lines[0] for _, lines in pair.sides)
        shown = {text.split()[0] for _, text in EXAMPLES}
        writes = pair.ask(theirs, "command", "list", "filterby", "aclcat", "write")
        for name in sorted(x.decode() for x in writes):
            got = pair.ask(ours, name)
            if "unknown command" not in str(got) and name not in shown:
                faults += 1
                print(f"no example of {name}")
        for before, waits, runs in [
            *((before, "", runs) for before, runs in [*EXAMPLES, *GONE]),
            *(([], waits, runs) for waits, runs in WAITING),
        ]:
            words = dict.fromkeys(x for x in f"{waits} {runs}".replace(";", " ").split() if x != "DUMPED")
            if "sleep" in runs or "sleep" in str(before):
                words = [x for text in before for x in text.split()[1:2] if x in "THV"]
            for word in words:
                mine, said = pair.aborted(0, before, word, waits, runs)
                want, told = pair.aborted(1, before, word, waits, runs)
                checks += 1
                if mine != want and not (mine and (runs, word) in MORE):
                    faults += 1
                    more = f" while {waits} waits" if waits else ""
                    print(f"{runs}{more}: watching {word}: {'stopped' if mine else 'ran'}, Redis {'stopped' if want else 'ran'} ({said}, {told})"[:230])
    finally:
        pair.close()
    faults += crowd(options.server)
    if faults:
        sys.exit(f"{faults} faults in {checks} checks")
    print(f"{checks} watched words agree, except {len(MORE)} that stop more often")


if __name__ == "__main__":
    main()
