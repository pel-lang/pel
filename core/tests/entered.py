import argparse
import itertools
import random
import re
import shutil
import sys
import tempfile
import time
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
import cache
import containers
import crossed
import storm
from storm import Line, Side, Wrong, brief, differ, picture

FIXED = """
XADD x1 1-1 a b|XGROUP CREATE x1 g 0|XREADGROUP GROUP g c1 STREAMS x1 >|XTRIM x1 MINID 99|XDELEX x1 DELREF IDS 1 1-1
XADD x1 1-1 a b|XGROUP CREATE x1 g 0|XREADGROUP GROUP g c1 STREAMS x1 >|XDELEX x1 KEEPREF IDS 1 1-1|XDELEX x1 DELREF IDS 1 1-1
XADD x1 1-1 a b|XGROUP CREATE x1 g 0|XREADGROUP GROUP g c1 STREAMS x1 >|XDEL x1 1-1|XDELEX x1 ACKED IDS 1 1-1|XACKDEL x1 g DELREF IDS 1 1-1
XADD x1 1-1 a b|XGROUP CREATE x1 g 0|XGROUP CREATE x1 h 0|XREADGROUP GROUP g c1 STREAMS x1 >|XREADGROUP GROUP h c1 STREAMS x1 >|XDEL x1 1-1|XACKDEL x1 g DELREF IDS 1 1-1
XADD x1 1-1 a b|XGROUP CREATE x1 g 0|XGROUP CREATE x1 h 0|XREADGROUP GROUP h c1 STREAMS x1 >|XACKDEL x1 g DELREF IDS 1 1-1|XACKDEL x1 h ACKED IDS 1 1-1
XADD x1 1-1 a b|XGROUP CREATE x1 g 0|XREADGROUP GROUP g c1 STREAMS x1 >|XDEL x1 1-1|XCLAIM x1 g c2 0 1-1
XADD x1 1-1 a b|XGROUP CREATE x1 g 0|XREADGROUP GROUP g c1 STREAMS x1 >|XDEL x1 1-1|XCLAIM x1 g c2 0 1-1 JUSTID
XADD x1 1-1 a b|XGROUP CREATE x1 g 0|XREADGROUP GROUP g c1 STREAMS x1 >|XTRIM x1 MAXLEN 0|XAUTOCLAIM x1 g c2 0 0
XADD x1 1-1 a b|XGROUP CREATE x1 g 0|XREADGROUP GROUP g c1 STREAMS x1 >|XTRIM x1 MAXLEN 0|XAUTOCLAIM x1 g c2 0 0 JUSTID
XADD x1 1-1 a b|XGROUP CREATE x1 g $|XREADGROUP GROUP g c1 STREAMS x1 >|XREADGROUP GROUP g c2 STREAMS x1 0|XCLAIM x1 g c3 0 5-5|XAUTOCLAIM x1 g c4 0 0
XADD x1 1-1 a b|XGROUP CREATE x1 g 0|XCLAIM x1 g c1 0 1-1 LASTID 1-1|XCLAIM x1 g c1 0 0-9 FORCE LASTID 7-7
XADD x1 1-1 a b|XGROUP CREATE x1 g 0|XREADGROUP GROUP g c1 STREAMS x1 >|XADD x1 MAXLEN 0 DELREF 2-2 a b|XTRIM x1 MINID DELREF 9
XADD x1 1-1 a b|XGROUP CREATE x1 g 0|XREADGROUP GROUP g c1 STREAMS x1 >|XTRIM x1 MAXLEN 0|XTRIM x1 MAXLEN 0 DELREF|XADD x1 MAXLEN 0 DELREF 2-2 a b
HSET w1 a 1 b 2|HGETEX w1 EX 0 FIELDS 1 a|HGETEX w1 PXAT 1 FIELDS 2 a c|HGETDEL w1 FIELDS 2 b c|HGETDEL w1 FIELDS 1 b
HSET w1 a 1 b 2|HGETEX w1 EX 1000 FIELDS 1 a|HGETEX w1 PERSIST FIELDS 1 a|HGETEX w1 PERSIST FIELDS 1 b|HGETEX w1 FIELDS 1 a
HSET w1 a 1|HSETEX w1 EXAT 1 FIELDS 2 a 1 b 2|HSETEX w1 PXAT 1 FIELDS 1 b 2|HEXPIRE w1 0 FIELDS 1 a|HPERSIST w1 FIELDS 1 a
SET s v|GETEX s EXAT 1|SET s v|GETEX s PX 100000|GETEX s PERSIST|GETEX s PERSIST|GETEX s|GETDEL s|GETDEL s
RPUSH l a b c|PERSIST l|EXPIRE l 100|PERSIST l|LINSERT l BEFORE b z|LMPOP 1 l LEFT|RPOPLPUSH l l|LPOP l 0|LPOP l 5|LPOP l 5
SET s v|PEXPIRE s 1|SLEEP|GET s|SET s v|PEXPIRE s 1|SLEEP|SETNX s w|RPUSH l a|PEXPIRE l 1|SLEEP|RPUSH l b|LPUSHX l c
HSET w1 a 1 b 2|HPEXPIRE w1 1 FIELDS 1 a|SLEEP|HGET w1 a|HSETNX w1 a 3|HPEXPIRE w1 1 FIELDS 2 a b|SLEEP|HLEN w1|HSET w1 c 1
XADD x1 1-1 a b|PEXPIRE x1 1|SLEEP|XGROUP CREATE x1 g 0|XGROUP CREATE x1 g 0 MKSTREAM|XGROUP CREATECONSUMER x1 g c1|XGROUP CREATECONSUMER x1 g c1
SADD s a|SPOP s 0|SPOP s 5|SPOP s 5|SADD s a|SMOVE s s a|SMOVE s t b|SMOVE s t a|RPUSH l a b|LTRIM l 0 -1|LREM l 0 z|LTRIM l 5 9|LTRIM l 5 9
SET s v|SET s w NX|SET s w XX GET|SET s w IFEQ q|DELEX s IFEQ q|DELEX s IFEQ w|MSETNX a 1 b 2|MSETNX a 1 c 2|RENAMENX a b|COPY a b|COPY a b REPLACE
SETBIT s 100 0|SETRANGE s 0 abc|APPEND s x|SETRANGE t 5 x|PFADD p|PFADD p|PFADD p a|PFADD p a|PFMERGE p|PFMERGE q p|PFCOUNT p
ZADD z 1 a|ZADD z NX 5 a|ZADD z GT 0 a|ZADD z XX 1 b|ZADD z 1 a|ZINCRBY z 0 a|ZREM z q|ZPOPMIN z 0|ZPOPMIN z 5|SORT none STORE z|ZUNIONSTORE z 1 none
"""
MUST = """
XDELEX XACKDEL XCLAIM XAUTOCLAIM XREADGROUP XGROUP XTRIM XADD XDEL XACK XSETID HGETEX HGETDEL HSETEX HEXPIRE HPEXPIRE HPERSIST HSET HDEL
GETEX GETDEL RESTORE SET SETNX MSETNX SETRANGE SETBIT APPEND INCR BITOP PFADD PFMERGE DEL DELEX EXPIRE PERSIST RENAME RENAMENX COPY LPUSH LPOP LTRIM LREM
LINSERT LMOVE LMPOP RPOPLPUSH SADD SREM SPOP SMOVE SUNIONSTORE ZADD ZINCRBY ZREM ZPOPMIN ZMPOP ZRANGESTORE ZUNIONSTORE ZREMRANGEBYRANK GEOADD
GEOSEARCHSTORE SORT FLUSHALL
""".split()
KINDS = {
    "h": ["hash", "dated"],
    "l": ["list"],
    "r": ["list", "text"],
    "s": ["set", "numbers", "text"],
    "z": ["sorted", "set"],
    "g": ["sorted", "text"],
    "x": ["stream"],
}
WIDE = "hash dated list set sorted stream none text".split()
WAITS = (b"BLPOP", b"BRPOP", b"BLMOVE", b"BRPOPLPUSH", b"BLMPOP", b"BZ")


def words(call):
    return [x if isinstance(x, bytes) else str(x).encode() for x in call]


def fixed():
    for line in FIXED.strip().split("\n"):
        yield [], [words(x.split()) for x in line.split("|")]


def cases(rng):
    calls = [row.split() for row in crossed.CALLS.replace("\n", "|").split("|") if row]
    rows = []
    for call in calls:
        kinds = KINDS.get(call[0][0], ["text", "number"])
        if call[0] in "del unlink rename renamenx copy persist expire sort".split():
            kinds = WIDE
        rows += itertools.product([call], kinds, (crossed.SMALL, crossed.LARGE))
    rng.shuffle(rows)
    for call, kind, some in rows:
        if call[0] in ("debug", "command"):
            continue
        start = [["HSET", "O", "a", "1"], ["SADD", "D", "e1", "d2"]]
        start += crossed.filled(kind, some)
        yield [words(x) for x in start], [words(call), words(call)]


def request(rng):
    made = [containers.request_group, containers.request_stream, storm.dated]
    made += [storm.dated, containers.request_group, lambda r: storm.anything(r, True)]
    while True:
        args = rng.choice(made)(rng)
        if not args[0].upper().startswith(WAITS) and b"BLOCK" not in map(
            bytes.upper, args
        ):
            return args


def close(args):
    out = []
    for x in args:
        if re.fullmatch(rb"x[2-4]", x):
            x = b"x1"
        elif re.fullmatch(rb"[wh][1-3]|small|big", x):
            x = b"w1"
        elif x == b"h" or x.startswith(b"group-"):
            x = b"g"
        elif x.startswith(b"consumer") or x == b"count":
            x = b"c1"
        elif re.fullmatch(rb"\d\d?-(\d|\*)", x):
            ms, seq = x.split(b"-")
            x = b"%d-%s" % (int(ms) % 6, seq)
        elif re.fullmatch(rb"\d\d", x):
            x = b"%d" % (int(x) % 6)
        elif re.fullmatch(rb"f\d+|field:\d+", x):
            x = b"f%d" % (int(re.sub(rb"\D", b"", x)) % 5)
        out.append(x)
    return out


def chance(rng):
    while True:
        near = rng.random() < 0.8
        acts = [request(rng) for _ in range(rng.choice([5, 20, 60]))]
        yield [], [close(x) if near and x[0] != b"EVAL" else x for x in acts]


def mixed(first, second):
    for one in second:
        yield one
        yield from itertools.islice(first, 8)


class Pair:
    def __init__(self, server, work):
        self.server, self.log, self.copy = server, work / "log", work / "copy"
        self.port, self.other = cache.unused(), cache.unused()
        self.side = Side(self.command(self.port, self.log), self.port)
        self.line = Line(self.side)

    def command(self, port, log):
        words = [
            self.server,
            "--port",
            port,
            "--appendonly",
            "yes",
            "--appendfilename",
            log,
        ]
        return [*words, "--appendfsync", "no", "--auto-aof-rewrite-percentage", "0"]

    def size(self):
        return self.log.stat().st_size

    def ask(self, args):
        if args == [b"SLEEP"]:
            return time.sleep(0.003)
        try:
            return self.line.ask(args)
        except (EOFError, OSError) as e:
            sys.exit(f"no reply to {brief(args)}: {e}, {self.side.ended()}")

    def loaded(self, had):
        shutil.copyfile(self.log, self.copy)
        try:
            second = Side(self.command(self.other, self.copy), self.other)
        except Wrong as e:
            return str(e)[:200]
        try:
            return differ(picture(Line(second).ask), had, 1000)
        finally:
            second.stop()


def main():
    parser = argparse.ArgumentParser(
        description="No command changes the data without an entry in the log"
    )
    parser.add_argument("server")
    parser.add_argument("--count", type=int, default=1500, help="sequences")
    parser.add_argument("--seconds", type=float, default=1e9)
    parser.add_argument("--seed", type=int, default=1)
    options = parser.parse_args()
    rng, until = random.Random(options.seed), time.time() + options.seconds
    found, changed, count = Counter(), Counter(), 0
    rows = itertools.chain(fixed(), mixed(cases(rng), chance(rng)))
    with tempfile.TemporaryDirectory() as work:
        pair = Pair(options.server, Path(work))
        pair.ask([b"SET", b"D", b"moved"])
        dumped = pair.ask([b"DUMP", b"D"])[1]
        try:
            for turn, (start, acts) in enumerate(itertools.islice(rows, options.count)):
                if time.time() > until:
                    break
                for args in [[b"FLUSHALL"], *start]:
                    pair.ask(args)
                had, done, wrong = picture(pair.ask), list(start), None
                for args in acts:
                    args = [dumped if x == b"DUMPED" else x for x in args]
                    size, slept = pair.size(), args == [b"SLEEP"]
                    got = pair.ask(args)
                    grown, now = pair.size() != size, picture(pair.ask)
                    done.append(args)
                    count += 1
                    other = differ(now, had, 1000)
                    had = now
                    if other and not slept:
                        changed[args[0].upper().decode("latin-1")] += 1
                        if not grown:
                            wrong = "no entry", other
                            break
                if not wrong and (len(acts) > 2 or turn % 8 == 0):
                    other = pair.loaded(had)
                    wrong = other and ("loaded", other)
                if wrong:
                    name = (
                        args[0].upper().decode("latin-1")
                        if wrong[0] == "no entry"
                        else ""
                    )
                    found[wrong[0], name] += 1
                    if found[wrong[0], name] <= 3:
                        print(
                            f"== {wrong[0]}: {brief(args)} -> {brief(got)}: {wrong[1]}"
                        )
                        for one in done[-12:]:
                            print("  ", brief(one, 300))
                        sys.stdout.flush()
        finally:
            pair.side.stop()
    print(
        f"{count} commands, {sum(changed.values())} changed the data, {len(changed)} different ones"
    )
    if found:
        sys.exit(f"faults: {dict(found)}")
    missing = [name for name in MUST if not changed[name]]
    if missing and options.count >= 1500 and time.time() < until:
        sys.exit(f"never changed anything: {' '.join(missing)}")
    print("each change has its entry in the log")


if __name__ == "__main__":
    main()
