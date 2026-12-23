import argparse
import collections
import random
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from cache import Replies, Server, encode, unused

NUMBERS = [b"%d" % i for i in range(-3, 12)] + [b"1.5", b"1e2", b"-0", b"0.1", b"2.0"]
WORDS = [b"a", b"bb", b"abc", b"", b"zz", b"x1", b"\xffq", b"hello world", b"10"]
EDGES = [b"9223372036854775807", b"-4611686018427387904", b"x", b"", b"127", b"128", b"255"]
TEXTS = [b"t1", b"t2", b"t3"]
BITS = [b"b1", b"b2", b"b3"]
PATTERNS = [b"w_*", b"hw_*->n", b"nosort", b"w_*x", b"*", b"hw_*->", b"none_*"]
FETCHED = [b"#", b"w_*", b"hw_*->n", b"hw_*->name", b"nostar", b"d_*", b"t_*", b"l*"]


def bitfield(rng):
    def number():
        return rng.choice([b"%d" % rng.randrange(-300, 300)] * 6 + EDGES)

    def form():
        if rng.random() < 0.05:
            return rng.choice([b"i0", b"u64", b"i65", b"I8", b"x8", b"i", b"u-1", b"i08"])
        return b"%c%d" % (rng.choice(b"iu"), rng.choice((1, 2, 5, 7, 8, 9, 16, 17, 27, 31, 32, 33, 48, 63)))

    def place():
        if rng.random() < 0.05:
            return rng.choice([b"-1", b"#", b"#-1", b"x", b"4294967296", b""])
        return b"%d" % rng.randrange(120) if rng.random() < 0.6 else b"#%d" % rng.randrange(8)

    verb = rng.choice([b"BITFIELD"] * 6 + [b"BITFIELD_RO"])
    args = [verb, rng.choice(BITS) if rng.random() < 0.95 else b"l1"]
    for _ in range(rng.randrange(6)):
        kind = rng.random()
        if verb == b"BITFIELD_RO" and rng.random() < 0.9 or kind < 0.25:
            args += [b"GET", form(), b"4294967295" if rng.random() < 0.05 else place()]
        elif kind < 0.45:
            args += [b"OVERFLOW", rng.choice([b"WRAP", b"sat", b"FAIL"]) if rng.random() < 0.98 else b"x"]
        else:
            args += [rng.choice([b"SET", b"incrby"]), form(), place(), number()]
    return args[:-1] if len(args) > 2 and rng.random() < 0.03 else args


def common(rng):
    names = [*TEXTS, b"none"]
    args = [b"LCS", rng.choice(names) if rng.random() < 0.97 else b"l1", rng.choice(names)]
    for option, share in ((b"IDX", 0.5), (b"LEN", 0.2), (b"WITHMATCHLEN", 0.4), (b"minmatchlen", 0.4), (b"x", 0.02)):
        if rng.random() < share:
            args.append(option)
            if option == b"minmatchlen":
                args.append(rng.choice([b"0", b"1", b"2", b"3", b"5", b"-1", b"x"]))
    return args


def sort(rng):
    key = rng.choice([b"l1", b"l2", b"s1", b"z1", b"none"] if rng.random() < 0.95 else [b"h1", b"t1"])
    verb, by, parts = rng.choice([b"SORT"] * 5 + [b"SORT_RO"]), None, []
    if rng.random() < 0.5:
        by = rng.choice(PATTERNS)
        parts.append([b"BY", by])
    if not (by and b"*" in by) and rng.random() < 0.6:
        parts.append([b"ALPHA"])
    if rng.random() < 0.4:
        parts.append([rng.choice([b"DESC", b"asc"])])
    if rng.random() < 0.4:
        parts.append([b"LIMIT", rng.choice([b"0", b"1", b"3", b"-2", b"50"]), rng.choice([b"0", b"2", b"5", b"-1", b"x"])])
    parts += [[b"GET", rng.choice(FETCHED)] for _ in range(rng.choice([0, 0, 1, 2, 3]))]
    if verb == b"SORT" and rng.random() < 0.3:
        parts.append([b"STORE", rng.choice([b"out", b"out2", key])])
    if rng.random() < 0.02:
        parts.append([rng.choice([b"GET", b"STORE", b"LIMIT", b"x"])])
    rng.shuffle(parts)
    return [verb, key, *(word for part in parts for word in part)]


def change(rng):
    value = rng.choice(NUMBERS) if rng.random() < 0.97 else rng.choice(WORDS)
    return rng.choice([
        [b"RPUSH", rng.choice([b"l1", b"l2"]), value],
        [b"SADD", b"s1", value],
        [b"ZADD", b"z1", b"%d" % rng.randrange(20), value],
        [b"SET", b"w_" + value, rng.choice(NUMBERS)],
        [b"SET", b"w_" + value + b"x", rng.choice(NUMBERS)],
        [b"HSET", b"hw_" + value, b"n", rng.choice(NUMBERS), b"name", rng.choice(WORDS)],
        [b"SET", b"d_" + value, b"D" * rng.randrange(700)],
        [b"DEL", rng.choice([b"l1", b"l2", b"s1", b"z1", b"w_1", b"w_2", b"hw_3", *BITS, *TEXTS])],
        [b"SET", rng.choice(TEXTS), bytes(rng.choice(b"abcd") for _ in range(rng.choice([0, 3, 12, 60])))],
        [b"SET", rng.choice(BITS), rng.randbytes(rng.randrange(12))],
    ])


def digest(rng, ask):
    sizes = [*range(20), *(rng.randrange(20, 260) for _ in range(60)), 128, 129, 240, 241, 1024, 1025, 2049, 65536, 70001]
    for size in sizes:
        value = rng.randbytes(size)
        yield ask(b"SET", b"dig", value)
        a, b = ask(b"DIGEST", b"dig")
        yield a, b
        for args in ((b"IFDEQ", b[1].upper()), (b"IFDNE", b[1]), (b"IFDEQ", b[1][:-1] + b"g"), (b"IFDNE", b[1][1:])):
            yield ask(b"SET", b"dig", value, *args)
            yield ask(b"DELEX", b"dig", *args)
            yield ask(b"SET", b"dig", value, b"NX")
    for args in ((b"SET", b"none", b"v", b"IFDEQ", b"x"), (b"SET", b"none", b"v", b"IFDNE", b"x"), (b"DIGEST", b"z1"),
                 (b"DELEX", b"none", b"foo", b"x"), (b"DELEX", b"dig", b"foo", b"x"), (b"DIGEST", b"nothing"), (b"DIGEST",),
                 (b"SET", b"dig", b"v", b"IFDEQ", b"x" * 16, b"IFEQ", b"v"), (b"SET", b"dig", b"v", b"NX", b"IFDNE", b"x")):
        yield ask(*args)


def long_texts(rng, ask):
    for n, m in ((5000, 5000), (3000, 20000), (60000, 60000)):
        for key, size in ((b"long1", n), (b"long2", m)):
            yield ask(b"SET", key, bytes(rng.choices(b"abcd", k=size)))
        for rest in ((), (b"LEN",), (b"IDX", b"WITHMATCHLEN", b"MINMATCHLEN", b"4")):
            yield ask(b"LCS", b"long1", b"long2", *rest)


def resting(server):
    s = server.connect()
    r = Replies(s)

    def ask(*args):
        s.sendall(encode(args))
        return r.read()

    ask(b"FLUSHALL")
    assert ask(b"DEBUG", b"SET-ACTIVE-EXPIRE", b"0") == b"+OK"
    ask(b"SET", b"short", b"v", b"PX", b"1")
    time.sleep(0.5)
    assert ask(b"DBSIZE") == b":1"
    assert ask(b"DEBUG", b"set-active-expire", b"1") == b"+OK"
    time.sleep(0.5)
    assert ask(b"DBSIZE") == b":0"
    s.close()


def unordered(args):
    return args[0].startswith(b"SORT") and args[1] == b"s1" and b"nosort" in args and b"STORE" not in args


def main():
    parser = argparse.ArgumentParser(description="Compare BITFIELD, LCS and SORT with redis-server")
    parser.add_argument("server")
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--count", type=int, default=4000, help="commands to compare at least")
    parser.add_argument("--seconds", type=float, default=0, help="go on for at least this time")
    options = parser.parse_args()
    rng = random.Random(options.seed)
    port, other = unused(), unused()
    ours = Server([options.server, "--port", str(port), "--memory", "256"], port)
    theirs = Server(["redis-server", "--port", str(other), "--save", "", "--appendonly", "no"], other)
    try:
        socks = [ours.connect(), theirs.connect()]
        replies = [Replies(s) for s in socks]

        def ask(*args):
            for s in socks:
                s.settimeout(20)
                s.sendall(encode(args))
            return [r.read() for r in replies]

        count, good, until = 0, collections.Counter(), time.time() + options.seconds
        while count < options.count or time.time() < until:
            args = rng.choice([bitfield, common, sort, change, change])(rng)
            a, b = ask(*args)
            if unordered(args) and type(a) is type(b) is list:
                a, b = len(a), len(b)
            assert a == b, f"{args}: {a} instead of {b} (seed {options.seed}, after {count})"
            for key in (args[1], b"out", b"out2"):
                a, b = ask(b"LRANGE", key, b"0", b"-1") if args[0] == b"SORT" else ask(b"GET", key)
                assert a == b, f"{key} after {args}: {a} instead of {b} (seed {options.seed}, after {count})"
            if b"STORE" in args:
                made = [*args, b"out"][args.index(b"STORE") + 1]
                kept = ask(b"LRANGE", made, b"0", b"-1")[1]
                if type(kept) is list and any(b"\0" in x[1] for x in kept):
                    ask(b"DEL", made)
            count += 1
            good[args[0]] += not (isinstance(a, bytes) and a.startswith(b"-ERR"))
        assert min(good[k] for k in (b"BITFIELD", b"LCS", b"SORT", b"SORT_RO")) > 20, good
        ask(b"DEL", b"cut")
        ask(b"RPUSH", b"cut", b"3", b"\0x", b"-1\0", b"2")
        for a, b in (ask(b"SORT", b"cut"), *digest(rng, ask), *long_texts(rng, ask)):
            assert a == b, f"{str(a)[:300]} instead of {str(b)[:300]}"
        resting(ours)
        print(f"{count} commands on fields, common texts and sorts agree")
    finally:
        ours.close()
        theirs.close()


if __name__ == "__main__":
    main()
