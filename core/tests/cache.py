import argparse
import random
import select
import shutil
import socket
import subprocess
import sys
import tempfile
import time
from decimal import Decimal, localcontext

KEYS = [b"", b"a", b"b", b"key:1", b"key:22", b"a longer key with spaces", b"\x00\r\n\xff", b"n1", b"n2"]
NUMBERS = [b"0", b"1", b"-1", b"10", b"007", b"-0", b"9223372036854775807", b"-9223372036854775808",
           b"9223372036854775808", b"-9223372036854775809", b"9223372036854775806", b" 1", b"1 ", b"",
           b"abc", b"100000", b"-55", b"99999999999999999999999", b"9223372036854775", b"9223372036854776"]
KINDS = b"PING ECHO SET SET SET GET GET SETNX GETDEL GETSET MGET MSET DEL EXISTS INCR DECR INCRBY DECRBY " \
        b"APPEND STRLEN EXPIRE PEXPIRE TTL PTTL PERSIST TYPE DBSIZE FLUSHDB SELECT SETEX PSETEX UNLINK TOUCH " \
        b"EXPIREAT NOPE FLUSHALL".split()
MORE = b"GETRANGE SUBSTR SETRANGE GETEX INCRBYFLOAT MSETNX MSETEX SETBIT GETBIT BITCOUNT BITPOS BITOP DELEX SCAN " \
       b"KEYS RENAME RENAMENX COPY EXPIRETIME PEXPIRETIME PEXPIREAT OBJECT SETIF SETIF".split()
BOXES = [b"box 1", b"box 2", b"box 3"]
BOXED = b"HSET HGET HDEL HLEN HGETALL HINCRBY RPUSH LPUSH LPOP LRANGE LLEN SADD SREM SCARD SMEMBERS SISMEMBER RENAME " \
        b"RENAMENX COPY OBJECT TYPE DEL EXPIRE PERSIST ZADD ZADD ZINCRBY ZRANGE ZREM ZCARD ZPOPMIN ZRANGESTORE ZUNIONSTORE HINCRBYFLOAT".split()
FLOATS = [b"f1", b"f2"]
REALS = [b"0.5", b"-0.125", b"1e2", b"3", b".5", b"5.", b"-2.25E1", b"+1", b"1e", b"x", b"", b"nan", b"-inf", b".", b"1 "]
SHORT = [b"v", b"w", b"", b"5"]
GLOBS = [b"*", b"n?", b"key:*", b"*2*", b"[a-b]", b"[^a]", b"\\a", b"", b"a*", b"*[", b"n[2-1]", b"*with*spaces", b"**", b"[n\\]]*"]
SPOTS = [b"0", b"1", b"-1", b"3", b"-3", b"7", b"8", b"9", b"40", b"-40", b"100", b"5000", b"x", b"9223372036854775807",
         b"-9223372036854775808"]


class Server:
    def __init__(self, command, port, errors=subprocess.DEVNULL):
        self.port = port
        self.process = subprocess.Popen(command, stdout=subprocess.DEVNULL, stderr=errors)
        for _ in range(1200):
            try:
                self.connect().close()
                return
            except OSError:
                if self.process.poll() is not None:
                    break
                time.sleep(0.05)
        raise RuntimeError(f"the server did not start: {self.process.poll()}")

    def connect(self):
        s = socket.create_connection(("127.0.0.1", self.port), timeout=10)
        s.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
        return s

    def close(self):
        self.process.terminate()
        self.process.wait()


class Replies:
    def __init__(self, sock):
        self.sock, self.data = sock, b""

    def fill(self):
        more = self.sock.recv(1 << 16)
        if not more:
            raise EOFError
        self.data += more

    def line(self):
        while b"\r\n" not in self.data:
            self.fill()
        line, self.data = self.data.split(b"\r\n", 1)
        return line

    def read(self):
        line = self.line()
        kind, rest = line[:1], line[1:]
        if kind == b"$":
            n = int(rest)
            if n < 0:
                return None
            while len(self.data) < n + 2:
                self.fill()
            value, self.data = self.data[:n], self.data[n + 2 :]
            return kind, value
        if kind == b"*":
            return [self.read() for _ in range(int(rest))] if rest != b"-1" else b"*-1"
        assert kind in (b"+", b"-", b":"), line
        return line


def encode(args):
    return b"*%d\r\n" % len(args) + b"".join(b"$%d\r\n%s\r\n" % (len(a), a) for a in args)


def case(rng, word):
    return bytes(c ^ 32 if rng.random() < 0.3 and chr(c).isalpha() else c for c in word)


def value(rng):
    kind = rng.randrange(4)
    if kind == 0:
        return rng.choice(NUMBERS)
    if kind == 1:
        return bytes(rng.randrange(256) for _ in range(rng.randrange(20)))
    if kind == 2:
        return b"x" * rng.choice((9, 10, 99, 100, 999, 1000, 5000))
    return b"v%d" % rng.randrange(1000)


def expiry(rng, unit):
    if rng.random() < 0.2:
        found = rng.choice(NUMBERS)
        far = unit == 1 and found.startswith(b"92233720368547758")
        return b"100000000" if far or found in (b"1", b"10", b"100000", b"9223372036854775") else found
    return b"%d" % (rng.randrange(1000, 9000) * (1000 if unit == 1 else 1))


def clock(rng, unit):
    if rng.random() < 0.1:
        return rng.choice((b"0", b"-1", b"x"))
    return b"%d" % ((int(time.time()) + rng.choice((-1000, 5000))) * unit)


def times(rng, options):
    option = rng.choice(options)
    found = [case(rng, option)]
    if option in (b"EX", b"PX"):
        found.append(expiry(rng, 1000 if option == b"EX" else 1))
    if option in (b"EXAT", b"PXAT"):
        found.append(clock(rng, 1000 if option == b"PXAT" else 1))
    if option in (b"IFEQ", b"IFNE"):
        found.append(rng.choice(SHORT))
    return found


def extended(rng, verb, key):
    def spot():
        return rng.choice(SPOTS)
    if verb in (b"GETRANGE", b"SUBSTR"):
        return [verb, key(), spot(), spot()]
    if verb == b"SETRANGE":
        return [verb, key(), rng.choice((b"0", b"1", b"5", b"100", b"3000", b"-1", b"x", b"999999999")), value(rng)]
    if verb == b"GETEX":
        return [verb, key(), *(x for _ in range(rng.choice((0, 1, 1, 1, 2)))
                               for x in times(rng, (b"EX", b"PX", b"EXAT", b"PXAT", b"PERSIST", b"zz")))]
    if verb == b"INCRBYFLOAT":
        return [verb, rng.choice(FLOATS), rng.choice(REALS)]
    if verb in (b"MSETNX", b"MSETEX"):
        pairs = [x for _ in range(rng.randrange(1, 4)) for x in (key(), value(rng))]
        if verb == b"MSETNX":
            return [verb, *pairs]
        count = b"%d" % (len(pairs) // 2) if rng.random() < 0.9 else rng.choice((b"0", b"x", b"9"))
        return [verb, count, *pairs, *(x for _ in range(rng.randrange(3))
                                       for x in times(rng, (b"EX", b"PX", b"NX", b"XX", b"KEEPTTL", b"PXAT", b"zz")))]
    if verb == b"SETBIT":
        return [verb, key(), rng.choice((b"0", b"1", b"7", b"8", b"100", b"9999", b"-1", b"x", b"4294967296")),
                rng.choice((b"0", b"1", b"1", b"2", b"x"))]
    if verb == b"GETBIT":
        return [verb, key(), spot()]
    if verb == b"BITCOUNT":
        extra = [spot(), spot(), rng.choice((b"BIT", b"byte", b"zz"))]
        return [verb, key(), *extra[: rng.randrange(4)]]
    if verb == b"BITPOS":
        extra = [spot(), spot(), rng.choice((b"BIT", b"byte", b"zz"))]
        return [verb, key(), rng.choice((b"0", b"1", b"1", b"0", b"2", b"x")), *extra[: rng.randrange(4)]]
    if verb == b"BITOP":
        return [verb, rng.choice((b"AND", b"or", b"XOR", b"NOT", b"DIFF", b"diff1", b"ANDOR", b"one", b"zz")), key(), *(key() for _ in range(rng.randrange(1, 4)))]
    if verb == b"DELEX":
        return [verb, key(), *rng.choice(((), (b"IFEQ", rng.choice(SHORT)), (b"ifne", rng.choice(SHORT)), (b"IFEQ",)))]
    if verb == b"KEYS":
        return [verb, rng.choice(GLOBS)]
    if verb == b"SCAN":
        return [verb, rng.choice((b"x", b"", b"-1", b"99999999999999999999")), b"COUNT", b"5"]
    if verb in (b"RENAME", b"RENAMENX"):
        return [verb, key(), key()]
    if verb == b"COPY":
        return [verb, key(), key(), *rng.choice(((), (b"REPLACE",), (b"replace",), (b"DB", b"0"), (b"DB", b"x"), (b"zz",)))]
    if verb == b"PEXPIREAT":
        return [verb, key(), clock(rng, 1000), *(case(rng, rng.choice((b"NX", b"XX", b"GT", b"LT")))
                                                 for _ in range(rng.choice((0, 0, 1, 2))))]
    if verb == b"OBJECT":
        return [verb, *rng.choice(((b"IDLETIME", b"none"), (b"zz", key()), (b"FREQ", key()), (b"encoding",)))]
    if verb == b"SETIF":
        return [b"SET", key(), rng.choice(SHORT), *(x for _ in range(rng.choice((1, 1, 2, 3)))
                                                    for x in times(rng, (b"IFEQ", b"IFNE", b"IFEQ", b"GET", b"KEEPTTL",
                                                                         b"PX", b"NX", b"XX")))]
    return [verb, key()]


def boxed(rng):
    verb = rng.choice(BOXED)
    key, field, text = rng.choice(BOXES), rng.choice(SHORT), value(rng)
    if verb in (b"HSET", b"HINCRBY"):
        return [verb, key, field, text if verb == b"HSET" else rng.choice((b"1", b"-7", b"x"))]
    if verb in (b"HGET", b"HDEL", b"SREM", b"SADD", b"SISMEMBER"):
        return [verb, key, field]
    if verb in (b"RPUSH", b"LPUSH"):
        return [verb, key, text, field]
    if verb in (b"ZADD", b"ZINCRBY"):
        return [verb, key, rng.choice((b"1", b"-2.5", b"3e3", b"x")), field]
    if verb == b"ZUNIONSTORE":
        return [verb, key, b"2", rng.choice(BOXES), rng.choice(BOXES)]
    if verb == b"HINCRBYFLOAT":
        return [verb, key, b"sum", rng.choice((b"1.5", b"-0.25", b"3", b"x"))]
    if verb == b"ZREM":
        return [verb, key, field]
    if verb == b"ZRANGESTORE":
        return [verb, key, rng.choice(BOXES), b"0", b"1"]
    if verb in (b"LRANGE", b"ZRANGE"):
        return [verb, key, b"0", b"-1"]
    if verb in (b"RENAME", b"RENAMENX", b"COPY"):
        return [verb, key, rng.choice(BOXES), *([b"REPLACE"] if verb == b"COPY" and rng.random() < 0.6 else [])]
    if verb == b"OBJECT":
        return [verb, b"ENCODING", key]
    if verb == b"EXPIRE":
        return [verb, key, b"%d" % rng.randrange(1000, 9000)]
    return [verb, key]


def command(rng):
    if BOXES and rng.random() < 0.2:
        return boxed(rng)
    verb = rng.choice(KINDS + MORE)
    def key():
        if BOXES and verb not in (b"RENAME", b"RENAMENX", b"COPY", b"OBJECT") and rng.random() < 0.1:
            return rng.choice(BOXES)
        return rng.choice(KEYS)
    def many():
        return [key() for _ in range(rng.randrange(1, 5))]
    args = [verb]
    if verb in MORE:
        args = extended(rng, verb, key)
    elif verb in (b"PING",):
        args += [value(rng)] if rng.random() < 0.5 else []
    elif verb == b"ECHO":
        args += [value(rng)]
    elif verb == b"SET":
        args += [key(), value(rng)]
        for _ in range(rng.choice((0, 0, 0, 1, 1, 2, 3))):
            option = rng.choice((b"NX", b"XX", b"GET", b"KEEPTTL", b"EX", b"PX", b"EXAT", b"PXAT", b"what"))
            args.append(case(rng, option))
            if option in (b"EX", b"PX"):
                args.append(expiry(rng, 1000 if option == b"EX" else 1))
            if option in (b"EXAT", b"PXAT"):
                now = int(time.time()) + rng.choice((-1000, 5000))
                args.append(b"%d" % (now * (1000 if option == b"PXAT" else 1)))
    elif verb in (b"SETNX", b"GETSET", b"APPEND"):
        args += [key(), value(rng)]
    elif verb in (b"INCRBY", b"DECRBY"):
        args += [key(), rng.choice(NUMBERS)]
    elif verb in (b"SETEX", b"PSETEX"):
        args += [key(), expiry(rng, 1000 if verb == b"SETEX" else 1), value(rng)]
    elif verb in (b"EXPIRE", b"PEXPIRE", b"EXPIREAT"):
        when = expiry(rng, 1 if verb == b"PEXPIRE" else 1000)
        if verb == b"EXPIREAT" and rng.random() < 0.8:
            when = b"%d" % (int(time.time()) + rng.choice((-1000, 5000)))
        args += [key(), when]
        for _ in range(rng.choice((0, 0, 0, 1, 2))):
            args.append(case(rng, rng.choice((b"NX", b"XX", b"GT", b"LT", b"zz"))))
    elif verb in (b"MGET", b"DEL", b"EXISTS", b"UNLINK", b"TOUCH"):
        args += many()
    elif verb == b"MSET":
        args += [x for _ in range(rng.randrange(1, 4)) for x in (key(), value(rng))]
    elif verb == b"SELECT":
        args += [rng.choice((b"0", b"0", b"x"))]
    elif verb == b"NOPE":
        args += [value(rng).replace(b"\0", b"") for _ in range(rng.randrange(4))]
    elif verb in (b"DBSIZE", b"FLUSHDB", b"FLUSHALL"):
        pass
    else:
        args += [key()]
    if rng.random() < 0.04:
        args = args + [b"extra"] if rng.random() < 0.5 else args[: rng.randrange(1, len(args) + 1)]
    return [case(rng, args[0])] + args[1:]


def inline(rng):
    return rng.choice((
        b"PING\r\n", b"\r\n", b"  set  a   12 \r\n", b"get a\n", b'set b "two words"\r\n', b"get b\r\n",
        b"echo 'x y'\r\n", b"nope a b\r\n", b"*0\r\n", b"*-1\r\n", b'nope "a b" c\r\n', b"incr n1\r\n",
        b"get\ta\r\n", b"\v\fget a\r\n", b"set b x\vy\fz\r\n", b"echo 'x'\vy\n", b"echo 'x y'\v\r\n"))


def close(a, b, args):
    if a == b:
        return True
    verb = args[0].upper() if args else b""
    if verb in (b"KEYS", b"SMEMBERS") and type(a) is type(b) is list:
        return sorted(a) == sorted(b)
    if verb == b"OBJECT" and type(a) is type(b) is tuple:
        larger = {b"int": (b"raw", b"embstr"), b"embstr": (b"raw",), b"intset": (b"listpack", b"hashtable"),
                  b"listpack": (b"hashtable", b"quicklist", b"skiplist")}
        return b[1] in larger.get(a[1], ())
    if verb == b"HGETALL" and type(a) is type(b) is list:
        return sorted(zip(a[::2], a[1::2])) == sorted(zip(b[::2], b[1::2]))
    if verb in (b"EXPIRETIME", b"PEXPIRETIME") and a[:1] == b[:1] == b":" and int(a[1:]) > 0 < int(b[1:]):
        return abs(int(a[1:]) - int(b[1:])) <= (2 if verb == b"EXPIRETIME" else 1500)
    if verb == b"DBSIZE":
        return int(a[1:]) <= int(b[1:])
    if verb in (b"TTL", b"PTTL") and len(a) > 15 and len(b) > 15:
        return True
    if verb in (b"TTL", b"PTTL") and a[:1] == b[:1] == b":" and int(a[1:]) > 0 < int(b[1:]):
        return abs(int(a[1:]) - int(b[1:])) <= (1 if verb == b"TTL" else 1500)
    return False


def within_a_moment(a, b, args):
    if args[0].upper() not in (b"EXPIRE", b"PEXPIRE") or {a, b} != {b":0", b":1"}:
        return False
    return any(x.upper() in (b"GT", b"LT") for x in args[3:])


def same_streams(ours, theirs, options):
    rng = random.Random(options.seed)
    socks = [ours.connect(), theirs.connect()]
    streams = [Replies(s) for s in socks]
    for s, r in zip(socks, streams):
        s.sendall(encode([b"FLUSHALL"]))
        r.read()
    count, near, until = 0, 0, time.time() + options.seconds
    while time.time() < until:
        batch = [([b"MGET"], encode([b"MGET", *KEYS, *FLOATS, *BOXES])), ([b"EXISTS"], encode([b"DBSIZE"]))]
        for _ in range(rng.choice((1, 3, 20, 100))):
            if rng.random() < 0.05:
                batch.append((None, inline(rng)))
            elif rng.random() < 0.01:
                batch += [([b"SELECT", x], encode([b"SELECT", x])) for x in (b"99", b"0")]
            else:
                args = command(rng)
                batch.append((args, encode(args)))
        data = b"".join(raw for _, raw in batch)
        socks[1].sendall(data)
        if rng.random() < 0.5:
            socks[0].sendall(data)
        else:
            at = 0
            while at < len(data):
                n = rng.choice((1, 2, 7, 50, 3000))
                socks[0].sendall(data[at : at + n])
                at += n
        for args, raw in batch:
            if raw in (b"\r\n", b"*0\r\n", b"*-1\r\n"):
                continue
            a, b = streams[0].read(), streams[1].read()
            if not close(a, b, args):
                near += 1
                if near < 4 and args and within_a_moment(a, b, args):
                    continue
                if options.loose:
                    print(args or raw, a, b)
                    continue
                raise AssertionError(f"{args or raw}: {a!r} instead of {b!r} (seed {options.seed}, after {count})")
            count += 1
    for s in socks:
        s.close()
    return count


def short(x):
    if isinstance(x, (list, tuple)):
        return [short(y) for y in x]
    return x[:24] if isinstance(x, bytes) else x


def same_transactions(ours, theirs, options):
    rng = random.Random(options.seed + 1)
    pairs = [[(s, Replies(s)) for s in (server.connect() for _ in range(3))] for server in (ours, theirs)]
    count, aborted, until = 0, 0, time.time() + options.seconds

    def ask(who, args):
        found = []
        for pair in pairs:
            pair[who][0].sendall(encode(args))
            found.append(pair[who][1].read())
        return found

    ask(0, [b"FLUSHALL"])
    while time.time() < until:
        steps = []
        for _ in range(rng.randrange(4, 30)):
            who = rng.randrange(3)
            kind = rng.random()
            if kind < 0.2:
                args = [b"WATCH", *(rng.choice(KEYS) for _ in range(rng.randrange(1, 4)))]
            elif kind < 0.35:
                args = [b"MULTI"]
            elif kind < 0.5:
                args = [b"EXEC"]
            elif kind < 0.55:
                args = [rng.choice((b"DISCARD", b"UNWATCH", b"NOPE", b"GET"))]
            else:
                args = command(rng)
            steps.append((who, args))
        steps += [(who, args) for who in range(3) for args in ([b"EXEC"], [b"UNWATCH"], [b"MGET", *KEYS, *FLOATS, *BOXES])]
        waiting, seen = [[], [], []], []
        for who, args in steps:
            a, b = ask(who, args)
            verb = args[0].upper()
            fine = close(a, b, args)
            seen.append((who, short(args), short(b)))
            if verb == b"EXEC" and type(a) is type(b) is list and len(a) == len(b) == len(waiting[who]):
                fine = all(close(x, y, z) for x, y, z in zip(a, b, waiting[who]))
            if not fine:
                raise AssertionError(f"{args}: {a!r} instead of {b!r} (seed {options.seed}, {seen})")
            aborted += a == b"*-1"
            if a == b"+QUEUED":
                waiting[who].append(args)
            elif verb in (b"EXEC", b"DISCARD", b"MULTI") and a != b"-ERR MULTI calls can not be nested":
                waiting[who] = []
            count += 1
    for pair in pairs:
        for s, _ in pair:
            s.close()
    return count, aborted


def same_scans(ours, theirs, options):
    rng = random.Random(options.seed + 2)
    socks = [server.connect() for server in (ours, theirs)]
    streams = [Replies(s) for s in socks]

    def ask(i, *args):
        socks[i].sendall(encode(args))
        return streams[i].read()

    def scanned(i, options, touch=None):
        cursor, found = b"0", []
        while True:
            (_, cursor), keys = ask(i, b"SCAN", cursor, *options)
            found += keys
            if touch:
                touch()
            if cursor == b"0":
                return found

    for total in (0, 7, 3000):
        for i in range(2):
            ask(i, b"FLUSHALL")
            for k in range(total):
                ask(i, b"SET", b"s:%d" % k, b"%d" % k, *((b"PX", b"1") if k % 10 == 0 else ()))
        time.sleep(0.01)
        for glob in (b"*", b"s:1*", b"s:?", b"*[3-5]", b"none*"):
            for count in (b"1", b"10", b"1000"):
                a, b = (scanned(i, (b"MATCH", glob, b"COUNT", count)) for i in range(2))
                assert sorted(set(a)) == sorted(set(b)), (total, glob, count)
                assert len(a) == len(set(a)), "a key came twice from a store at rest"
        assert scanned(0, (b"TYPE", b"hash")) == []
        assert (ask(0, b"RANDOMKEY") is None) == (total == 0)
    stay = {b"s:%d" % k for k in range(3000) if k % 10}
    grown = iter(range(10**9))

    def touch():
        for _ in range(rng.randrange(10)):
            ask(0, b"SET", b"g:%d" % next(grown), b"x")
        for _ in range(rng.randrange(30)):
            ask(0, b"SET", b"s:%d" % (rng.randrange(3000) // 10 * 10 + 1), b"y" * rng.randrange(50))

    found = {k for _, k in scanned(0, (b"COUNT", b"20"), touch)}
    assert stay <= found, "a scan lost a key that stayed"
    names = {ask(0, b"RANDOMKEY") for _ in range(500)}
    assert len(names) > 350, "RANDOMKEY repeats itself"
    for value, name in ((b"12", b"int"), (b"-7", b"int"), (b"007", b"embstr"), (b"x", b"embstr"), (b"x" * 45, b"raw")):
        a, b = ((ask(i, b"SET", b"o", value), ask(i, b"OBJECT", b"ENCODING", b"o")) for i in range(2))
        assert a == b == (b"+OK", (b"$", name)), (value, a, b)
    if BOXES:
        few, many = [b"%d" % i for i in range(5)], [b"%d" % i for i in range(600)]
        for verb, words in ((b"HSET", few + [b"x"]), (b"HSET", [x for i in many for x in (i, i)]), (b"HSET", [b"f", b"x" * 65]), (b"SADD", few),
                            (b"SADD", many), (b"SADD", [b"x", *few]), (b"SADD", [b"x", *many]), (b"RPUSH", few),
                            (b"RPUSH", many * 9), (b"ZADD", few + [b"9"]), (b"ZADD", many)):
            found = []
            for i in range(2):
                ask(i, b"DEL", b"o", b"p")
                made = ask(i, verb, b"o", *words), ask(i, b"COPY", b"o", b"p"), ask(i, b"TYPE", b"p")
                found.append((made, ask(i, b"OBJECT", b"ENCODING", b"o"), ask(i, b"OBJECT", b"ENCODING", b"p")))
            assert found[0] == found[1], (verb, len(words), found)
    for s in socks:
        s.close()


def exact_sums(server, seed):
    rng = random.Random(seed)
    s = server.connect()
    r = Replies(s)

    def ask(*args):
        s.sendall(encode(args))
        return r.read()

    def number():
        digits = rng.choice(("0999123456780", "9", "0", "01"))
        text = rng.choice(("", "-", "+")) + "".join(rng.choice(digits) for _ in range(rng.choice((1, 9, 18, 40, 300))))
        after = rng.choice((0, 0, 2, 8, 16, 17, 18, 30, 45))
        text += "." * (after > 0) + "".join(rng.choice(digits) for _ in range(after))
        return text + "e%d" % rng.randrange(-30, 8) if rng.random() < 0.2 else text

    def cut(text):
        return Decimal(text).quantize(Decimal(10) ** -40, rounding="ROUND_DOWN")

    with localcontext() as context:
        context.prec = 900
        for _ in range(3000):
            a, b = number(), number()
            ask(b"SET", b"f", a.encode())
            total = (cut(a) + cut(b)).quantize(Decimal(10) ** -17, rounding="ROUND_HALF_EVEN")
            want = format(total, "f").rstrip("0").rstrip(".") if total else "0"
            found = ask(b"INCRBYFLOAT", b"f", b.encode())
            assert found == ask(b"GET", b"f") == (b"$", want.encode()), (a, b, found, want)
    s.close()


def same_faults(ours, theirs):
    s = ours.connect()
    s.sendall(b"*1048577\r\n")
    assert Replies(s).line() == b"-ERR Protocol error: too many arguments, the limit is 1048576"
    s.close()
    s = ours.connect()
    s.sendall(b"echo a\0 b\r\n\0nope\necho 'x y'\0z\n" + b"echo 'x\0'\n")
    r = Replies(s)
    found = [r.read(), r.read(), r.line()]
    assert found == [(b"$", b"a"), (b"$", b"x y"), b"-ERR Protocol error: unbalanced quotes in request"], found
    s.close()
    faults = [b"*x\r\n", b"*1\r\n+PING\r\n", b"*1\r\n$x\r\n", b"*1\r\n$-1\r\n", b"*2\r\n$4\r\nPING\r\n:1\r\n",
              b"*01\r\n", b"*99999999999\r\n", b"*1\r\n$999999999999\r\n", b"*1\r\n$01\r\n", b"*\r\n",
              b"*1\r\n$\r\n", b"*1\r\n$600000000\r\n", b'set a "x\r\n' b"*-\r\n", b"*2\r\n\r\n"]
    for fault in faults:
        found = []
        for server in (ours, theirs):
            s = server.connect()
            s.sendall(encode([b"PING"]) + fault + encode([b"PING"]))
            data = b""
            while True:
                try:
                    more = s.recv(4096)
                except ConnectionResetError:
                    break
                if not more:
                    break
                data += more
            s.close()
            found.append(data)
        if found[0] != found[1]:
            raise AssertionError(f"{fault!r}: {found[0]!r} instead of {found[1]!r}")
    return len(faults)


def expiry_times(server):
    s = server.connect()
    r = Replies(s)

    def ask(*args):
        s.sendall(encode(args))
        return r.read()

    for life in (200, 1000, 5000, 25000):
        ask(b"FLUSHALL")
        begin = time.monotonic()
        for i in range(1000):
            ask(b"SET", b"e%d" % i, b"v", b"PX", b"%d" % (life + i % 100))
        ask(b"SET", b"stay", b"v")
        first, size = ask(b"GET", b"e0"), ask(b"DBSIZE")
        if time.monotonic() - begin < life / 1000:
            break
    else:
        raise AssertionError("the machine is too slow for this test")
    assert first == (b"$", b"v")
    assert size == b":1001"
    time.sleep(life / 1000 + 0.6)
    late = time.monotonic() + 10
    while (size := ask(b"DBSIZE")) != b":1" and time.monotonic() < late:
        time.sleep(0.05)
    assert size == b":1", "the sweep left expired keys"
    assert ask(b"GET", b"e0") is None
    s.close()


def held(server, script):
    control = server.connect()
    replies = Replies(control)
    clients, waiting, found = {}, {}, []

    def ask(args):
        control.sendall(encode(args))
        return replies.read()

    ask([b"FLUSHALL"])
    for who, requests in script:
        if who is None:
            control.sendall(b"".join(encode(args) for args in requests))
            found.append([replies.read() for _ in requests])
        elif who in waiting:
            if requests is None:
                clients.pop(who).close()
                del waiting[who]
        elif requests is not None:
            if who not in clients:
                clients[who] = server.connect()
            clients[who].sendall(b"".join(encode(args) for args in requests))
            waiting[who] = Replies(clients[who]), [len(requests)]
        time.sleep(0.002)
        ask([b"PING"])
        for name in sorted(waiting):
            got, left = waiting[name]
            while left[0] and select.select([clients[name]], [], [], 0.003)[0]:
                found.append((name, got.read()))
                left[0] -= 1
            if not left[0]:
                del waiting[name]
    for key in (b"l1", b"l2", b"l3", b"z1", b"z2"):
        found.append((key, ask([b"TYPE", key]), ask([b"LRANGE", key, b"0", b"-1"]), ask([b"ZRANGE", key, b"0", b"-1"])))
    for s in (control, *clients.values()):
        s.close()
    return found


def same_waits(ours, theirs, seed):
    rng = random.Random(seed)
    lists, sorts, sides = [b"l1", b"l2", b"l3"], [b"z1", b"z2"], [b"LEFT", b"RIGHT"]
    total = 0

    def flow(i):
        x = rng.choice([b"x1", b"x2"])
        return [[b"XADD", x, b"%d-*" % i, b"f", b"%d" % i]] * 6 + [
            [b"XGROUP", b"CREATE", x, b"g", rng.choice([b"0", b"$"]), b"MKSTREAM"], [b"XGROUP", b"DESTROY", x, b"g"],
            [b"XGROUP", b"SETID", x, b"g", b"0"], [b"DEL", b"x1"], [b"SET", b"x1", b"text"], [b"RENAME", b"x1", b"x2"], [b"XDEL", x, b"%d" % i]]

    for turn in range(12):
        script = []
        for i in range(40):
            some = [rng.choice(lists) for _ in range(rng.choice([1, 1, 2, 3]))]
            both = [rng.choice(sorts) for _ in range(rng.choice([1, 2]))]
            flows = rng.choice([[b"x1"], [b"x2"], [b"x1", b"x2"], [b"x1"], [rng.choice(lists)]])
            wait = rng.choice([
                [rng.choice([b"BLPOP", b"BRPOP"]), *some, b"0"],
                [b"BLMOVE", rng.choice(lists), rng.choice(lists), rng.choice(sides), rng.choice(sides), b"0"],
                [b"BRPOPLPUSH", rng.choice(lists), rng.choice(lists), b"0"],
                [b"BLMPOP", b"0", b"%d" % len(some), *some, rng.choice(sides), b"COUNT", b"2"],
                [rng.choice([b"BZPOPMIN", b"BZPOPMAX"]), *both, b"0"],
                [b"BZMPOP", b"0", b"%d" % len(both), *both, rng.choice([b"MIN", b"MAX"])],
                [b"XREAD", *rng.choice([[], [b"COUNT", b"1"]]), b"BLOCK", b"0", b"STREAMS", *flows,
                 *(rng.choice([b"$", b"$", b"0", b"+", b"%d" % i, b"%d-1" % (i + 3)]) for _ in flows)],
                [b"XREADGROUP", b"GROUP", b"g", rng.choice([b"c", b"d"]), b"BLOCK", b"0", *rng.choice([[], [b"NOACK"]]),
                 b"STREAMS", *flows, *(rng.choice([b">", b">", b">", b"0"]) for _ in flows)],
            ])
            def give():
                return rng.choice([
                            [rng.choice([b"LPUSH", b"RPUSH"]), rng.choice(lists)] + [b"%d.%d" % (i, k) for k in range(rng.choice([1, 2, 3]))],
                            [b"ZADD", rng.choice(sorts), b"%d" % rng.randrange(9), b"m%d" % i, b"3", b"n%d" % i],
                            [b"LPOP", rng.choice(lists)], [b"SET", rng.choice(lists), b"text"], [b"DEL", rng.choice(lists), rng.choice(sorts)],
                            [b"RENAME", b"other", rng.choice(lists)], [b"RPUSH", b"other", b"%d" % i], [b"COPY", b"other", rng.choice(lists)],
                            [b"ZUNIONSTORE", rng.choice(sorts), b"1", rng.choice(sorts)], *flow(i),
                        ])
            if i < 2:
                script.append((None, [[b"XGROUP", b"CREATE", b"x%d" % (i + 1), b"g", b"0", b"MKSTREAM"]]))
            who = rng.randrange(6)
            if rng.random() < 0.55:
                more = [[b"PING"]] if rng.random() < 0.2 else []
                script.append((who, [wait, *more]))
            elif rng.random() < 0.08:
                script.append((who, None))
            elif rng.random() < 0.2:
                script.append((None, [[b"MULTI"], give(), wait, give(), [b"EXEC"]]))
            else:
                script.append((None, [give() for _ in range(rng.choice([1, 1, 3]))]))
        a, b = held(ours, script), held(theirs, script)
        for x, y in zip(a, b):
            assert x == y, (x, y, script)
        assert len(a) == len(b), (a, b, script)
        total += len(a)
    for one in (ours, theirs):
        s = one.connect()
        got = Replies(s)
        for args in ([b"BLPOP", b"no", b"0.05"], [b"BLMOVE", b"no", b"no", b"LEFT", b"LEFT", b"0.05"],
                     [b"BZMPOP", b"0.05", b"1", b"no", b"MIN"], [b"XREAD", b"BLOCK", b"50", b"STREAMS", b"no", b"$"]):
            start = time.monotonic()
            s.sendall(encode(args))
            assert got.read() == b"*-1", args
            assert 0.04 < time.monotonic() - start < 0.5, args
        s.close()
    return total


def large(server, reference):
    for size in (70000, 1 << 20, 5 << 20):
        found = []
        for one in (server, reference):
            s = one.connect()
            r = Replies(s)
            body = random.Random(size).randbytes(size)
            s.sendall(encode([b"SET", b"big", body]) + encode([b"MGET", b"big", b"big", b"big"]) + encode([b"DEL", b"big"]))
            found.append([r.read() for _ in range(3)])
            s.close()
        assert found[0] == found[1], size


def unused():
    with socket.create_server(("127.0.0.1", 0)) as free:
        return free.getsockname()[1]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("server")
    parser.add_argument("--seconds", type=float, default=10)
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--port", type=int, default=0)
    parser.add_argument("--loose", action="store_true")
    parser.add_argument("--single", action="store_true", help="leave out transactions and containers")
    options = parser.parse_args()
    redis = shutil.which("redis-server")
    if not redis:
        sys.exit("redis-server is not installed")
    options.port = options.port or unused()
    if options.single:
        BOXES.clear()
    with tempfile.TemporaryDirectory() as work:
        ours = Server([options.server, "--port", str(options.port)], options.port)
        try:
            port = unused()
            settings = ["--port", str(port), "--bind", "127.0.0.1", "--save", "", "--dir", work]
            theirs = Server([redis, *settings, "--enable-debug-command", "no"], port)
            try:
                faults = same_faults(ours, theirs)
                expiry_times(ours)
                large(ours, theirs)
                same_scans(ours, theirs, options)
                exact_sums(ours, options.seed)
                waits = 0 if options.single else same_waits(ours, theirs, options.seed)
                count = same_streams(ours, theirs, options)
                steps, aborted = (0, 0) if options.single else same_transactions(ours, theirs, options)
            finally:
                theirs.close()
        finally:
            ours.close()
    print(f"{count} replies, {steps} steps of transactions ({aborted} aborted), {waits} steps of waiting clients and {faults} faults agree")


if __name__ == "__main__":
    main()
