import fcntl
import os
import random
import signal
import socket
import subprocess
import sys
import tempfile
import threading
import time
from pathlib import Path

RUNNING = []
KEYS = 40
CLIENTS = 8
DEPTH = 24
TYPES = "types" in sys.argv[3:]


def packed(*words):
    head = b"*%d\r\n" % len(words)
    return head + b"".join(b"$%d\r\n%s\r\n" % (len(w), w) for w in words)


def start(*command):
    run = subprocess.Popen(command)
    RUNNING[:] = [run]
    return run


def unused():
    with socket.create_server(("127.0.0.1", 0)) as free:
        return free.getsockname()[1]


def connect(port, tries=3000):
    for _ in range(tries):
        try:
            s = socket.create_connection(("127.0.0.1", port), timeout=20)
            s.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
            s.sendall(packed(b"PING"))
            if s.recv(7, socket.MSG_WAITALL) == b"+PONG\r\n":
                return s
            s.close()
        except OSError:
            pass
        if RUNNING[0].poll() is not None:
            break
        time.sleep(0.02)
    raise SystemExit(f"the server does not answer: {RUNNING[0].poll()}")


def value(i):
    return b"%d:" % i + b"v" * (i * 7919 % 3000)


class Client(threading.Thread):
    def __init__(self, port, name, start):
        super().__init__()
        self.port, self.name_, self.acked, self.sent = port, name, start, start

    def run(self):
        try:
            s = connect(self.port, 3)
            while True:
                first = self.sent + 1
                calls = [self.call(i) for i in range(first, first + DEPTH)]
                self.sent += DEPTH
                s.sendall(b"".join(calls))
                have = b""
                while have.count(b"\r\n") < DEPTH:
                    part = s.recv(65536)
                    if not part:
                        return
                    have += part
                    good = have.count(b"\r\n")
                    self.acked = first - 1 + good
                if b"-" in have:
                    raise SystemExit("error reply")
        except OSError:
            return

    def key(self, i):
        return b"%d.%d" % (self.name_, i % KEYS)

    def call(self, i):
        if TYPES and i % 3 == 0:
            return packed(*contained(b"%d" % self.name_, i))
        if i % 11 == 0:
            return packed(b"DEL", self.key(i))
        return packed(b"SET", self.key(i), value(i))


def contained(name, i):
    hash_, list_, set_ = name + b".h", name + b".l", name + b".s"
    pick, field, item = i // 3 % 8, b"%d" % (i * 7 % 300), b"%d" % i
    if pick < 3:
        return b"RPUSH", list_, item, b"x" * (i % 40)
    if pick == 3:
        return b"LTRIM", list_, b"%d" % (i % 5), b"%d" % (-1 - i % 3)
    if pick < 6:
        return b"HSET", hash_, field, item, b"last", item * (i % 200)
    if pick == 6:
        return b"HDEL", hash_, field, b"%d" % (i % 300)
    return b"SADD" if i % 2 else b"SREM", set_, b"%d" % (i % 90), field


class State:
    def __init__(self, name):
        self.name, self.count = b"%d" % name, 0
        self.texts, self.hash, self.list, self.set = {}, {}, [], set()

    def step(self):
        self.count += 1
        i = self.count
        if TYPES and i % 3 == 0:
            verb, _, *more = contained(self.name, i)
            if verb == b"RPUSH":
                self.list += more
            elif verb == b"LTRIM":
                self.list = self.list[int(more[0]) : len(self.list) + int(more[1]) + 1]
            elif verb == b"HSET":
                self.hash.update(zip(more[::2], more[1::2], strict=True))
            elif verb == b"HDEL":
                for field in more:
                    self.hash.pop(field, None)
            elif verb == b"SADD":
                self.set.update(more)
            else:
                self.set.difference_update(more)
        elif i % 11 == 0:
            self.texts.pop(i % KEYS, None)
        else:
            self.texts[i % KEYS] = value(i)

    def seen(self):
        texts = [self.texts.get(k) for k in range(KEYS)]
        return (texts, dict(self.hash), list(self.list), set(self.set)) if TYPES else texts


def read_all(port, name):
    s = connect(port)
    s.sendall(b"".join(packed(b"GET", b"%d.%d" % (name, k)) for k in range(KEYS)))
    f = s.makefile("rb")
    out = []
    for _ in range(KEYS):
        n = int(f.readline()[1:])
        out.append(None if n < 0 else f.read(n + 2)[:-2])
    if TYPES:
        name = b"%d" % name
        fields = ask(s, f, b"HGETALL", name + b".h")
        items = ask(s, f, b"LRANGE", name + b".l", b"0", b"-1")
        members = set(ask(s, f, b"SMEMBERS", name + b".s"))
        out = out, dict(zip(fields[::2], fields[1::2], strict=True)), items, members
    s.close()
    return out


def answer(f):
    line = f.readline()
    if not line:
        raise SystemExit("the server closed the connection")
    kind, rest = line[:1], line[1:-2]
    if kind == b"$":
        return None if rest == b"-1" else f.read(int(rest) + 2)[:-2]
    if kind == b"*":
        return [answer(f) for _ in range(int(rest))]
    return line[:-2]


def ask(s, f, *words):
    s.sendall(packed(*words))
    return answer(f)


def request(rng, names):
    key, other, third = (rng.choice(names) for _ in range(3))
    number = b"%d" % rng.randrange(-50, 50)
    text = bytes(rng.randrange(256) for _ in range(rng.randrange(40)))
    far = b"%d" % rng.randrange(1000, 5000)
    unix = b"%d" % (int(time.time()) + rng.randrange(1000, 5000))
    if TYPES and rng.random() < 0.3:
        return grouped(rng, number)
    if TYPES and rng.random() < 0.3:
        return dated(rng, text)
    if TYPES and rng.random() < 0.3:
        return once(rng, number)
    if TYPES and rng.random() < 0.02:
        return (b"BGREWRITEAOF",)
    if TYPES and rng.random() < 0.5:
        return container(rng, key, number, text)
    return rng.choice(
        (
            (b"SET", key, text),
            (b"SET", key, number),
            (b"SET", key, text, b"EX", far),
            (b"SET", key, text, b"PXAT", b"1"),
            (b"SET", key, text, b"KEEPTTL"),
            (b"SET", key, text, b"NX"),
            (b"SET", key, text, b"XX", b"GET"),
            (b"SETNX", key, text),
            (b"SETEX", key, far, text),
            (b"PSETEX", key, far + b"000", text),
            (b"GETDEL", key),
            (b"GETSET", key, text),
            (b"MSET", key, text, other, number, third, b"", key, number),
            (b"INCR", key),
            (b"DECR", key),
            (b"INCRBY", key, number),
            (b"DECRBY", key, number),
            (b"APPEND", key, text),
            (b"APPEND", key, b""),
            (b"DEL", key),
            (b"DEL", key, other, third, key),
            (b"UNLINK", key, other),
            (b"EXPIRE", key, far),
            (b"EXPIRE", key, b"-1"),
            (b"PEXPIRE", key, far + b"000", b"NX"),
            (b"EXPIREAT", key, unix),
            (b"PERSIST", key),
            (b"GET", key),
            (b"MGET", key, other),
            (b"INCRBYFLOAT", key, b"0.25"),
            (b"SETRANGE", key, b"%d" % rng.randrange(60), text),
            (b"SETBIT", key, b"%d" % rng.randrange(400), b"%d" % rng.randrange(2)),
            (b"BITOP", rng.choice((b"AND", b"OR", b"XOR")), key, other, third),
            (b"GETEX", key, b"PERSIST"),
            (b"GETEX", key, b"EX", far),
            (b"MSETNX", key, text, other, number),
            (b"MSETEX", b"2", key, text, other, number, b"EX", far),
            (b"DELEX", key, b"IFEQ", number),
            (b"RENAME", key, other),
            (b"RENAMENX", key, other),
            (b"COPY", key, other, b"REPLACE"),
            (b"PEXPIREAT", key, unix + b"000", b"GT"),
            (b"FLUSHALL",) if rng.random() < 0.1 else (b"EXISTS", key),
        )
    )


def container(rng, key, number, text):
    many = [b"%d" % rng.randrange(400) for _ in range(rng.choice((1, 3, 200)))]
    fields = [x for m in many for x in (m, text + m)]
    scores = [x for m in many for x in (repr(rng.uniform(-9, 9)).encode(), m)]
    to = rng.choice((b"h", b"l", b"s", b"z", b"x", key))
    return rng.choice(
        (
            (b"HSET", b"h", *fields),
            (b"HDEL", b"h", *many),
            (b"HINCRBY", b"h", b"count", number),
            (b"HSETNX", b"h", many[0], text),
            (b"RPUSH", b"l", *many, text * 9),
            (b"LPUSH", b"l", number, text),
            (b"LPOP", b"l", b"%d" % len(many)),
            (b"RPOP", b"l"),
            (b"LTRIM", b"l", b"1", b"-2"),
            (b"LSET", b"l", b"0", text),
            (b"LREM", b"l", b"0", many[0]),
            (b"LMOVE", b"l", b"l", b"LEFT", b"RIGHT"),
            (b"LINSERT", b"l", b"BEFORE", many[0], text),
            (b"BLPOP", b"none", b"l", b"0.01"),
            (b"BLMOVE", b"l", b"l", b"RIGHT", b"LEFT", b"0.01"),
            (b"BZPOPMAX", b"z", b"0.01"),
            (b"SADD", b"s", *many),
            (b"SREM", b"s", *many),
            (b"SPOP", b"s", b"%d" % len(many)),
            (b"SMOVE", b"s", b"t", many[0]),
            (b"SUNIONSTORE", b"u", b"s", b"t"),
            (b"SDIFFSTORE", b"s", b"u", b"t"),
            (b"ZADD", b"z", *scores),
            (b"ZADD", b"z", number, many[0], b"inf", text),
            (b"ZINCRBY", b"z", b"0.1", many[0]),
            (b"ZREM", b"z", *many),
            (b"ZPOPMIN", b"z", b"%d" % len(many)),
            (b"ZREMRANGEBYRANK", b"z", b"1", b"3"),
            (b"XADD", b"x", b"*", *fields),
            (b"XADD", b"x", b"MAXLEN", b"%d" % rng.randrange(9), b"*", b"f", text),
            (b"XDEL", b"x", b"%d-0" % (rng.randrange(1 << 40)), b"0-1"),
            (b"XTRIM", b"x", b"MAXLEN", b"%d" % rng.randrange(20)),
            (b"XTRIM", b"x", b"MAXLEN", b"2", rng.choice((b"ACKED", b"DELREF"))),
            (b"XADD", b"x", b"MAXLEN", b"3", rng.choice((b"ACKED", b"DELREF")), b"*", b"f", text),
            (b"RENAME", to, b"t"),
            (b"EXPIRE", to, b"3000"),
            (b"DEL", to),
            (b"SET", to, text),
        )
    )


def dated(rng, text):
    many = [b"%d" % rng.randrange(30) for _ in range(rng.choice((1, 3, 20)))]
    count = b"%d" % len(many)
    return rng.choice(
        (
            (b"HSET", b"w", *[x for m in many for x in (m, text + m)]),
            (b"HDEL", b"w", many[0]),
            (b"HINCRBY", b"w", b"count", b"3"),
            (b"HEXPIRE", b"w", b"3000", b"FIELDS", count, *many),
            (b"HEXPIRE", b"w", b"2000", rng.choice((b"NX", b"GT", b"LT")), b"FIELDS", count, *many),
            (b"HPEXPIRE", b"w", b"%d" % rng.randrange(100), b"FIELDS", b"1", many[0]),
            (b"HSETEX", b"w", b"EX", b"4000", b"FIELDS", count, *[x for m in many for x in (m, m)]),
            (b"HSETEX", b"w", b"KEEPTTL", b"FIELDS", b"1", many[0], text),
            (b"HGETEX", b"w", b"PERSIST", b"FIELDS", b"1", many[0]),
            (b"HGETEX", b"w", b"PX", b"%d" % rng.randrange(1, 100), b"FIELDS", b"1", many[0]),
            (b"HGETDEL", b"w", b"FIELDS", b"1", many[0]),
            (b"HPERSIST", b"w", b"FIELDS", b"1", many[0]),
            (b"RENAME", b"w", b"w"),
            (b"COPY", b"w", b"t", b"REPLACE"),
        )
    )


def once(rng, number):
    who = rng.choice((b"p", b"q", b"p" + number))
    return rng.choice(
        (
            (b"XADD", b"v", b"IDMP", who, b"%d" % rng.randrange(9), b"*", b"f", number),
            (b"XADD", b"v", b"IDMP", who, b"long" * 90 + number, b"*", b"f", number),
            (b"XADD", b"v", b"MAXLEN", b"3", b"IDMPAUTO", who, b"*", b"f", number),
            (b"XCFGSET", b"v", b"IDMP-MAXSIZE", rng.choice((b"5", b"30", b"100")), b"IDMP-DURATION", b"80000"),
            (b"XTRIM", b"v", b"MAXLEN", b"0"),
            (b"RENAME", b"v", b"v"),
        )
    )


def repeated(s, f):
    return [ask(s, f, b"XADD", b"v", b"IDMP", b"p", b"%d" % i, b"*", b"f", b"1") for i in range(5)]


def grouped(rng, number):
    group, peer = rng.choice(((b"g", b"c"), (b"g", b"d"), (b"other", b"c"), (b"", b"")))
    ids = [b"%d" % rng.randrange(5) for _ in range(2)]
    return rng.choice(
        (
            (b"XGROUP", b"CREATE", b"y", group, rng.choice((b"0", b"$")), b"MKSTREAM"),
            (b"XGROUP", b"CREATE", b"y", b"g", b"0", b"MKSTREAM"),
            (b"XGROUP", b"SETID", b"y", group, rng.choice((b"0", b"$")), b"ENTRIESREAD", b"3"),
            (b"XGROUP", b"CREATECONSUMER", b"y", group, b"e" + number),
            (b"XGROUP", b"DELCONSUMER", b"y", group, peer),
            (b"XGROUP", b"DESTROY", b"y", b"other"),
            (b"XADD", b"y", b"*", b"f", number),
            (b"XADD", b"y", b"*", b"f", number, b"other", number),
            (b"XREADGROUP", b"GROUP", group, peer, b"COUNT", b"3", b"STREAMS", b"y", b">"),
            (b"XREADGROUP", b"GROUP", group, peer, b"COUNT", b"3", b"STREAMS", b"y", b">"),
            (b"XREADGROUP", b"GROUP", group, peer, b"NOACK", b"STREAMS", b"y", b">"),
            (b"XREADGROUP", b"GROUP", group, peer, b"CLAIM", b"0", b"STREAMS", b"y", b">"),
            (b"XACK", b"y", group, *ids),
            (b"XACKDEL", b"y", group, b"DELREF", b"IDS", b"2", *ids),
            (b"XCLAIM", b"y", group, peer, b"0", *ids, b"FORCE", b"LASTID", b"3"),
            (b"XCLAIM", b"y", group, peer, b"0", *ids, b"TIME", b"1000", b"RETRYCOUNT", b"9"),
            (b"XAUTOCLAIM", b"y", group, peer, b"0", b"0"),
            (b"XDEL", b"y", *ids),
        )
    )


def timeless(items):
    if not isinstance(items, list):
        return items
    return [None if i and items[i - 1] in (b"seen-time", b"active-time", b"iids-duplicates") else timeless(x) for i, x in enumerate(items)]


def content(s, f, name):
    kind = ask(s, f, b"TYPE", name)
    if kind == b"+hash":
        fields = ask(s, f, b"HGETALL", name)
        times = ask(s, f, b"HPEXPIRETIME", name, b"FIELDS", b"%d" % len(fields[::2]), *fields[::2])
        return dict(zip(fields[::2], zip(fields[1::2], times, strict=True), strict=True))
    if kind == b"+list":
        return ask(s, f, b"LRANGE", name, b"0", b"-1")
    if kind == b"+set":
        return set(ask(s, f, b"SMEMBERS", name))
    if kind == b"+zset":
        return ask(s, f, b"ZRANGE", name, b"0", b"-1", b"WITHSCORES")
    if kind == b"+stream":
        return timeless(ask(s, f, b"XINFO", b"STREAM", name, b"FULL", b"COUNT", b"0"))
    return ask(s, f, b"GET", name)


def everything(s, f, names):
    out = {}
    for name in names:
        value, left = content(s, f, name), int(ask(s, f, b"PTTL", name)[1:])
        out[name] = value, time.time() * 1000 + left if left >= 0 else left
    return out, ask(s, f, b"DBSIZE")


def same(a, b):
    if a[1] != b[1]:
        return False
    for name, (value, end) in a[0].items():
        found, other = b[0][name]
        if value != found or (end < 0 or other < 0) and end != other:
            return False
        if end >= 0 and abs(end - other) > 50:
            return False
    return True


def extremes(s, f):
    big = b"x" * 900000
    if ask(s, f, b"MSET", *(b"a", b"y") * 3000, b"a", big) != b"+OK":
        raise SystemExit("a large MSET failed")
    ask(s, f, b"DEL", *(b"",) * 200000)


def patience(server, port):
    with tempfile.TemporaryDirectory() as d:
        log = Path(d) / "log"
        command = [server, "--port", str(port), "--log", log]
        for _ in range(2):
            run = start(*command)
            connect(port).close()
            run.send_signal(signal.SIGKILL)
            run.wait()
        with open(log) as file:
            fcntl.flock(file, fcntl.LOCK_EX)
            run = start(*command)
            time.sleep(1)
            if run.poll() is not None:
                raise SystemExit("the server did not wait for the lock")
        connect(port).close()
        run.send_signal(signal.SIGKILL)
        run.wait()


def waiting(server, port):
    with tempfile.TemporaryDirectory() as d:
        command = [server, "--port", str(port), "--log", Path(d) / "log"]
        run = start(*command)
        s, late = connect(port), connect(port)
        f, g = s.makefile("rb"), late.makefile("rb")
        for i in range(50):
            late.sendall(packed(b"BLMOVE", b"q", b"done", b"LEFT", b"RIGHT", b"0"))
            time.sleep(0.01)
            if ask(s, f, b"RPUSH", b"q", b"%d" % i, b"rest") != b":2":
                raise SystemExit("the push failed")
            if answer(g) != b"%d" % i:
                raise SystemExit("the waiting client got something else")
            ask(s, f, b"DEL", b"q")
        ask(s, f, b"RPUSH", b"q", b"last")
        run.send_signal(signal.SIGKILL)
        run.wait()
        run = start(*command)
        s = connect(port)
        f = s.makefile("rb")
        done = ask(s, f, b"LRANGE", b"done", b"0", b"-1")
        left = ask(s, f, b"LRANGE", b"q", b"0", b"-1")
        run.send_signal(signal.SIGKILL)
        run.wait()
        if done != [b"%d" % i for i in range(50)] or left != [b"last"]:
            raise SystemExit("a command that waited was lost")


def commands(server, port, rounds):
    rng = random.Random(11)
    names = [b"", b"a", b"b", b"key:1", b"a longer key", b"\x00\r\n\xff", b"n1", b"n2"]
    if TYPES:
        names += [b"h", b"l", b"s", b"t", b"u", b"x", b"z", b"v", b"w", b"y"]
    with tempfile.TemporaryDirectory() as d:
        command = [server, "--port", str(port), "--log", Path(d) / "log"]
        before = sent = None
        for _ in range(rounds + 1):
            run = start(*command, "--memory", "64")
            s = connect(port)
            f = s.makefile("rb")
            state = everything(s, f, names)
            if before and not same(before, state):
                raise SystemExit(f"the state changed: {before} {state}")
            if before and TYPES and repeated(s, f) != sent:
                raise SystemExit("an entry was added twice")
            for _ in range(rng.randrange(1, 60)):
                call = request(rng, names[:-3] if TYPES else names)
                said = ask(s, f, *call)
                if TYPES and str(said).startswith("b'-ERR unknown"):
                    raise SystemExit(f"{call[0]}: {said}")
            if _ % 10 == 0:
                extremes(s, f)
            if TYPES:
                time.sleep(0.12)
            sent = repeated(s, f) if TYPES else None
            before = everything(s, f, names)
            run.send_signal(signal.SIGKILL)
            run.wait()
            s.close()
    print(f"{rounds} kills with all commands, the state stayed the same")


def transactions(server, port, rounds):
    words = [
        (b"MULTI",),
        (b"INCR", b"one"),
        (b"RENAME", b"here", b"there"),
        (b"INCR", b"two"),
        (b"RENAME", b"there", b"here"),
        (b"EXEC",),
    ]
    if TYPES:
        words[3:3] = [
            (b"HINCRBY", b"hash", b"n", b"1"),
            (b"RPUSH", b"list", b"x" * 300),
            (b"ZINCRBY", b"sorted", b"1", b"m"),
            (b"RENAME", b"hash", b"other"),
            (b"SADD", b"set", b"a", b"b"),
            (b"LMOVE", b"list", b"moved", b"LEFT", b"RIGHT"),
            (b"SPOP", b"set"),
            (b"RENAME", b"other", b"hash"),
            (b"SREM", b"set", b"a", b"b"),
        ]
    call = b"".join(packed(*w) for w in words)
    total = 0
    with tempfile.TemporaryDirectory() as d:
        command = [server, "--port", str(port), "--log", Path(d) / "log"]
        for i in range(rounds):
            run = start(*command, "--memory", "64", "--rewrite", "1")
            s = connect(port)
            f = s.makefile("rb")
            if not i:
                ask(s, f, b"SET", b"here", b"x" * 5000)
            found = ask(s, f, b"MGET", b"one", b"two", b"here", b"there")
            count = int(found[0] or 0)
            if found[0] != found[1] or found[2:] != [b"x" * 5000, None] or count < total:
                raise SystemExit(f"half a transaction: {found} after {total}")
            total = count
            if TYPES and count:
                found = [
                    int(ask(s, f, b"HGET", b"hash", b"n")),
                    int(ask(s, f, b"ZSCORE", b"sorted", b"m")),
                    int(ask(s, f, b"LLEN", b"moved")[1:]),
                    int(ask(s, f, b"EXISTS", b"list", b"set", b"other")[1:]) + count,
                ]
                if found != [count] * 4:
                    raise SystemExit(f"half a transaction: {found} after {count}")
            killer = threading.Timer(0.05 + i % 7 * 0.03, run.kill)
            killer.start()
            try:
                while True:
                    s.sendall(call * 20)
                    for _ in range(20):
                        for _ in words[1:]:
                            answer(f)
                        total = int(answer(f)[0][1:])
            except (OSError, SystemExit):
                pass
            killer.join()
            run.wait()
            s.close()
    print(f"{rounds} kills during {total} transactions, none was half done")


class Watch(threading.Thread):
    def __init__(self, pid, delay=0):
        super().__init__(daemon=True)
        self.delay = delay
        self.command = ["pgrep", "-P", str(pid)]
        self.child, self.done = None, False

    def run(self):
        while not self.done and self.child is None:
            found = subprocess.run(self.command, capture_output=True).stdout.split()
            if found:
                time.sleep(self.delay)
                os.kill(int(found[0]), signal.SIGSTOP)
                self.child = int(found[0])


def orphans(server, port):
    body = random.Random(3).randbytes(65536)
    with tempfile.TemporaryDirectory() as d:
        command = [server, "--port", str(port), "--log", Path(d) / "log"]
        run = start(*command, "--memory", "512", "--rewrite", "64")
        s = connect(port)
        f = s.makefile("rb")
        watch = Watch(run.pid)
        watch.start()
        for i in range(0, 6000, 10):
            s.sendall(
                b"".join(packed(b"SET", b"%d" % k, body) for k in range(i, i + 10))
            )
            for _ in range(10):
                answer(f)
            if watch.child is not None:
                break
        watch.done = True
        watch.join()
        if watch.child is None:
            raise SystemExit("the log was never rewritten")
        run.send_signal(signal.SIGKILL)
        run.wait()
        try:
            socket.create_connection(("127.0.0.1", port), timeout=5).close()
        except ConnectionRefusedError:
            print("a server killed during a rewrite refuses connections")
        else:
            raise SystemExit("a killed server still accepts connections")
        finally:
            os.kill(watch.child, signal.SIGKILL)
        s.close()


def answers(port):
    try:
        with socket.create_connection(("127.0.0.1", port), timeout=2) as s:
            s.sendall(packed(b"PING"))
            return s.recv(7, socket.MSG_WAITALL) == b"+PONG\r\n"
    except OSError:
        return False


def successor(server, port):
    body = random.Random(4).randbytes(65536)
    with tempfile.TemporaryDirectory() as d:
        command = [server, "--port", str(port), "--log", Path(d) / "log"]
        run = start(*command, "--memory", "64", "--rewrite", "1")
        s = connect(port)
        f = s.makefile("rb")
        watch = Watch(run.pid, 0.5)
        watch.start()
        for i in range(40):
            if ask(s, f, b"SET", b"%d" % i, body) != b"+OK":
                raise SystemExit("error reply")
        watch.join(10)
        if watch.child is None:
            raise SystemExit("the log was never rewritten")
        run.send_signal(signal.SIGKILL)
        run.wait()
        s.close()
        try:
            run = start(*command, "--memory", "64")
            for _ in range(5):
                if run.poll() is not None:
                    raise SystemExit("the new server gave up")
                if answers(port):
                    raise SystemExit("a new server runs beside an old child")
                time.sleep(0.3)
        finally:
            os.kill(watch.child, signal.SIGCONT)
        s = connect(port)
        f = s.makefile("rb")
        if any(ask(s, f, b"GET", b"%d" % i) != body for i in range(40)):
            raise SystemExit("a value was lost")
        s.close()
    print("a new server waits for the old child")


def main():
    server, rounds = sys.argv[1], int(sys.argv[2])
    if "paused" in sys.argv[3:]:
        return successor(server, unused())
    commands(server, unused(), rounds)
    if TYPES:
        patience(server, unused())
        waiting(server, unused())
    else:
        orphans(server, unused())
    transactions(server, unused(), rounds)
    port = unused()
    rng = random.Random(5)
    with tempfile.TemporaryDirectory() as d:
        log = Path(d) / "log"
        counts = [0] * CLIENTS
        beyond = swaps = total = 0
        kept = 1
        spans = [(0, 0)] * CLIENTS
        models = [State(i) for i in range(CLIENTS)]
        for _ in range(rounds + 1):
            command = [server, "--port", str(port), "--log", log]
            run = start(*command, "--memory", "64", "--rewrite", "1")
            clients = [Client(port, i, counts[i]) for i in range(CLIENTS)]
            states = [read_all(port, i) for i in range(CLIENTS)]
            for i, (low, high) in enumerate(spans):
                model, found = models[i], None
                while model.count < low:
                    model.step()
                while found is None and model.count <= high:
                    if model.seen() == states[i]:
                        found = model.count
                    elif model.count == high:
                        break
                    else:
                        model.step()
                if found is None:
                    raise SystemExit(f"client {i}: no prefix fits {low}..{high}")
                beyond += found - low
                counts[i] = clients[i].acked = clients[i].sent = found
            generation = int.from_bytes(log.read_bytes()[8:16], "little")
            swaps += generation - kept
            kept = generation
            for c in clients:
                c.start()
            time.sleep(rng.uniform(0.05, 0.6))
            run.send_signal(signal.SIGKILL)
            run.wait()
            for c in clients:
                c.join()
            spans = [(c.acked, c.sent) for c in clients]
            total += sum(c.acked - n for c, n in zip(clients, counts))
        print(
            f"{rounds} kills, {total} replies, {beyond} commands kept beyond "
            f"the last reply, {swaps} log swaps"
        )


try:
    main()
except OSError:
    print("the server ended with", [run.poll() for run in RUNNING], file=sys.stderr)
    raise
finally:
    for run in RUNNING:
        run.kill()
        run.wait()
