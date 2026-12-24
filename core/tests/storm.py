import argparse
import contextlib
import gzip
import os
import random
import re
import select
import shutil
import signal
import socket
import subprocess
import sys
import tempfile
import time
import traceback
from multiprocessing import Process, Queue
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
import cache
import containers
import geo
import hyper
from cache import Replies, encode
from containers import plain, twos, unsigned

CLIENTS = 6
CHANNELS = [b"news", b"sport", b"news:local", b"empty"]
UNSURE = {
    b"SPOP",
    b"SRANDMEMBER",
    b"HRANDFIELD",
    b"ZRANDMEMBER",
    b"HSCAN",
    b"SSCAN",
    b"ZSCAN",
    b"SCAN",
    b"RANDOMKEY",
}
FLUSHES = {b"FLUSHALL", b"FLUSHDB"}
ALONE = {b"SELECT", b"QUIT", b"RESET", b"HELLO"}
TIMED = {b"TTL", b"PTTL", b"EXPIRETIME", b"PEXPIRETIME"}


class Wrong(Exception):
    pass


class Reader(Replies):
    def read(self):
        line = self.line()
        kind, rest = line[:1], line[1:]
        if kind in b"$=":
            n = int(rest)
            if n < 0:
                return None
            while len(self.data) < n + 2:
                self.fill()
            value, self.data = self.data[:n], self.data[n + 2 :]
            return kind, value
        if kind in b"*%~>":
            if rest == b"-1":
                return b"*-1"
            items = [self.read() for _ in range(int(rest) * (2 if kind == b"%" else 1))]
            return items if kind == b"*" else (kind, items)
        if kind == b"_":
            return b"_"
        if kind not in b"+-:,#(":
            raise Wrong(f"a wrong reply: {line!r}")
        return line


def far_expiry(rng, unit):
    if rng.random() < 0.15:
        return rng.choice(
            [
                b"0",
                b"-1",
                b"007",
                b"-55",
                b"abc",
                b"",
                b" 1",
                b"99999999999999999999999",
            ]
        )
    return b"%d" % (rng.randrange(10**6, 10**7) * (1000 if unit == 1 else 1))


cache.expiry = far_expiry


def ordered(value):
    if isinstance(value, tuple) and isinstance(value[1], list):
        kind, items = value
        items = [ordered(x) for x in items]
        if kind == b"%":
            return kind, sorted(zip(items[::2], items[1::2]), key=repr)
        return kind, sorted(items, key=repr) if kind == b"~" else items
    if isinstance(value, list):
        return [ordered(x) for x in value]
    if isinstance(value, bytes) and value[:1] == b",":
        return b",", float(value[1:]) + 0.0
    return unsigned(value)


def bare(x):
    if isinstance(x, tuple):
        x = x[1]
    if isinstance(x, list):
        return [bare(y) for y in x]
    text = x[1:] if isinstance(x, bytes) and x[:1] == b"," else x
    try:
        return float(text)
    except (TypeError, ValueError):
        return x


def nearly(a, b):
    if isinstance(a, list) and isinstance(b, list):
        return len(a) == len(b) and all(map(nearly, a, b))
    if isinstance(a, float) and isinstance(b, float):
        return a == b or abs(a - b) <= 1.01e-4
    return a == b


def placed(args, a, b):
    x, y = bare(a), bare(b)
    if nearly(x, y) or geo.border(args, a, b):
        return True
    if not (isinstance(x, list) and isinstance(y, list) and len(x) == len(y)):
        return False
    names = [sorted(repr(geo.flat([row])) for row in rows) for rows in (x, y)]
    return names[0] == names[1] or b"COUNT" in args


def unsorted(reply):
    if not isinstance(reply, list):
        return reply
    return [[key, sorted(found, key=str)] for key, found in reply]


def grouped(args, a, b, new):
    kind = args[0].upper()
    if new and (kind in (b"XINFO", b"XPENDING") or b"CLAIM" in map(bytes.upper, args)):
        return type(a) is type(b)
    if new:
        return ordered(a) == ordered(b)
    a, b = containers.timeless(args, a), containers.timeless(args, b)
    if kind == b"XREADGROUP" and b"CLAIM" in map(bytes.upper, args):
        a, b = unsorted(a), unsorted(b)
    return a == b


def third(args, a, b):
    kind = args[0].upper()
    if kind in UNSURE:
        return type(a) is type(b)
    a, b = ordered(a), ordered(b)
    if kind in containers.BAGS and isinstance(a, list) and isinstance(b, list):
        a, b = sorted(a, key=repr), sorted(b, key=repr)
    return a == b or cache.close(a, b, args)


class Taken(Exception):
    pass


class Side:
    def __init__(self, command, port):
        self.command, self.port, self.process = [str(c) for c in command], port, None
        self.name = "redis" if self.command[0] == "redis-server" else "ours"
        self.errors = tempfile.TemporaryFile()
        self.start()

    def start(self):
        self.process = subprocess.Popen(
            self.command, stdout=subprocess.DEVNULL, stderr=self.errors
        )
        until = time.time() + 60
        while time.time() < until:
            try:
                s = self.connect()
            except OSError:
                if self.process.poll() is not None:
                    raise Wrong(f"the server did not start: {self.ended()}")
                time.sleep(0.005)
                continue
            s.sendall(encode([b"PING"]))
            with contextlib.suppress(OSError, EOFError):
                if Reader(s).read() == b"+PONG":
                    if self.name == "redis":
                        s.sendall(encode([b"INFO", b"server"]))
                        mine = b"process_id:%d\r" % self.process.pid
                        if mine not in plain(Reader(s).read()):
                            self.stop()
                            raise Taken(f"another server has port {self.port}")
                    s.close()
                    return
            s.close()
        raise Wrong("the server does not answer")

    def ended(self):
        self.errors.seek(0)
        return self.process.poll(), self.errors.read()[-300:]

    def connect(self):
        s = socket.create_connection(("127.0.0.1", self.port), timeout=20)
        s.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
        return s

    def kill(self):
        self.process.send_signal(signal.SIGKILL)
        self.process.wait()

    def stop(self):
        if self.process and self.process.poll() is None:
            self.kill()


TRACE = []
RECORDS = []


def note(*row):
    if RECORDS:
        TRACE.append((time.time(), *row))


class Heard(Reader):
    def __init__(self, sock, name):
        super().__init__(sock)
        self.name, self.deep = name, 0

    def read(self):
        self.deep += 1
        try:
            got = super().read()
        finally:
            self.deep -= 1
        if not self.deep:
            note(self.name, "reads", got)
        return got


class Line:
    def __init__(self, side):
        self.sock = side.connect()
        self.name = f"{getattr(side, 'name', 'ours')} {self.sock.getsockname()[1]}"
        self.replies = Heard(self.sock, self.name)

    def send(self, *requests):
        note(self.name, "sends", requests)
        self.sock.sendall(b"".join(encode(args) for args in requests))

    def ask(self, args):
        self.send(args)
        return self.replies.read()

    def ready(self, seconds):
        return bool(self.replies.data) or bool(
            select.select([self.sock], [], [], seconds)[0]
        )

    def close(self):
        self.sock.close()


def unmoved(value):
    if not isinstance(value, list):
        return value
    out = [unmoved(x) for x in value]
    for i, x in enumerate(value[:-1]):
        if isinstance(x, tuple) and plain(x) in (b"active-time", b"inactive"):
            out[i + 1] = b":0"
    return out


def settled(value):
    if not isinstance(value, list):
        return value
    out = [settled(x) for x in value]
    for i, x in enumerate(value[:-1]):
        if plain(x) == b"active-time":
            out[i + 1] = None
        if plain(x) in (b"pending", b"pel") and isinstance(value[i + 1], list):
            out[i + 1] = [y[:-1] for y in value[i + 1]]
    return out


def content(ask, name):
    kind = ask([b"TYPE", name])
    if kind == b"+hash":
        found = sorted(twos([plain(x) for x in ask([b"HGETALL", name])]))
    elif kind == b"+set":
        found = sorted(plain(x) for x in ask([b"SMEMBERS", name]))
    elif kind == b"+list":
        found = ask([b"LRANGE", name, b"0", b"-1"])
    elif kind == b"+zset":
        found = [
            (plain(m), float(plain(v)) + 0.0)
            for m, v in twos(ask([b"ZRANGE", name, b"0", b"-1", b"WITHSCORES"]))
        ]
        found.sort(key=lambda x: (x[1], x[0]))
    elif kind == b"+stream":
        full = [b"XINFO", b"STREAM", name, b"FULL", b"COUNT", b"0"]
        found = [
            ask([b"XRANGE", name, b"-", b"+"]),
            settled(containers.timeless(full, ask(full))),
        ]
    else:
        found = ask([b"GET", name])
    dates = []
    if kind == b"+hash" and found:
        names = [x for x, _ in found]
        dates = ask([b"HPEXPIRETIME", name, b"FIELDS", b"%d" % len(names), *names])
        dates = [int(x[1:]) for x in dates]
    return kind, found, int(ask([b"PTTL", name])[1:]), dates


def picture(ask, names=None):
    if names is None:
        names = [plain(x) for x in ask([b"KEYS", b"*"])]
    return {name: content(ask, name) for name in names}


def timed(args, a, b, slack):
    kind = args[0].upper()
    if isinstance(a, list) and isinstance(b, list) and kind in FIELD_TIMES:
        one = FIELD_TIMES[kind]
        pairs = [([one, b"", b""], x, y) for x, y in zip(a, b)]
        return len(a) == len(b) and all(
            x == y or timed(k, x, y, slack) for k, x, y in pairs
        )
    unit = {b"TTL": 1000, b"EXPIRETIME": 1000}.get(kind, 1)
    if kind not in TIMED or not isinstance(a, bytes) or not isinstance(b, bytes):
        return False
    if not a[:1] == b[:1] == b":":
        return False
    x, y = int(a[1:]), int(b[1:])
    return x >= 0 <= y and abs(x - y) * unit <= 2 * max(unit, 1000) + slack


def ages(ask):
    found, now = {}, time.time() * 1000
    for name in [plain(x) for x in ask([b"KEYS", b"*"])]:
        if ask([b"TYPE", name]) != b"+stream":
            continue
        for group in ask([b"XINFO", b"GROUPS", name]):
            group = plain(group[1])
            for one in ask([b"XPENDING", name, group, b"-", b"+", b"100000"]):
                found[name, group, plain(one[0])] = now - int(one[2][1:])
            for one in ask([b"XINFO", b"CONSUMERS", name, group]):
                found[name, group, b"consumer", plain(one[1])] = now - int(one[5][1:])
    return found


def counts(ask):
    found = {}
    for name in [plain(x) for x in ask([b"KEYS", b"*"])]:
        if ask([b"TYPE", name]) == b"+stream":
            groups = ask([b"XINFO", b"GROUPS", name])
            for group in groups if isinstance(groups, list) else []:
                group = plain(group[1])
                pending = ask([b"XPENDING", name, group, b"-", b"+", b"100000"])
                if pending[:8] == b"-NOGROUP":
                    break
                if not isinstance(pending, list):
                    raise Wrong(f"XPENDING {name!r} {group!r}: {pending!r}")
                for one in pending:
                    found[name, group, plain(one[0])] = plain(one[1]), one[3][1:]
    return found


def differ(a, b, slack=0):
    for name in sorted(set(a) | set(b)):
        x, y = (
            a.get(name, (b"+none", None, -2, [])),
            b.get(name, (b"+none", None, -2, [])),
        )
        pairs = [(x[2], y[2]), *zip(x[3], y[3])]
        late = all(
            abs(p - q) <= 15000 + slack if p >= 0 <= q else p == q for p, q in pairs
        )
        if x[:2] != y[:2] or not late:
            return name, *apart(x, y)
    return None


def apart(x, y, path=""):
    if isinstance(x, (list, tuple)) and type(x) is type(y):
        if len(x) != len(y):
            return f"{path} {len(x)} and {len(y)} parts: {brief(x, 160)}", brief(y, 160)
        for i, (a, b) in enumerate(zip(x, y)):
            if a != b:
                return apart(a, b, f"{path}[{i}]")
    return f"{path} {brief(x)}", brief(y)


def brief(value, most=300):
    text = repr(value)
    return (
        text if len(text) <= most else text[: most // 2] + " ... " + text[-most // 2 :]
    )


class Storm:
    def __init__(self, options, work, limits=()):
        self.options, self.work = options, Path(work)
        self.log = self.work / "log"
        port, other = cache.unused(), cache.unused()
        command = [
            options.server,
            "--port",
            port,
            "--appendonly",
            "yes",
            "--appendfilename",
            self.log,
        ]
        command += [
            "--auto-aof-rewrite-min-size",
            options.rewrite,
            "--appendfsync",
            options.sync,
            *limits,
        ]
        self.ours = Side(command, port)
        self.theirs = None
        if not limits:
            words = [
                "redis-server",
                "--port",
                other,
                "--bind",
                "127.0.0.1",
                "--hz",
                100,
                "--save",
                "",
                "--dir",
                work,
            ]
            if options.keep:
                words += ["--appendonly", "yes", "--appendfsync", "no"]
                words += ["--auto-aof-rewrite-percentage", 0]
                words += ["--aof-timestamp-enabled", "yes"]
            try:
                self.theirs = Side(words, other)
            except Taken:
                self.ours.stop()
                raise
        self.hot, self.replies, self.kills, self.stops = {}, 0, 0, 0
        self.withering = set()
        self.slack, self.begun = 0, time.time()
        self.open()

    def open(self):
        self.mine = Line(self.ours)
        self.other = Line(self.theirs) if self.theirs else None
        self.lines = [None] * CLIENTS
        self.waiting, self.listening, self.third = {}, {}, set()

    def drop(self):
        for pair in self.lines:
            for line in pair or ():
                line.close()
        self.mine.close()
        if self.other:
            self.other.close()

    def close(self):
        with contextlib.suppress(OSError):
            self.drop()
        self.ours.stop()
        if self.theirs:
            self.theirs.stop()

    def pair(self, who):
        if self.lines[who] is None:
            self.lines[who] = Line(self.ours), Line(self.theirs)
        return self.lines[who]

    def cool(self, args, alone=False):
        now = time.time()
        for name in [n for n, late in self.hot.items() if late < now]:
            if name in self.withering and not self.withered(name):
                self.hot[name] = now + 0.02
                continue
            self.withering.discard(name)
            del self.hot[name]
        kind = args[0].upper()
        if kind == b"EVAL":
            held = {a for x in self.waiting.values() for a in x[1:]}
            many = len(held & {*args[3:]}) > 1
            return self.options.known and many or any(map(self.cool, inner(args)))
        if self.options.known:
            words = [a.upper() for a in args]
            stores = kind.endswith(b"STORE") or b"STORE" in words[2:]
            if stores and self.waiting:
                at = 1 if kind.endswith(b"STORE") else words.index(b"STORE", 2) + 1
                to = args[at] if at < len(args) else b""
                if not alone or self.other.ask([b"TYPE", to]) != b"+none":
                    return True
            if kind == b"XSETID":
                return True
            if kind == b"XREADGROUP" and b"CLAIM" in words and b"COUNT" in words:
                return True
        broad = kind in (b"KEYS", b"DBSIZE", b"RANDOMKEY", b"SCAN")
        return self.hot and (broad or any(a in self.hot for a in args))

    def withered(self, name):
        found = self.other.ask([b"HKEYS", name])
        return not isinstance(found, list) or (
            self.other.ask([b"HLEN", name]) == b":%d" % len(found)
        )

    def busy(self, who):
        return who in self.waiting or who in self.listening

    def run(self, step):
        kind, *rest = step
        begun = self.begun = time.time()
        try:
            getattr(self, "do_" + kind)(*rest)
            if self.waiting:
                self.woken()
        finally:
            self.slack = max(self.slack, self.late(begun))

    def late(self, begun):
        return max(self.slack, int(1000 * (time.time() - begun)))

    def woken(self):
        self.mine.ask([b"PING"])
        self.other.ask([b"PING"])
        for who in list(self.waiting):
            args = self.waiting[who]
            a, b = self.pair(who)
            if b.ready(0):
                got = b.replies.read()
                if not a.ready(5):
                    raise Wrong(
                        f"{args}: a waiting client got nothing instead of {brief(got)}"
                    )
            elif a.ready(0):
                gone = self.blocked(self.other) < len(self.waiting)
                if not b.ready(5 if gone else 0.1):
                    if self.options.known and args[0] == b"XREAD" and b"$" in args:
                        self.do_leave(who)
                        continue
                    raise Wrong(
                        f"{args}: a waiting client got {brief(a.replies.read())} instead of nothing"
                    )
                got = b.replies.read()
            else:
                continue
            del self.waiting[who]
            if self.options.known and args[0] == b"XREAD" and b"$" in args:
                a.replies.read()
                continue
            self.match(who, args, a.replies.read(), got)

    def agree(self, who, args, a, b):
        kind = args[0].upper()
        both = isinstance(a, list) and isinstance(b, list)
        if kind == b"SORT" and both:
            fine = len(a) == len(b)
        elif kind == b"EVAL":
            runs = inner(args)
            if both and len(a) == len(b) == len(runs):
                for one, x, y in zip(runs, a, b):
                    texts = isinstance(x, bytes) and isinstance(y, bytes)
                    if self.options.known and texts and x[:4] == y[:4] == b"-ERR":
                        continue
                    if not self.agree(who, one, x, y):
                        raise Wrong(
                            f"client {who} in a script {brief(one)}: {brief(x)} instead of {brief(y)}"
                        )
                return True
            if isinstance(a, bytes) and isinstance(b, bytes) and a[:1] == b"-":
                return a.split(b" ")[0] == b.split(b" ")[0]
            fine = a == b
        elif kind.startswith(b"GEO"):
            fine = placed(args, a, b)
        elif kind in GROUPED:
            fine = grouped(args, a, b, who in self.third)
            if not fine and self.kills and kind == b"XINFO":
                fine = grouped(args, unmoved(a), unmoved(b), who in self.third)
        elif who in self.third:
            fine = timed(args, a, b, self.late(self.begun)) or third(args, a, b)
        else:
            fine = (
                cache.close(a, b, args)
                or timed(args, a, b, self.late(self.begun))
                or containers.same(args, a, b, self.other.ask)
            )
        return fine

    def match(self, who, args, a, b):
        self.replies += 1
        if not self.agree(who, args, a, b):
            raise Wrong(f"client {who} {brief(args)}: {brief(a)} instead of {brief(b)}")

    def do_do(self, who, args):
        if self.busy(who) or self.cool(args, True):
            return
        a, b = self.pair(who)
        kind = args[0].upper()
        got = a.ask(args)
        failed = got is None or isinstance(got, bytes) and got[:1] in b"-*_"
        if kind == b"XADD" and b"*" in args and not failed:
            at = args.index(b"*", 2)
            want = b.ask([*args[:at], got[1], *args[at + 1 :]])
            return self.match(who, args, got, want)
        if b"~" in args and kind in (b"XADD", b"XTRIM") and not failed:
            containers.leveled(args, got, self.mine.ask, self.other.ask)
            return
        if kind == b"SPOP" and got is not None and not isinstance(got, bytes):
            got = got[1] if got[:1] == (b"~",) else got
            if not containers.popped(args, got, self.other.ask):
                raise Wrong(f"{args}: a wrong {brief(got)}")
            return
        self.match(who, args, got, b.ask(args))

    def do_batch(self, who, requests):
        requests = [args for args in requests if not self.cool(args)]
        if self.busy(who):
            return
        a, b = self.pair(who)
        a.send(*requests)
        b.send(*requests)
        for args in requests:
            self.match(who, args, a.replies.read(), b.replies.read())

    def do_multi(self, who, watched, between, requests, last):
        if self.busy(who) or any(
            self.cool(args)
            for args in [[b"WATCH", *watched], *(x for _, x in between), *requests]
        ):
            return
        held = {a for args in self.waiting.values() for a in args[1:]}
        if (
            self.options.known
            and len(held & {a for args in requests for a in args[1:]}) > 1
        ):
            return
        if watched:
            self.do_do(who, [b"WATCH", *watched])
        for one, args in between:
            if one != who and not (
                self.options.known and watched and args[0].upper() == b"SORT"
            ):
                self.do_do(one, args)
        a, b = self.pair(who)
        for args in ([b"MULTI"], *requests):
            x, y = a.ask(args), b.ask(args)
            if self.options.known and x != y and b"+QUEUED" in (x, y):
                a.ask([b"DISCARD"])
                b.ask([b"DISCARD"])
                return
            self.match(who, args[:1], x, y)
        x, y = a.ask([last]), b.ask([last])
        if self.options.known and watched and x == b"*-1" and isinstance(y, list):
            self.stops += 1
            for args in ([b"MULTI"], *requests, [last]):
                x = a.ask(args)
        lists = isinstance(x, list) and isinstance(y, list) and len(x) == len(y)
        if not lists or last != b"EXEC":
            return self.match(who, [last], x, y)
        run = [
            args for args in requests if args[0].upper() not in (b"DISCARD", b"MULTI")
        ]
        for args, p, q in zip(
            run if len(run) == len(x) else [[b"EXEC"]] * len(x), x, y
        ):
            self.match(who, args, p, q)

    def do_wait(self, who, args):
        if self.busy(who) or self.cool(args):
            return
        for line in self.pair(who):
            line.send(args)
        self.waiting[who] = args

    def blocked(self, line):
        text = plain(line.ask([b"INFO", b"clients"]))
        return int(re.search(rb"blocked_clients:(\d+)", text)[1])

    def settle(self, *lines):
        until = time.time() + 20
        for line in lines:
            while self.blocked(line) > len(self.waiting):
                if time.time() > until:
                    raise Wrong("a closed client still waits")
                time.sleep(0.001)

    def placed(self):
        until = time.time() + 20
        for side, line in enumerate((self.mine, self.other)):
            while True:
                served = sum(self.pair(who)[side].ready(0) for who in self.waiting)
                if self.blocked(line) + served >= len(self.waiting):
                    break
                if time.time() > until:
                    raise Wrong("a waiting client is neither served nor blocked")
                time.sleep(0.001)

    def do_leave(self, who):
        if self.lines[who]:
            for line in self.lines[who]:
                line.close()
        self.lines[who] = None
        self.waiting.pop(who, None)
        self.listening.pop(who, None)
        self.third.discard(who)
        self.settle(self.mine, self.other)

    def do_hello(self, who, version):
        if self.busy(who):
            return
        for line in self.pair(who):
            got = line.ask([b"HELLO", version])
            if isinstance(got, bytes):
                raise Wrong(f"HELLO: {got!r}")
        (self.third.add if version == b"3" else self.third.discard)(who)

    def do_listen(self, who, verb, names):
        if who in self.waiting:
            return
        a, b = self.pair(who)
        a.send([verb, *names])
        b.send([verb, *names])
        for _ in names:
            x, y = a.replies.read(), b.replies.read()
            if x != y:
                raise Wrong(f"{verb} {names}: {x} instead of {y}")
            last = (x[1] if isinstance(x, tuple) else x)[2]
        self.listening[who] = last
        if last == b":0":
            del self.listening[who]

    def do_publish(self, name, text):
        x, y = (
            self.mine.ask([b"PUBLISH", name, text]),
            self.other.ask([b"PUBLISH", name, text]),
        )
        if x != y:
            raise Wrong(f"PUBLISH {name!r}: {x!r} instead of {y!r}")
        for who in self.listening:
            a, b = self.pair(who)
            p, q = [], []
            while b.ready(0.002):
                p.append(a.replies.read())
                q.append(b.replies.read())
            self.replies += len(p)
            if sorted(p, key=repr) != sorted(q, key=repr):
                raise Wrong(f"messages: {brief(p)} instead of {brief(q)}")

    def do_expire(self, name, late):
        if self.cool([b"PEXPIRE", name]) or any(
            name in args for args in self.waiting.values()
        ):
            return
        a, b = (
            self.mine.ask([b"PEXPIRE", name, b"%d" % late]),
            self.other.ask([b"PEXPIRE", name, b"%d" % late]),
        )
        if a != b:
            raise Wrong(f"PEXPIRE {name!r}: {a!r} instead of {b!r}")
        self.hot[name] = time.time() + late / 1000 + 0.03

    def do_wither(self, name, late, fields):
        args = [
            b"HPEXPIRE",
            name,
            b"%d" % late,
            b"FIELDS",
            b"%d" % len(fields),
            *fields,
        ]
        if self.cool(args) or any(name in one for one in self.waiting.values()):
            return
        a, b = self.mine.ask(args), self.other.ask(args)
        if a != b:
            raise Wrong(f"{args}: {a!r} instead of {b!r}")
        self.withering.add(name)
        self.hot[name] = time.time() + late / 1000 + 0.03

    def do_sleep(self, seconds):
        time.sleep(seconds)

    def do_rewrite(self):
        self.mine.ask([b"BGREWRITEAOF"])

    def do_check(self):
        names = {
            plain(x)
            for ask in (self.mine.ask, self.other.ask)
            for x in ask([b"KEYS", b"*"])
        } - set(self.hot)
        self.compare(names)

    def compare(self, names):
        wrong = differ(
            picture(self.mine.ask, names),
            picture(self.other.ask, names),
            self.late(self.begun),
        )
        if wrong:
            raise Wrong(f"key {wrong[0]!r}: {wrong[1]} instead of {wrong[2]}")

    def do_kill(self, requests, delay, soft):
        self.placed()
        self.woken()
        requests = [args for args in requests if not self.cool(args)]
        control = Line(self.ours)
        control.send(*requests)
        time.sleep(delay)
        if soft:
            self.ours.process.send_signal(signal.SIGTERM)
            try:
                self.ours.process.wait(20)
            except subprocess.TimeoutExpired as e:
                raise Wrong("the server ignores SIGTERM") from e
        else:
            self.ours.kill()
        known = []
        with contextlib.suppress(OSError, EOFError):
            for _ in requests:
                known.append(control.replies.read())
        control.close()
        self.ours.start()
        self.kills += 1
        self.mine = Line(self.ours)
        names = {a for args in requests for a in args[1:]}
        if any(a.upper() in FLUSHES for args in requests for a in args):
            for ask in (self.mine.ask, self.other.ask):
                names |= {plain(x) for x in ask([b"KEYS", b"*"])}
        names = sorted(names - set(self.hot))
        for got, args in zip(known, requests):
            self.match(CLIENTS, args, got, self.other.ask(args))
        here, tried = picture(self.mine.ask, names), []
        there = picture(self.other.ask, names)
        for i in range(len(known), len(requests) + 1):
            slack = self.late(self.begun)
            wrong = [n for n in names if differ({n: here[n]}, {n: there[n]}, slack)]
            if not wrong:
                break
            first = differ(
                {wrong[0]: here[wrong[0]]}, {wrong[0]: there[wrong[0]]}, slack
            )
            tried.append((len(wrong), i, first))
            if i == len(requests):
                raise Wrong(
                    f"after a kill no prefix fits, {len(known)} of {len(requests)} known, the nearest: {min(tried)}"
                )
            self.other.ask(requests[i])
            touched = [requests[i], *self.waiting.values()]
            fresh = {a for args in touched for a in args[1:] if a in there}
            if any(a.upper() in FLUSHES for a in requests[i]):
                fresh = names
            there.update(picture(self.other.ask, fresh))
        for who in range(CLIENTS):
            if self.lines[who]:
                for line in self.lines[who]:
                    line.close()
        self.waiting = {}
        self.settle(self.other)
        mine, other = self.mine, self.other
        self.lines, self.waiting, self.listening, self.third = (
            [None] * CLIENTS,
            {},
            {},
            set(),
        )
        self.mine, self.other = mine, other
        after = counts(self.mine.ask)
        for (name, group, one), (peer, count) in counts(self.other.ask).items():
            if after.get((name, group, one), (peer, count)) != (peer, count):
                open_ones = [a for args in requests[len(known) :] for a in args]
                if not any(name in a for a in open_ones):
                    raise Wrong(
                        f"after a kill {name} {group} {one}: {after[name, group, one]} instead of {(peer, count)}"
                    )
                claim = [b"XCLAIM", name, group, peer, b"0", one]
                claim += [b"RETRYCOUNT", after[name, group, one][1], b"JUSTID"]
                if self.other.ask(claim) == []:
                    self.mine.ask(claim)
        self.do_check()

    def do_alone(self, requests):
        self.mine.send(*requests)
        for args in requests:
            got = self.mine.replies.read()
            self.replies += 1
            self.refused = getattr(self, "refused", 0) + (
                isinstance(got, bytes) and got.startswith(b"-OOM")
            )

    def do_same(self):
        before, born = picture(self.mine.ask), ages(self.mine.ask)
        self.ours.kill()
        self.kills += 1
        self.mine.close()
        self.ours.start()
        self.mine = Line(self.ours)
        after = picture(self.mine.ask, [*before])
        found = plain(self.mine.ask([b"INFO", b"stats"])).split(b"evicted_keys:")[1]
        spare = int(found.split(b"\r")[0])
        gone = [name for name in before if after[name][0] == b"+none"]
        for name, late in ages(self.mine.ask).items():
            limit = 1500 + self.late(self.begun)
            early = born.get(name, late) - late
            if early > limit or -early > limit and name[2] != b"consumer":
                raise Wrong(f"after a restart, {name} is {early} ms older")
        if len(gone) <= spare:
            before = {name: x for name, x in before.items() if name not in gone}
            after = {name: x for name, x in after.items() if name not in gone}
        wrong = differ(after, before)
        if wrong:
            raise Wrong(
                f"after a restart, key {wrong[0]!r}: {wrong[1]} instead of {wrong[2]}"
            )


GROUPED = {b"XINFO", b"XPENDING", b"XREADGROUP", b"XREAD", b"XCLAIM", b"XAUTOCLAIM"}
FIELD_TIMES = {
    b"HTTL": b"TTL",
    b"HPTTL": b"PTTL",
    b"HEXPIRETIME": b"EXPIRETIME",
    b"HPEXPIRETIME": b"PEXPIRETIME",
}
DATED = set(
    b"HEXPIRE HPEXPIRE HEXPIREAT HPEXPIREAT HTTL HPTTL HEXPIRETIME HPEXPIRETIME HPERSIST HGETDEL HGETEX HSETEX".split()
)
CENTRES = [(13.4, 52.5, 0.1), (0, 0, 30), (-179.9, 80, 5)]
GATHER = b"""local at, out = 1, {}
while at <= #ARGV do
  local n, c = tonumber(ARGV[at]), {}
  for j = 1, n do c[j] = ARGV[at + j] end
  at = at + n + 1
  out[#out + 1] = redis.%s(unpack(c))
end
%s"""
ENDS = [
    b"return out",
    b"return out",
    b"return out",
    b"error('stopped')",
    b"return redis.call('nosuch')",
    b"return nil + 1",
]
GREEDY = b"local t = {} for i = 1, 100000000 do t[i] = string.rep('x', 1000) .. i end"


def script(rng, requests, ends=ENDS):
    body = GATHER % (rng.choice([b"pcall", b"pcall", b"call"]), rng.choice(ends))
    return [
        b"EVAL",
        body,
        b"0",
        *[x for args in requests for x in (b"%d" % len(args), *args)],
    ]


def inner(args):
    found, at = [], 3
    while at < len(args):
        n = int(args[at])
        found.append(args[at + 1 : at + 1 + n])
        at += n + 1
    return found


def lasting(args):
    kind, words = args[0].upper(), [x.upper() for x in args]
    places = [2] if kind in (b"HEXPIRE", b"HPEXPIRE") else []
    if kind in (b"HGETEX", b"HSETEX"):
        places = [i + 1 for i, x in enumerate(words) if x in (b"EX", b"PX")]
    return [
        b"200000000" if i in places and x.isdigit() and 0 < int(x) < 10**8 else x
        for i, x in enumerate(args)
    ]


def dated(rng):
    while True:
        args = containers.request_time(rng)
        if args[0] in DATED:
            if len(args) > 1 and rng.random() < 0.7:
                args[1] = rng.choice([b"w1", b"w2"])
            return lasting(args)


def positions(rng):
    while True:
        args = geo.command(rng, rng.choice(CENTRES))
        words = {x.upper() for x in args}
        stores = args[0] == b"GEOSEARCHSTORE" or b"STORE" in words
        if b"STOREDIST" not in words and not (
            stores and (b"COUNT" in words or geo.tiny(args))
        ):
            return args


def special(rng, sure):
    pick = rng.random()
    if pick < 0.35:
        return containers.request_group(rng)
    if pick < 0.6:
        return dated(rng)
    if pick < 0.72:
        return positions(rng)
    if pick < 0.85:
        return list(rng.choice([*hyper.commands(rng, 400)]))
    return script(
        rng, [anything(rng, True, False) for _ in range(rng.choice([1, 3, 10, 60]))]
    )


def anything(rng, sure=False, scripts=True):
    while True:
        if rng.random() < 0.2:
            args = special(rng, sure)
            if sure and b"FOO" in args:
                continue
            if args[0] == b"EVAL" and not scripts:
                continue
        elif rng.random() < 0.4:
            args = cache.command(rng)
        else:
            made = rng.choice(
                [
                    containers.request,
                    containers.request_set,
                    containers.request_list,
                    containers.request_sorted,
                    containers.request_mix,
                    containers.request_name,
                    containers.request_stream,
                ]
            )
            args = made(rng)
        kind = args[0].upper()
        if (
            b"1e400" in args
            or b"IDLETIME" in args
            or kind in ALONE
            or kind == b"DBSIZE"
            or kind in FLUSHES
            and rng.random() < 0.97
        ):
            continue
        if sure and (
            kind in UNSURE or b"~" in args or kind == b"XADD" and b"*" in args
        ):
            continue
        if kind == b"XADD" and rng.random() < 0.1:
            args = [b"XADD", args[1], b"*", b"f", b"v"]
            if sure:
                continue
        return lasting(args)


def patient(rng):
    lists, sorts, sides = [b"l1", b"l2", b"l3"], [b"z1", b"z2"], [b"LEFT", b"RIGHT"]
    some = [rng.choice(lists) for _ in range(rng.choice([1, 1, 2, 3]))]
    both = [rng.choice(sorts) for _ in range(rng.choice([1, 2]))]
    flows = rng.choice([[b"x1"], [b"x2"], [b"x1", b"x2"]])
    return rng.choice(
        [
            [rng.choice([b"BLPOP", b"BRPOP"]), *some, b"0"],
            [
                b"BLMOVE",
                rng.choice(lists),
                rng.choice(lists),
                rng.choice(sides),
                rng.choice(sides),
                b"0",
            ],
            [b"BRPOPLPUSH", rng.choice(lists), rng.choice(lists), b"0"],
            [
                b"BLMPOP",
                b"0",
                b"%d" % len(some),
                *some,
                rng.choice(sides),
                b"COUNT",
                b"2",
            ],
            [rng.choice([b"BZPOPMIN", b"BZPOPMAX"]), *both, b"0"],
            [b"BZMPOP", b"0", b"%d" % len(both), *both, rng.choice([b"MIN", b"MAX"])],
            [
                b"XREAD",
                b"BLOCK",
                b"0",
                b"STREAMS",
                *flows,
                *(rng.choice([b"$", b"0", b"30"]) for _ in flows),
            ],
            [
                b"XREADGROUP",
                b"GROUP",
                rng.choice([b"g", b"h"]),
                rng.choice([b"c1", b"c2"]),
                *rng.choice([[], [b"NOACK"], [b"COUNT", b"1"]]),
                b"BLOCK",
                b"0",
                b"STREAMS",
                *flows,
                *(b">" for _ in flows),
            ],
        ]
    )


NAMES = [
    b"h1",
    b"h2",
    b"w1",
    b"big",
    b"s1",
    b"s2",
    b"large",
    b"l1",
    b"l2",
    b"long",
    b"z1",
    b"z2",
    b"wide",
    b"x1",
    b"x2",
    b"a",
    b"n1",
]


def step(rng):
    pick, who = rng.random(), rng.randrange(CLIENTS)
    if pick < 0.6:
        return "do", who, anything(rng)
    if pick < 0.7:
        return (
            "batch",
            who,
            [anything(rng, True) for _ in range(rng.choice([2, 10, 60]))],
        )
    if pick < 0.8:
        watched = rng.sample(NAMES, rng.choice([1, 2])) if rng.random() < 0.4 else []
        between = (
            [
                (rng.randrange(CLIENTS), anything(rng))
                for _ in range(rng.choice([0, 1, 2]))
            ]
            if watched
            else []
        )
        requests = [
            patient(rng) if rng.random() < 0.05 else anything(rng, True)
            for _ in range(3000 if rng.random() < 0.01 else rng.choice([1, 3, 12]))
        ]
        return (
            "multi",
            who,
            watched,
            between,
            requests,
            b"EXEC" if rng.random() < 0.95 else b"DISCARD",
        )
    if pick < 0.86:
        return "wait", who, patient(rng)
    if pick < 0.88:
        return "leave", who
    if pick < 0.9:
        return "hello", who, rng.choice([b"2", b"3"])
    if pick < 0.915:
        verb = rng.choice(
            [b"SUBSCRIBE", b"SUBSCRIBE", b"UNSUBSCRIBE", b"PSUBSCRIBE", b"PUNSUBSCRIBE"]
        )
        names = [b"news*", b"*", b"s?ort"] if verb[:1] == b"P" else CHANNELS
        return "listen", who, verb, rng.sample(names, rng.choice([1, 2]))
    if pick < 0.945:
        return (
            "publish",
            rng.choice(CHANNELS),
            bytes(rng.randrange(256) for _ in range(20)) * rng.choice([1, 1, 200]),
        )
    if pick < 0.97:
        if rng.random() < 0.3:
            fields = [b"f%d" % rng.randrange(60) for _ in range(rng.choice([1, 5, 60]))]
            name = rng.choice([b"w1", b"w2", b"h1"])
            return "wither", name, rng.choice([1, 20, 150]), fields
        return "expire", rng.choice(NAMES), rng.choice([1, 20, 150])
    if pick < 0.98:
        return "sleep", rng.choice([0.001, 0.02])
    if pick < 0.985:
        return ("rewrite",)
    if pick < 0.99:
        return ("check",)
    requests = [anything(rng, True) for _ in range(rng.choice([0, 1, 5, 60, 300]))]
    return (
        "kill",
        requests,
        rng.choice([0, 0, 0.0005, 0.002, 0.02]),
        rng.random() < 0.15,
    )


def scattered(rng, args, spread):
    at = (
        2
        if args[0].upper() in (b"XGROUP", b"XINFO", b"OBJECT", b"BITOP", b"PFDEBUG")
        else 1
    )
    if len(args) > at:
        args[at] += b":%d" % rng.randrange(spread)
    return args


def large(rng):
    size = rng.choice([1, 1000, 30000, 100000, 400000, 1 << 20, 4 << 20])
    key = rng.choice([b"l1", b"s1", b"z1", b"h1", b"big", b"a"])
    piece = b"x" * rng.choice([1, 10, 100, 1000])
    n = min(size // len(piece) + 1, 100000)
    texts = [b"%d" % i + piece for i in range(n)]
    pick = rng.randrange(8)
    if pick == 0:
        return [[b"SET", key, b"x" * size]]
    if pick == 1:
        return [[b"APPEND", key, b"x" * (size // 4)]] * 4
    if pick == 2:
        return [[b"DEL", b"l1"], [b"RPUSH", b"l1", *texts]]
    if pick == 3:
        less = rng.choice([1, 5, n // 2])
        return [
            [b"DEL", b"s1"],
            [b"SADD", b"s1", *texts],
            [b"SPOP", b"s1", b"%d" % (n - less)],
        ]
    if pick == 4:
        fields = [x for one in texts for x in (one, piece)]
        return [[b"DEL", b"h1"], [b"HSET", b"h1", *fields], [b"HDEL", b"h1", *texts]]
    if pick == 5:
        body = b"for i = 1, %d do redis.pcall('SET', KEYS[1], ARGV[1]) end" % n
        return [[b"EVAL", body, b"1", b"a", piece]]
    verb = rng.choice([b"SET", b"APPEND", b"RPUSH", b"PUBLISH"])
    name = b"l1" if verb == b"RPUSH" else b"a"
    end = [b"EXEC"] if rng.random() < 0.9 else [b"DISCARD"]
    return [[b"MULTI"], *[[verb, name, piece]] * min(n, 20000), end]


def crowded(rng):
    if rng.random() < 0.03:
        return ("same",)
    if rng.random() < 0.02:
        return "alone", large(rng)
    if rng.random() < 0.05:
        return ("rewrite",)
    spread = rng.choice([1, 30, 400])
    requests = []
    for _ in range(rng.choice([1, 20, 200])):
        args = anything(rng, False, False)
        if args[0].upper().startswith((b"BL", b"BR", b"BZ", b"PEXPIRE", b"EXPIRE")):
            continue
        args = scattered(rng, args, spread)
        if rng.random() < 0.05:
            some = [
                scattered(rng, anything(rng, True, False), spread)
                for _ in range(rng.choice([2, 20, 200]))
            ]
            args = script(
                rng, [args, *some], [*ENDS, GREEDY] if rng.random() < 0.02 else ENDS
            )
        requests.append(args)
    return "alone", requests


def settings(rng, options):
    options.rewrite = rng.choice([1000, 20000, 1 << 20])
    options.sync = rng.choice(["always", "everysec", "no"])
    if not options.crowded:
        return ()
    policy = rng.choice(["noeviction", "allkeys-lru"])
    return (
        "--maxmemory",
        rng.choice([100000, 1 << 20, 4 << 20]),
        "--maxmemory-policy",
        policy,
    )


def keep(options, work, storm, name, error):
    if not options.keep:
        return
    folder = Path(options.keep) / f"{name}-{time.time_ns()}"
    folder.mkdir(parents=True)
    with gzip.open(folder / "trace.gz", "wt") as out:
        for when, who, verb, what in TRACE:
            for one in what if verb == "sends" else [what]:
                print(f"{when:.6f} {who} {verb} {one!r}", file=out)
    text = [error]
    for side in (storm.ours, storm.theirs):
        with contextlib.suppress(OSError, EOFError, TypeError, AttributeError):
            now = picture(Line(side).ask)
            text += [f"{side.name} {key!r} {value!r}" for key, value in now.items()]
    (folder / "state.txt").write_text("\n".join(text))
    for one in Path(work).rglob("*"):
        if one.is_file() and one.stat().st_size < 1 << 26:
            (folder / one.name).write_bytes(one.read_bytes())


def opened(options, work, limits=()):
    for _ in range(9):
        with contextlib.suppress(Taken):
            return Storm(options, work, limits)
    raise Taken("no free port")


def attempt(options, steps, limits, until=float("inf"), name=None):
    with tempfile.TemporaryDirectory(dir=options.work) as work:
        TRACE.clear()
        RECORDS[:] = [options.keep] if options.keep else []
        storm = opened(options, work, limits)
        done = []
        try:
            for one in steps:
                if time.time() > until:
                    break
                done.append(one)
                note("storm", "does", one[0])
                try:
                    storm.run(one)
                    continue
                except (Wrong, AssertionError) as e:
                    error = str(e)[:1500]
                except (EOFError, OSError) as e:
                    time.sleep(0.2)
                    state = storm.ours.ended()
                    error = f"{type(e).__name__} {e}, the server: {state}"
                if name:
                    keep(options, work, storm, name, error)
                return done, error, storm
            return done, None, storm
        finally:
            storm.close()


def halves(options, limits, steps, seconds):
    until, n = time.time() + seconds, 2
    while len(steps) > 1 and time.time() < until:
        size = max(1, len(steps) // n)
        for at in range(0, len(steps), size):
            fewer = steps[:at] + steps[at + size :]
            try:
                done, error, _ = attempt(options, fewer, limits)
            except Exception:
                continue
            if error:
                steps, n = done, max(2, n - 1)
                break
            if time.time() > until:
                break
        else:
            if size == 1:
                break
            n = min(len(steps), 2 * n)
    return steps


def thinner(options, limits, steps, seconds):
    until, changed = time.time() + seconds, True
    while changed and time.time() < until:
        changed = False
        for i, one in enumerate(steps):
            for j, part in enumerate(one):
                if (
                    not isinstance(part, list)
                    or len(part) < 2
                    or not isinstance(part[0], list)
                ):
                    continue
                size = len(part) // 2
                while size and time.time() < until:
                    at = 0
                    while at < len(part) and time.time() < until:
                        less = part[:at] + part[at + size :]
                        tried = [
                            *steps[:i],
                            (*one[:j], less, *one[j + 1 :]),
                            *steps[i + 1 :],
                        ]
                        error = attempt(options, tried, limits)[1] if less else None
                        if error:
                            steps, one, part, changed = tried, tried[i], less, True
                        else:
                            at += size
                    size //= 2
    return steps


def words(text):
    return [word.encode() for word in text.split()]


def wait(who, text):
    return ("wait", who, words(text))


def do(text):
    return ("do", 0, words(text))


def together(*texts):
    return ("multi", 0, [], [], [words(text) for text in texts], b"EXEC")


FIXED = {
    "a circle": (
        wait(2, "BRPOPLPUSH l2 l3 0"),
        wait(4, "BRPOPLPUSH l3 l2 0"),
        wait(5, "BLMOVE l2 l2 RIGHT LEFT 0"),
        do("RPUSH l2 e8 e7 e4 e1 e0"),
    ),
    "the oldest first": (
        wait(1, "BRPOP l3 0"),
        wait(2, "BLMOVE l2 l3 RIGHT LEFT 0"),
        wait(4, "BLMOVE l3 l2 LEFT LEFT 0"),
        do("RPUSH l2 e9"),
    ),
    "drained before the next": (
        wait(1, "BRPOP l3 0"),
        wait(2, "BLMOVE l2 l3 RIGHT LEFT 0"),
        wait(4, "BLPOP l3 l2 0"),
        do("RPUSH l2 e9"),
    ),
    "a chain": (
        wait(0, "BLPOP l4 0"),
        wait(1, "BLMOVE l2 l3 LEFT LEFT 0"),
        wait(2, "BLMOVE l1 l2 LEFT LEFT 0"),
        wait(3, "BLMOVE l3 l4 LEFT LEFT 0"),
        wait(4, "BLPOP l4 l3 l2 l1 0"),
        do("RPUSH l1 e9"),
    ),
    "two lists at once": (
        wait(1, "BLPOP l1 l2 0"),
        wait(2, "BLPOP l2 0"),
        wait(4, "BLPOP l2 l1 0"),
        together("RPUSH l2 a", "RPUSH l1 b c"),
    ),
    "filled again": (
        wait(1, "BLPOP l1 0"),
        wait(2, "BLPOP l2 0"),
        together("RPUSH l2 a", "DEL l2", "RPUSH l1 b", "RPUSH l2 c"),
    ),
    "another name": (
        wait(1, "BLPOP l1 0"),
        wait(2, "BZPOPMIN z1 0"),
        do("RPUSH l2 a b"),
        do("RENAME l2 l1"),
        do("ZUNIONSTORE z1 1 s1"),
        do("ZADD z1 1 m"),
    ),
    "a script": (
        wait(1, "BLPOP l1 0"),
        wait(2, "BLPOP l2 0"),
        (
            "do",
            0,
            [b"EVAL", b"for i = 1, 3 do redis.call('RPUSH', 'l' .. i, i) end", b"0"],
        ),
    ),
    "a stream and a list": (
        wait(1, "BLPOP l1 0"),
        wait(2, "XREAD BLOCK 0 STREAMS x1 $"),
        wait(4, "BLMOVE l2 l1 LEFT LEFT 0"),
        together("XADD x1 5-1 f v", "RPUSH l2 a", "RPUSH l1 b"),
    ),
    "a group": (
        do("XGROUP CREATE x1 g $ MKSTREAM"),
        wait(1, "XREADGROUP GROUP g c BLOCK 0 STREAMS x1 >"),
        wait(2, "BLPOP l1 0"),
        do("XADD x1 5-1 f v"),
        do("RPUSH l1 a"),
    ),
    "too many arguments": (together("RPOP l3 1 2", "SET a 1"), do("GET a")),
}


NOT_QUEUED = set(
    words(
        "multi exec discard watch quit reset shutdown debug monitor sync psync hello auth subscribe psubscribe "
        "ssubscribe unsubscribe punsubscribe sunsubscribe client config command slowlog pubsub xgroup xinfo"
        " replicaof slaveof failover flushall "
        "flushdb swapdb select bgrewriteaof bgsave save"
    )
)


def fixed(options):
    faults = 0
    for name, steps in FIXED.items():
        error = attempt(
            options, (*steps, ("check",)), settings(random.Random(name), options)
        )[1]
        if error:
            faults += 1
            print(f"== {name}\n{error}")
    with tempfile.TemporaryDirectory(dir=options.work) as work:
        storm = opened(options, work)
        try:
            for reply in storm.other.ask([b"COMMAND", b"LIST"]):
                name = plain(reply)
                if (
                    b"|" in name
                    or name in NOT_QUEUED
                    or b"unknown command" in str(storm.mine.ask([name])).encode()
                ):
                    continue
                faults += queued(storm.mine.ask, storm.other.ask, name)
        finally:
            storm.close()
    return faults


def queued(mine, other, name):
    for count in range(12):
        found = []
        for ask in (mine, other):
            ask([b"MULTI"])
            found.append(ask([name, *[b"q%d" % i for i in range(count)]]) == b"+QUEUED")
            ask([b"DISCARD"])
        if found[0] != found[1]:
            print(f"== {name} with {count} arguments in MULTI: {found}")
            return 1
    return 0


def work(options, seed, out):
    rng = random.Random(seed)
    totals = [0, 0, 0, 0]
    until = time.time() + options.seconds
    turn = 0
    while time.time() < until:
        turn += 1
        name = options.name or f"{seed}.{turn}"
        rng = random.Random(name)
        limits = settings(rng, options)
        count = (
            rng.choice([200, 2000, 10000])
            if not options.crowded
            else rng.choice([50, 300, 1000])
        )
        make = crowded if options.crowded else step
        steps = (make(rng) for _ in range(count))
        try:
            done, error, storm = attempt(options, steps, limits, until, name)
        except Exception:
            out.put(("fault", name, limits, "", traceback.format_exc()[-1500:], []))
            continue
        more = (storm.replies, storm.kills, 1, storm.stops)
        totals = [a + b for a, b in zip(totals, more)]
        if error:
            small, note = done, ""
            if options.shrink:
                again = [attempt(options, done, limits)[1] for _ in range(2)]
                note = f"{sum(1 for x in again if x)} of 2 repeats fail"
                if any(again):
                    small = halves(options, limits, done, options.shrink)
                    small = thinner(options, limits, small, options.shrink / 2)
                    error = attempt(options, small, limits)[1] or error
            out.put(
                (
                    "fault",
                    name,
                    (options.rewrite, options.sync, *limits),
                    note,
                    error,
                    small,
                )
            )
            if options.first or options.name:
                break
    out.put(("done", seed, *totals))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("server")
    parser.add_argument("--seconds", type=float, default=20)
    parser.add_argument("--floor", type=int, default=1000, help="fail below so many")
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--shrink", type=float, default=0)
    parser.add_argument("--crowded", action="store_true")
    parser.add_argument("--first", action="store_true")
    parser.add_argument("--name", help="repeat one round")
    parser.add_argument("--work", default=None)
    parser.add_argument("--keep", help="a folder for the whole input of each report")
    parser.add_argument(
        "--known",
        action="store_true",
        help="pass over differences that wait for a repair",
    )
    options = parser.parse_args()
    if not shutil.which("redis-server"):
        sys.exit("redis-server is not installed")
    out, faults, totals = (
        Queue(),
        0 if options.crowded or options.name else fixed(options),
        [0, 0, 0, 0],
    )
    jobs = [
        Process(target=work, args=(options, options.seed + i, out))
        for i in range(options.jobs)
    ]
    for job in jobs:
        job.start()
    left = len(jobs)
    while left:
        kind, name, *rest = out.get()
        if kind == "done":
            left -= 1
            totals = [a + b for a, b in zip(totals, rest)]
            continue
        faults += 1
        limits, note, error, steps = rest
        print(f"== {name} {limits} {note}\n{error}")
        for one in steps[-60:]:
            print("  ", brief(one, 600))
        sys.stdout.flush()
    print(
        f"{totals[0]} {'commands without a second server' if options.crowded else 'replies'}, {totals[1]} kills, {totals[2]} rounds, {totals[3]} transactions stopped too often, {faults} faults"
    )
    short = not options.name and totals[0] < options.floor
    if short:
        print(f"only {totals[0]} of at least {options.floor}: this tested too little")
    sys.exit(1 if faults or short else 0)


if __name__ == "__main__":
    os.setpgrp()
    main()
