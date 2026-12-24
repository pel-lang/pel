import argparse
import re
import shutil
import socket
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ASIDE = object()


class Peer:
    def __init__(self, port):
        self.sock = socket.create_connection(("127.0.0.1", port), timeout=10)
        self.sock.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
        self.data = b""

    def send(self, *words):
        words = [w if isinstance(w, bytes) else str(w).encode() for w in words]
        text = b"*%d\r\n" % len(words)
        text += b"".join(b"$%d\r\n%b\r\n" % (len(w), w) for w in words)
        self.sock.sendall(text)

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
        if kind in b"+-":
            return line
        if kind == b":":
            return int(rest)
        n = int(rest)
        if n < 0:
            return None
        if kind == b"*":
            return [self.read() for _ in range(n)]
        while len(self.data) < n + 2:
            self.fill()
        text, self.data = self.data[:n], self.data[n + 2 :]
        return text

    def ask(self, *words):
        self.send(*words)
        return self.read()

    def quiet(self, seconds=0.05):
        self.sock.settimeout(seconds)
        try:
            self.fill()
        except (TimeoutError, socket.timeout):
            return True
        finally:
            self.sock.settimeout(10)
        return False

    def closed(self):
        try:
            while True:
                self.fill()
        except (EOFError, ConnectionResetError):
            return True


class Server:
    def __init__(self, command, port):
        self.port = port
        self.process = subprocess.Popen(
            [str(c) for c in command], stdout=subprocess.DEVNULL, stderr=subprocess.PIPE
        )
        for _ in range(200):
            try:
                self.peer().sock.close()
                return
            except OSError:
                if self.process.poll() is not None:
                    break
                time.sleep(0.05)
        raise RuntimeError(f"no server: {self.process.stderr.read()}")

    def peer(self):
        return Peer(self.port)

    def stop(self):
        if self.process.poll() is None:
            self.process.kill()
        self.process.wait()


def free_port():
    with socket.socket() as s:
        s.bind(("127.0.0.1", 0))
        return s.getsockname()[1]


def channels(server):
    out = []
    a, b, c = server.peer(), server.peer(), server.peer()
    out.append(a.ask("SUBSCRIBE", "news"))
    a.send("SUBSCRIBE", "x", "news", "y")
    out += [a.read() for _ in range(3)]
    out.append(b.ask("PSUBSCRIBE", "n*s"))
    out.append(b.ask("PSUBSCRIBE", "h[ae]llo?"))
    out.append(c.ask("PUBLISH", "news", "one"))
    out += [a.read(), b.read()]
    out.append(c.ask("PUBLISH", "hello!", b"\x00\r\n\xff"))
    out.append(b.read())
    out.append(c.ask("PUBLISH", "nobody", "x"))
    out.append(c.ask("PUBSUB", "NUMPAT"))
    out.append(c.ask("PUBSUB", "NUMSUB", "news", "x", "none"))
    out.append(sorted(c.ask("PUBSUB", "CHANNELS")))
    out.append(sorted(c.ask("PUBSUB", "CHANNELS", "?")))
    out.append(a.ask("PING"))
    out.append(a.ask("PING", "text"))
    out.append(a.ask("GET", "x")[:26])
    out.append(a.ask("UNSUBSCRIBE", "x"))
    out.append(a.ask("UNSUBSCRIBE", "never"))
    a.send("UNSUBSCRIBE")
    out.append(sorted([a.read()[1], a.read()[1]]))
    out.append(a.ask("GET", "x"))
    out.append(a.ask("UNSUBSCRIBE"))
    out.append(a.ask("PUNSUBSCRIBE"))
    out.append(a.ask("SUBSCRIBE", "again"))
    out.append(a.ask("PSUBSCRIBE", "again"))
    out.append(c.ask("PUBLISH", "again", "twice"))
    out += [a.read(), a.read()]
    b.sock.close()
    time.sleep(0.1)
    out.append(c.ask("PUBSUB", "NUMPAT"))
    out.append(a.ask("RESET"))
    out.append(c.ask("PUBSUB", "NUMSUB", "again"))
    out.append(c.ask("PUBLISH", "again")[:40])
    out.append(c.ask("SUBSCRIBE")[:40])
    return out


def many_channels(server):
    out = []
    a, b, c = server.peer(), server.peer(), server.peer()
    names = [f"channel:{i}:{'x' * (i % 40)}" for i in range(1500)]
    for part in range(0, len(names), 100):
        a.send("SUBSCRIBE", *names[part : part + 100])
        out += [a.read()[2] for _ in range(100)]
    for name in names[::3]:
        b.send("SUBSCRIBE", name)
        out.append(b.read()[2])
    for name in names[::7]:
        out.append(c.ask("PUBLISH", name, name))
        out.append(a.read())
    for name in names[::2]:
        a.send("UNSUBSCRIBE", name)
    out += [a.read()[2] for _ in names[::2]]
    for name in names[:60]:
        out.append(c.ask("PUBLISH", name, "x"))
    a.sock.close()
    time.sleep(0.1)
    out.append(len(c.ask("PUBSUB", "CHANNELS")))
    out.append(sorted(c.ask("PUBSUB", "CHANNELS", "channel:12*")))
    return out


def clients(server):
    out = []
    a, b = server.peer(), server.peer()
    first, second = a.ask("CLIENT", "ID"), b.ask("CLIENT", "ID")
    out.append(second > first)
    out.append(a.ask("CLIENT", "GETNAME"))
    out.append(a.ask("CLIENT", "SETNAME", "worker"))
    out.append(a.ask("CLIENT", "GETNAME"))
    out.append(a.ask("CLIENT", "SETNAME", "a b"))
    long = "bull:" + "x" * 60 + ":w:worker"
    for name in ("y" * 64, "y" * 65, "z" * 512, long):
        out.append(a.ask("CLIENT", "SETNAME", name))
        out.append(a.ask("CLIENT", "GETNAME"))
        out.append(f" name={name} age=".encode() in b.ask("CLIENT", "LIST"))
        out.append(f" name={name} age=".encode() in a.ask("CLIENT", "INFO"))
    a.ask("RESET")
    out += [a.ask("CLIENT", "GETNAME"), len(a.ask("HELLO", "2", "SETNAME", long)) > 9]
    out.append(a.ask("CLIENT", "GETNAME"))
    a.ask("CLIENT", "SETNAME", "worker")
    rows = [
        dict(f.split("=", 1) for f in r.split())
        for r in b.ask("CLIENT", "LIST").decode().splitlines()
    ]
    out.append(sorted(r["name"] for r in rows if int(r["id"]) in (first, second)))
    mine = next(r for r in rows if int(r["id"]) == second)
    out.append(mine["addr"] == "%s:%d" % b.sock.getsockname())
    out.append([mine[k] for k in ("db", "sub", "psub", "multi", "flags")])
    out.append(b.ask("CLIENT", "KILL", "ID", first))
    out.append(a.closed())
    out.append(b.ask("CLIENT", "KILL", "ID", first))
    out.append(b.ask("CLIENT", "KILL", "127.0.0.1:1"))
    c = server.peer()
    out.append(c.ask("PING"))
    out.append(b.ask("CLIENT", "KILL", "%s:%d" % c.sock.getsockname()))
    out.append(c.closed())
    d = server.peer()
    d.ask("SUBSCRIBE", "x")
    out.append(b.ask("CLIENT", "KILL", "TYPE", "pubsub"))
    out.append(d.closed())
    out.append(b.ask("CLIENT", "KILL", "ID", second, "SKIPME", "yes"))
    out.append(b.ask("CLIENT", "KILL", "ID", second, "SKIPME", "no"))
    out.append(b.closed())
    return out


def settings(server):
    out = []
    a = server.peer()
    out.append(a.ask("CONFIG", "GET", "maxmemory-policy"))
    out.append(a.ask("CONFIG", "SET", "maxmemory-policy", "allkeys-lru"))
    both = a.ask("CONFIG", "GET", "maxmemory-policy", "timeout")
    out.append(sorted(zip(both[::2], both[1::2])))
    out.append(a.ask("CONFIG", "SET", "maxmemory-policy", "noeviction", "timeout", "0"))
    out.append(a.ask("CONFIG", "SET", "timeout", "x")[:41])
    out.append(a.ask("CONFIG", "GET", "nothing"))
    out.append(a.ask("CONFIG", "RESETSTAT"))
    out.append(a.ask("CONFIG", "SET", "requirepass", "secret"))
    out.append(a.ask("PING"))
    b = server.peer()
    out.append(b.ask("PING"))
    out.append(b.ask("GET", "x"))
    out.append(b.ask("AUTH", "wrong"))
    out.append(b.ask("AUTH", "someone", "secret"))
    out.append(b.ask("AUTH", "secret"))
    out.append(b.ask("GET", "x"))
    c = server.peer()
    out.append(c.ask("AUTH", "default", "secret"))
    d = server.peer()
    out.append(d.ask("HELLO", "2", "AUTH", "default", "secret")[4:6])
    out.append(d.ask("PING"))
    out.append(a.ask("CONFIG", "SET", "requirepass", ""))
    e = server.peer()
    out.append(e.ask("PING"))
    out.append(e.ask("AUTH", "x"))
    out.append(e.ask("ROLE"))
    return out


def transactions(server):
    out = []
    a, b = server.peer(), server.peer()
    out.append(a.ask("DEL", "k", "n"))
    out.append(a.ask("MULTI"))
    out += [
        a.ask("SET", "k", "v"),
        a.ask("INCR", "n"),
        a.ask("GET", "k"),
        a.ask("EXEC"),
    ]
    out += [
        a.ask("WATCH", "k"),
        b.ask("SET", "k", "w"),
        a.ask("MULTI"),
        a.ask("GET", "k"),
        a.ask("EXEC"),
    ]
    out += [a.ask("WATCH", "k"), a.ask("MULTI"), a.ask("GET", "k"), a.ask("EXEC")]
    out += [a.ask("MULTI"), a.ask("NOPE")[:20], a.ask("EXEC")]
    out += [a.ask("MULTI"), a.ask("SET", "k", "z"), a.ask("DISCARD"), a.ask("GET", "k")]
    big = b"y" * 50000
    out += [a.ask("SET", "big", big), a.ask("MULTI")]
    out += [a.ask("GET", "big") for _ in range(6)]
    out.append(a.ask("EXEC") == [big] * 6)
    out += [b.ask("SUBSCRIBE", "news"), a.ask("MULTI"), a.ask("PUBLISH", "news", "x")]
    out += [a.ask("PUBSUB", "NUMSUB", "news"), a.ask("ROLE")[:0], a.ask("PUBLISH", "x")]
    out += [a.ask("EXEC"), a.ask("MULTI"), a.ask("PUBLISH", "news", "y"), a.ask("INFO")]
    out.append(a.ask("TIME"))
    done = a.ask("EXEC")
    out += [done[0], len(done), b"redis_version" in done[1], len(done[2]), b.read()]
    return out


def encodings(server):
    a = server.peer()
    out = []
    names = """hash-max-listpack-entries hash-max-listpack-value list-max-listpack-size
        list-compress-depth set-max-intset-entries set-max-listpack-entries
        set-max-listpack-value zset-max-listpack-entries zset-max-listpack-value
        hll-sparse-max-bytes stream-node-max-bytes stream-node-max-entries
        hash-max-ziplist-entries hash-max-ziplist-value list-max-ziplist-size
        zset-max-ziplist-entries zset-max-ziplist-value""".split()
    values = "0 7 -1 -5 2147483647 2147483648 1kb 2mb x 1x 9223372036854775807 9223372036854775808".split()
    for name in names:
        first = a.ask("CONFIG", "GET", name)
        out.append(first)
        for value in [*values, "-2147483648", "-2147483649", "-", "-0"]:
            out.append(a.ask("CONFIG", "SET", name, value)[:3])
            out.append(a.ask("CONFIG", "GET", name))
        out.append(a.ask("CONFIG", "SET", name.upper(), first[1]))
    out.append(a.ask("CONFIG", "SET", "hash-max-ziplist-entries", "9"))
    out.append(a.ask("CONFIG", "GET", "hash-max-listpack-entries"))
    out.append(
        a.ask(
            "CONFIG", "SET", "hash-max-listpack-entries", "512", "zset-max-nothing", "1"
        )[:4]
    )
    out.append(sorted(a.ask("CONFIG", "GET", "*listpack*")))
    out.append(a.ask("CONFIG", "SET", "hash-max-listpack-entries", "512"))
    return out


def waits(server):
    a, b, c = server.peer(), server.peer(), server.peer()
    try:
        if a.ask("LPUSH", "wide", "x" * 300000) != 1:
            return []
    finally:
        out = [a.ask("DEL", "wide")]
    out += [a.ask("WATCH", "k"), a.ask("RESET"), b.ask("SET", "k", "2"), a.ask("MULTI")]
    out += [a.ask("SET", "k", "3"), a.ask("EXEC")]
    out += [a.ask("MULTI"), a.ask("SET", "k", "4"), a.ask("RESET"), a.ask("GET", "k")]
    a.send("BLPOP", "l", "0")
    a.send("PING")
    b.send("BLPOP", "l", "0")
    a.quiet()
    out += [c.ask("RPUSH", "l", "x" * 300000, "2"), a.read(), a.read(), b.read()]
    a.send("BLPOP", "l", "0")
    a.quiet()
    a.sock.close()
    time.sleep(0.05)
    out += [
        c.ask("RPUSH", "l", "3"),
        c.ask("LRANGE", "l", "0", "-1"),
        c.ask("DEL", "l"),
    ]
    b.send("BLPOP", "l", "0.1")
    c.send("BLPOP", "l", "0.05")
    out += [c.read(), b.read()]
    b.send("BLPOP", "l", "0")
    b.quiet()
    b.sock.sendall(b"*1\r\n$4\r\nPING\r\n" * 20000)
    time.sleep(0.05)
    out += [c.ask("PING"), c.ask("LPUSH", "l", "4"), b.read()]
    out += [b.read() for _ in range(20000)]
    out += [b.ask("PSUBSCRIBE", "x*"), c.ask("PUBSUB", "NUMPAT")]
    d = server.peer()
    out += [
        d.ask("PSUBSCRIBE", "x*"),
        c.ask("PUBSUB", "NUMPAT"),
        d.ask("PSUBSCRIBE", "y*"),
    ]
    out += [c.ask("PUBSUB", "NUMPAT"), d.ask("PUNSUBSCRIBE", "x*")]
    out += [c.ask("PUBSUB", "NUMPAT"), b.ask("PUNSUBSCRIBE"), c.ask("PUBSUB", "NUMPAT")]
    return out


def whole_transactions(server, size=5000000, count=85, lost=0):
    text = bytes(range(250)) * (size // 250)
    a, b, c = server.peer(), server.peer(), server.peer()
    assert b.ask("SET", "n", "0") == b"+OK"
    for k in range(3):
        assert b.ask("SET", f"big{k}", text[k:]) == b"+OK"

    def queue(peer, count):
        assert peer.ask("MULTI") == b"+OK"
        words = [["GET", f"big{k % 3}"] for k in range(count)]
        for w in (["INCR", "n"], *words, ["INCR", "n"]):
            assert peer.ask(*w) == b"+QUEUED"

    for turn in range(2):
        queue(a, count)
        a.send("GET", "n")
        a.send("EXEC") if turn else None
        a.send("PING")
        if not turn:
            assert a.read() == b"+QUEUED" and a.read() == b"+QUEUED"
            a.send("EXEC")
            a.send("PING")
        time.sleep(0.05)
        assert c.ask("GET", "big1") == text[1:]
        if turn:
            assert a.read() == b"+QUEUED"
        assert a.line() == b"*%d" % (count + (4 if not turn else 3))
        assert a.read() == 3 * turn + 1
        for k in range(count):
            assert a.read() == text[k % 3 :]
        assert a.read() == 3 * turn + 2
        assert a.read() == str(3 * turn + 2).encode()
        assert a.read() == b"+PONG"
        assert turn or a.read() == b"+PONG"
        assert b.ask("INCR", "n") == 3 * turn + 3
    if lost:
        queue(a, lost)
        a.send("EXEC")
        assert a.closed()
        assert b.ask("GET", "n") == b"8"
        d = server.peer()
        for _ in range(3):
            queue(d, count)
            d.send("EXEC")
            time.sleep(0.05)
            d.sock.close()
            d = server.peer()
        queue(d, count)
        d.send("EXEC")
        assert len(d.read()) == count + 2
        for _ in range(12):
            assert c.ask("GET", "big1") == text[1:]
    assert b.ask("DEL", "n", "big0", "big1", "big2") == 4
    print("a transaction may have replies of several large buffers")


def deep_queues(server):
    peers = [server.peer() for _ in range(5)]
    text = bytes(range(256)) * 4096
    for k, p in enumerate(peers):
        assert p.ask("MULTI") == b"+OK"
        assert p.ask("SET", f"deep:{k}", "small") == b"+QUEUED"
    for k, p in enumerate(peers[:4]):
        for i in range(12):
            assert p.ask("APPEND", f"deep:{k}:{i % 3}", text) == b"+QUEUED"
    late = peers[4]
    assert late.ask("SET", "deep:4", text)[:4] == b"-ERR"
    assert late.ask("EXEC")[:10] == b"-EXECABORT"
    peers[3].sock.close()
    for k, p in enumerate(peers[:2]):
        assert p.ask("EXEC") == [b"+OK", *[len(text) * (i // 3 + 1) for i in range(12)]]
        assert p.ask("GET", f"deep:{k}:0") == text * 4
    assert peers[2].ask("DISCARD") == b"+OK"
    assert late.ask("GET", "deep:3") is None
    for p in (late, *peers[:3]):
        assert p.ask("MULTI") == b"+OK"
        assert p.ask("SET", "deep:4", text) == b"+QUEUED"
    assert [p.ask("EXEC") for p in (late, *peers[:3])] == [[b"+OK"]] * 4
    slow = [server.peer() for _ in range(8)]
    for p in slow:
        p.send("GET", "deep:0:0")
        p.send("GET", "deep:0:0")
    time.sleep(0.1)
    assert late.ask("MULTI") == b"+OK"
    assert late.ask("INCR", "deep:n") == b"+QUEUED"
    late.send("EXEC")
    assert peers[0].ask("PING") == b"+PONG"
    for p in slow:
        assert p.read() == p.read() == text * 4
    assert late.read() == [1]
    assert late.ask("FLUSHALL") == b"+OK"
    print("four large transactions at once, and EXEC waits for a buffer")


def memory_limit(server):
    out = []
    a = server.peer()
    start = """SET s 1
SET n 5
RPUSH l a b c
SADD t a b
SADD u b c
ZADD z 1 a 2 b
HSET h f 1"""
    calls = """GET s
SET s 2
SET new 2
SETNX s 1
SETEX s 10 v
GETSET s 3
APPEND s x
INCR n
INCRBY n 2
DECR n
DECRBY n 2
INCRBYFLOAT n 1
SETRANGE s 0 a
SETBIT s 1 1
MSET s 1 q 2
MSETNX s 1 q 2
BITOP NOT q s
COPY s q
HSET h g 1
HSETNX h k 1
HMSET h g 2
HINCRBY h f 1
HGET h f
HDEL h f
SADD t c
SREM t a
SMOVE t u b
SINTERSTORE q t u
SUNIONSTORE q t u
SDIFFSTORE q t u
LPUSH l x
RPUSHX l x
LSET l 0 y
LINSERT l BEFORE a q
LMOVE l l LEFT RIGHT
RPOPLPUSH l l
LPOP l
LTRIM l 0 0
ZADD z 3 c
ZINCRBY z 1 a
ZRANGESTORE q z 0 -1
ZUNIONSTORE q 1 z
ZINTERSTORE q 1 z
ZDIFFSTORE q 1 z
HINCRBYFLOAT h f 1
PSETEX s 1000 x
MSETEX 1 s 2
ZREM z a
ZPOPMIN z
EXPIRE s 100
PERSIST s
RENAME s r
GETDEL n
TYPE l
SET s
NOPE
DEL l t u z h r
FLUSHALL"""
    out += [a.ask(*row.split()) for row in start.splitlines()]
    out.append(a.ask("CONFIG", "SET", "maxmemory", "1"))
    out.append(a.ask("CONFIG", "GET", "maxmemory"))
    out += [a.ask(*row.split()) for row in calls.splitlines()]
    out += [a.ask("MULTI"), a.ask("SET", "a", "b"), a.ask("GET", "a"), a.ask("EXEC")]
    out += [
        a.ask("CONFIG", "SET", "maxmemory", "0"),
        a.ask("SET", "a", "b"),
        a.ask("FLUSHALL"),
    ]
    return out


def eviction(server):
    a = server.peer()
    for i in range(4000):
        a.send("SET", f"key:{i}", "x" * 2000)
        a.send("HSET", f"hash:{i}", "a", "x" * 1000, "b", "y" * 1000)
    kinds = [a.read() for _ in range(8000)]
    pool = kinds[1] == 1 or kinds[1] == 2
    count = a.ask("DBSIZE")
    assert count == (8000 if pool else 4000), count
    assert (
        a.ask("CONFIG", "SET", "maxmemory", "4mb", "maxmemory-policy", "allkeys-lru")
        == b"+OK"
    )
    for i in range(2000):
        assert a.ask("SET", f"new:{i % 100}", "z" * 1000) == b"+OK"
    assert a.ask("GET", "new:99") == b"z" * 1000
    left = a.ask("DBSIZE")
    assert 500 < left < 2400, left
    assert a.ask("CONFIG", "SET", "maxmemory", "100tb")[:1] == b"-"
    assert (
        a.ask("CONFIG", "SET", "maxmemory", "0", "maxmemory-policy", "noeviction")
        == b"+OK"
    )
    for i in range(3000):
        assert a.ask("SET", f"key:{i}", "x" * 2000) == b"+OK"
    assert a.ask("DBSIZE") >= 3000
    assert a.ask("FLUSHALL") == b"+OK"
    print(f"a new memory limit left {left} of {count} keys")


def visitors(server):
    a, b, c = server.peer(), server.peer(), server.peer()
    a.ask("CONFIG", "SET", "slowlog-log-slower-than", "-1")
    a.ask("SLOWLOG", "RESET")
    out = [
        a.ask(*words.split())
        for words in (
            "CLIENT",
            "CLIENT foo",
            "CLIENT ID 1",
            "CLIENT SETNAME",
            "CLIENT GETNAME x",
            "CLIENT KILL",
            "CLIENT KILL ID 0",
            "CLIENT KILL ID x",
            "CLIENT KILL TYPE foo",
            "CLIENT KILL USER foo",
            "CLIENT KILL SKIPME maybe",
            "CLIENT KILL MAXAGE x",
            "CLIENT KILL MAXAGE 0",
            "CLIENT KILL foo bar",
            "CLIENT KILL ID 9 9",
            "CLIENT KILL 1.2.3.4:5",
            "CLIENT KILL LADDR 1.2.3.4:5",
            "CLIENT KILL TYPE replica",
            "CLIENT LIST TYPE foo",
            "CLIENT LIST TYPE master",
            "CLIENT LIST ID 0",
            "CLIENT LIST foo",
            "CLIENT LIST TYPE normal ID 7",
            "CLIENT NO-EVICT x",
            "CLIENT NO-EVICT on",
            "CLIENT NO-TOUCH off",
            "CLIENT GETREDIR",
            "CLIENT REPLY",
            "CLIENT REPLY foo",
            "CLIENT PAUSE",
            "CLIENT PAUSE x",
            "CLIENT PAUSE -1",
            "CLIENT PAUSE 1 foo",
            "CLIENT UNPAUSE x",
            "CLIENT UNBLOCK x",
            "CLIENT UNBLOCK 999999",
            "CLIENT UNBLOCK 1 foo",
            "CLIENT SETINFO lib-name",
            "CLIENT SETINFO foo bar",
            "CLIENT SETINFO lib-name redis.py",
            "CLIENT SETINFO lib-ver 1.2.3",
            "SLOWLOG",
            "SLOWLOG foo",
            "SLOWLOG LEN 1",
            "SLOWLOG RESET x",
            "SLOWLOG GET x",
            "SLOWLOG GET -2",
            "SLOWLOG GET 1 2",
            "PUBSUB",
            "PUBSUB foo",
            "PUBSUB NUMPAT x",
            "CONFIG",
            "CONFIG foo",
            "CONFIG GET",
            "CONFIG SET a",
            "CONFIG SET requirepass a b",
            "CONFIG SET maxmemory 1 maxmemory 2",
            "CONFIG RESETSTAT x",
            "CONFIG SET slowlog-max-len 7 maxmemory 1 maxmemory 2",
            "CONFIG GET slowlog-max-len",
            "MEMORY",
            "MEMORY USAGE nokey",
            "MEMORY USAGE k SAMPLES",
            "MEMORY USAGE k SAMPLES -1",
            "MEMORY USAGE k SAMPLE 1",
            "MEMORY PURGE",
        )
    ]
    out += [a.ask("CLIENT", "SETINFO", "lib-name", x) for x in ("a b", "a\n")]

    def shown(peer, *names):
        row = dict(x.partition(b"=")[::2] for x in peer.ask("CLIENT", "INFO").split())
        return [row[n.encode()] for n in names]

    kept = (
        "lib-name",
        "lib-ver",
        "resp",
        "user",
        "redir",
        "sub",
        "multi",
        "qbuf",
        "cmd",
        "flags",
    )
    out += [
        shown(a, *kept),
        a.ask("RESET"),
        shown(a, *kept),
        a.ask("CLIENT", "SETINFO", "lib-name", ""),
    ]
    before = [int(x) for x in shown(a, "tot-net-in", "tot-cmds")]
    after = [int(x) for x in shown(a, "tot-net-in", "tot-cmds")]
    out += [shown(a, *kept), [y - x for x, y in zip(before, after)]]
    number = a.ask("CLIENT", "ID")
    out += [b.ask("CLIENT", "LIST", "ID", str(number), "999999").count(b"\n")]
    out += [b.ask("SET", "k", "v"), b.ask("MEMORY", "USAGE", "k", "SAMPLES", "0") < 100]
    b.send("CLIENT", "REPLY", "OFF")
    b.send("PING")
    b.send("MULTI")
    b.send("GET", "k")
    b.send("EXEC")
    b.send("CLIENT", "REPLY", "SKIP")
    b.send("CLIENT", "REPLY", "ON")
    out += [b.read()]
    b.send("CLIENT", "REPLY", "SKIP")
    b.send("PING", "lost")
    b.send("PING", "seen")
    b.send("CLIENT", "REPLY", "SKIP")
    b.send("SUBSCRIBE", "news")
    out += [b.read(), b.read(), b.ask("RESET")]
    out += [b.ask("SUBSCRIBE", "x"), a.ask("CLIENT", "KILL", "TYPE", "pubsub")]
    out += [b.closed(), a.ask("CLIENT", "KILL", "TYPE", "pubsub")]
    b = server.peer()

    def now(number):
        return re.findall(rb"cmd=(\S+)", a.ask("CLIENT", "LIST", "ID", number))

    i = str(b.ask("CLIENT", "ID"))
    for words in (
        ("ZREVRANGEBYSCORE", "empty", "1", "0"),
        ("GETRANGE", "empty", "0", "1"),
        ("INCRBYFLOAT", "part", "1"),
        ("SORT_RO", "empty"),
        ("GEORADIUS_RO", "empty", "0", "0", "1", "m"),
        ("EVAL_RO", "return 1", "0"),
        ("HSETNX", "part_h", "a", "1"),
        ("GET", "empty"),
        ("BZPOPMIN", "empty", "0.05"),
        ("BRPOPLPUSH", "empty", "other", "0.05"),
        ("MULTI",),
        ("ZRANGEBYSCORE", "empty", "0", "1"),
        ("DISCARD",),
        ("UNLINK", "part", "part_h"),
    ):
        out += [b.ask(*words), now(i)]
    for reason in ((), ("TIMEOUT",), ("ERROR",)):
        i = str(b.ask("CLIENT", "ID"))
        b.send("BLPOP", "empty", "0")
        b.quiet()
        out += [now(i), a.ask("CLIENT", "UNBLOCK", i, *reason), b.read()]
    out += [a.ask("CLIENT", "UNBLOCK", i)]
    i = str(b.ask("CLIENT", "ID"))
    out += [a.ask("CLIENT", "KILL", "ID", i), b.closed()]
    out += [
        c.ask("MULTI"),
        c.ask("SUBSCRIBE", "one", "two"),
        c.ask("PUBLISH", "one", "hello"),
    ]
    out += [c.ask("UNSUBSCRIBE", "two"), c.ask("SUBSCRIBE"), c.ask("EXEC")]
    c = server.peer()
    out += [c.ask("MULTI"), c.ask("SUBSCRIBE", "one", "two"), c.ask("DBSIZE")]
    out += [c.ask("UNSUBSCRIBE", "two"), c.ask("EXEC"), c.read(), c.ask("RESET")]
    out += [a.ask("CLIENT", "KILL", "SKIPME", "yes") > 0, c.closed(), a.ask("PING")]
    out += [a.ask("CLIENT", "KILL", "SKIPME", "no"), a.closed()]
    return out


def claims(server):
    a, b, c = (server.peer() for _ in range(3))
    read = ("XREADGROUP", "GROUP", "g")

    def taken(reply):
        return reply and [[x[0], x[1], x[3]] for x in reply[0][1]]

    out = [a.ask("XGROUP", "CREATE", "x", "g", "0", "MKSTREAM")]
    out += [a.ask("XADD", "x", "1-0", "f", "v"), a.ask(*read, "one", "STREAMS", "x", ">")]
    b.send(*read, "two", "BLOCK", "0", "CLAIM", "300", "STREAMS", "x", ">")
    c.send(*read, "three", "BLOCK", "700", "CLAIM", "99999", "STREAMS", "x", ">")
    begin = time.monotonic()
    out += [taken(b.read()), 0.1 < time.monotonic() - begin < 0.6, c.read()]
    out += [a.ask("XACK", "x", "g", "1-0")]
    b.send(*read, "two", "BLOCK", "0", "CLAIM", "200", "STREAMS", "x", ">")
    b.quiet()
    for words in ("WATCH k", "MULTI", "XADD x 2-0 f v", "XREADGROUP GROUP g one STREAMS x >", "EXEC"):
        out += [a.ask(*words.split())]
    out += [taken(b.read())]
    for ids in ("0 >", "> 0", "0 0", "> >"):
        a.ask("DEL", "y", "z")
        for key in "yz":
            out += [a.ask("XGROUP", "CREATE", key, "g", "0", "MKSTREAM")]
            out += [a.ask("XADD", key, f"{k}-0", "f", "v") for k in (1, 2)]
            out += [a.ask(*read, "one", "COUNT", "1", "STREAMS", key, ">")]
        found = a.ask(*read, "two", "CLAIM", "0", "STREAMS", "y", "z", *ids.split())
        out += [[(x[0], [(e[0], len(e), e[3:]) for e in x[1]]) for x in found]]
    b.send("BLPOP", "l", "0.5")
    b.quiet()
    for words in ("MULTI", "RPUSH l a", "PEXPIRE l 50", "DEBUG SLEEP 0.1", "EXEC"):
        out += [a.ask(*words.split())]
    out += [b.read()]
    return out


def slow_log(server):
    a = server.peer()
    out = [
        a.ask(*words.split())
        for words in (
            "CONFIG SET slowlog-log-slower-than 0 slowlog-max-len 10",
            "SLOWLOG RESET",
            "SLOWLOG LEN",
        )
    ]
    a.ask("CLIENT", "SETNAME", "m" * 300)
    for k in range(20):
        a.ask("GET", str(k))
    out += [
        a.ask("SLOWLOG", "LEN"),
        len(a.ask("SLOWLOG", "GET", "3")),
        len(a.ask("SLOWLOG", "GET", "-1")),
    ]
    rows = a.ask("SLOWLOG", "GET")
    out += [[r[3], r[5], len(r), r[4].count(b":")] for r in rows]
    out += [[x[0] - y[0] for x, y in zip(rows, rows[1:])], a.ask("SLOWLOG", "RESET")]
    a.ask("SADD", "set", *map(str, range(40)))
    a.ask("SADD", "set", "x" * 129, "y" * 128, "z" * 5000)
    a.ask("CONFIG", "SET", "requirepass", "")
    a.ask("AUTH", "secret")
    a.ask("UNKNOWN", "word")
    a.ask("HELLO", "2", "AUTH", "default", "secret")
    a.sock.sendall(b"PING inline\r\n")
    a.read()
    a.ask("MULTI")
    a.ask("INCR", "n")
    a.ask("INCRBYFLOAT", "f", "1.5")
    a.ask("EXEC")
    out += [[r[3] for r in a.ask("SLOWLOG", "GET", "-1")]]
    out += [
        a.ask("CONFIG", "SET", "slowlog-max-len", "2"),
        a.ask("PING"),
        a.ask("SLOWLOG", "LEN"),
    ]
    out += [
        a.ask("CONFIG", "SET", "slowlog-max-len", "0"),
        a.ask("SLOWLOG", "RESET"),
        a.ask("SLOWLOG", "LEN"),
    ]
    out += [
        a.ask(
            "CONFIG",
            "SET",
            "slowlog-max-len",
            "128",
            "slowlog-log-slower-than",
            "10000",
        )
    ]
    out += [
        a.ask("SLOWLOG", "RESET"),
        [a.ask("PING") for _ in range(300)][-1],
        a.ask("SLOWLOG", "LEN"),
    ]
    out += [
        a.ask("CONFIG", "SET", "slowlog-log-slower-than", "-1"),
        a.ask("CONFIG", "GET", "slowlog-log-slower-than"),
    ]
    out += [a.ask("CONFIG", "SET", "slowlog-log-slower-than", "10000")]
    return out


def pauses(server):
    a, b, c = server.peer(), server.peer(), server.peer()

    def blocked():
        return re.search(rb"blocked_clients:(\d+)", a.ask("INFO", "clients"))[1]

    out = [a.ask("SET", "k", "1"), a.ask("CLIENT", "PAUSE", "100000", "WRITE")]
    out += [b.ask("GET", "k"), b.ask("PING"), b.ask("SET", "k"), blocked()]
    b.send("SET", "k", "2")
    b.send("GET", "k")
    b.quiet()
    c.send("EVAL", "return 1", "0")
    c.quiet()
    i = str(a.ask("CLIENT", "ID") + 1)
    out += [blocked(), a.ask("GET", "k"), a.ask("CLIENT", "UNBLOCK", i)]
    out += [a.ask("CLIENT", "PAUSE", "10", "WRITE")]
    b.quiet()
    out += [
        blocked(),
        a.ask("CLIENT", "UNPAUSE"),
        b.read(),
        b.read(),
        c.read(),
        blocked(),
    ]
    out += [b.ask("MULTI"), b.ask("GET", "k"), c.ask("MULTI"), c.ask("INCR", "k")]
    out += [a.ask("CLIENT", "PAUSE", "100000", "WRITE"), b.ask("EXEC")]
    c.send("EXEC")
    c.quiet()
    out += [blocked(), a.ask("CLIENT", "UNPAUSE"), c.read()]
    out += [
        a.ask("MULTI"),
        a.ask("CLIENT", "PAUSE", "100000", "WRITE"),
        a.ask("INCR", "k"),
        a.ask("EXEC"),
    ]
    b.send("PUBLISH", "x", "y")
    b.quiet()
    out += [blocked(), a.ask("CLIENT", "UNPAUSE"), b.read()]
    begin = time.monotonic()
    out += [
        a.ask("CLIENT", "PAUSE", "300"),
        b.ask("GET", "k"),
        0.2 < time.monotonic() - begin < 2,
    ]
    b.send("BLPOP", "empty", "0.3")
    out += [a.ask("CLIENT", "PAUSE", "1"), a.ask("PING"), b.read()]
    return out


def monitors(server):
    a, b, c = server.peer(), server.peer(), server.peer()
    out = [
        a.ask("MONITOR"),
        b.ask("SET", "k", b'a"\\\n\r\t\a\b\0\xff z'),
        b.ask("GET", "k"),
    ]
    out += [
        b.ask("AUTH", "secret"),
        b.ask("CONFIG", "GET", "maxmemory"),
        b.ask("MULTI"),
    ]
    out += [b.ask("INCR", "n"), b.ask("EXEC")]
    b.send("BLPOP", "l", "0")
    b.quiet()
    out += [
        c.ask("RPUSH", "l", "x" * 70000),
        b.read(),
        c.ask("UNKNOWN", "word"),
        c.ask("DEL", "l"),
    ]
    seen = [a.read() for _ in range(9)]
    assert all(re.match(rb"\+\d+\.\d{6} \[0 127\.0\.0\.1:\d+\] \"", x) for x in seen), (
        seen
    )
    out += [x.split(b"] ", 1)[1] for x in seen]
    return out + [a.ask("RESET"), b.ask("PING"), a.quiet()]


def compare(name, run, pel, other):
    mine, real = run(pel), run(other)
    for k, (x, y) in enumerate(zip(mine, real)):
        if x != y:
            raise SystemExit(f"{name} {k}: {x!r}, redis has {y!r}")
    assert len(mine) == len(real)
    print(f"{name}: {len(mine)} replies agree")


OTHER = (
    b"-ERR this server has only database 0 and this connection asked for another one,"
    b" SELECT 0 makes it usable again"
)
ABSENT = b"-ERR DB index is out of range"
STRAYING = [
    (
        "SELECT 1|GET k|SET k one|FLUSHDB|FLUSHALL|DEL k|MULTI|EVAL return(1) 0|PING"
        "|SELECT x|GET k|SELECT 0|GET k",
        [ABSENT] + [OTHER] * 7 + [b"+PONG", b"-ERR value is not an integer or out of range", OTHER, b"+OK", b"zero"],
    ),
    (
        "MULTI|SET k one|SELECT 1|SET k two|EXEC|GET k|EXEC|SELECT 0|GET k",
        [b"+OK", b"+QUEUED", ABSENT, OTHER, b"-EXECABORT", OTHER, OTHER, b"+OK", b"zero"],
    ),
    (
        "MULTI|SELECT 1|SELECT 0|SET k two|DISCARD|GET k|RESET|GET k",
        [b"+OK", ABSENT, b"+QUEUED", OTHER, b"+OK", OTHER, b"+RESET", b"zero"],
    ),
    ("MULTI|SELECT 0|GET k|EXEC|GET k", [b"+OK", b"+QUEUED", b"+QUEUED", [b"+OK", b"zero"], b"zero"]),
    ("SELECT -1|HELLO 2|FLUSHDB|SELECT 0|GET k", [ABSENT, None, OTHER, b"+OK", b"zero"]),
    ("SELECT 1|INFO clients|GET k|SELECT 0|GET k", [ABSENT, None, OTHER, b"+OK", b"zero"]),
    ("SELECT 16|BLPOP l 0|SUBSCRIBE c|SELECT 0|GET k", [ABSENT, OTHER, OTHER, b"+OK", b"zero"]),
    ("CLIENT REPLY SKIP|SELECT 1|FLUSHDB|SELECT 0|GET k", [OTHER, b"+OK", b"zero"]),
    ("select 0|GET k|SELECT 00|GET k", [b"+OK", b"zero", b"-ERR value is not an integer or out of range", b"zero"]),
]


def one_database(server):
    a = server.peer()
    a.ask("SET", "k", "zero")
    for line, wanted in STRAYING:
        for together in (False, True):
            b = server.peer()
            words = [w.split() for w in line.split("|")]
            silent = 2 if words[0][0] == "CLIENT" else 0
            got = []
            for k, x in enumerate(words):
                b.send(*x)
                if not together and k >= silent:
                    got += [b.read()]
            if together:
                got = [b.read() for _ in wanted]
            for x, y in zip(got, wanted, strict=True):
                if y is not None and x != y and not (y == b"-EXECABORT" and x.startswith(y)):
                    raise SystemExit(f"{line}: {x!r} instead of {y!r}")
    text = (
        "local a = redis.pcall('SELECT', 1) local b = redis.pcall('SET', 'k', 'x') local c = redis.pcall('FLUSHDB')"
        " local d = redis.pcall('SELECT', 0) return {a.err, b.err, c.err, d.ok, redis.call('GET', 'k')}"
    )
    shut = b"ERR this server has only database 0 and this script asked for another one"
    if a.ask("EVAL", text, "0") != [ABSENT[1:], shut, shut, b"OK", b"zero"]:
        raise SystemExit("a script goes on after a refused SELECT")
    if not a.ask("EVAL", "redis.call('SELECT', 1) redis.call('FLUSHDB')", "0").startswith(ABSENT):
        raise SystemExit("a script hides a refused SELECT")
    if a.ask("GET", "k") != b"zero":
        raise SystemExit("a refused SELECT has changed the data")
    b = server.peer()
    kept = a.ask("CONFIG", "GET", "busy-reply-threshold")[1]
    a.ask("CONFIG", "SET", "busy-reply-threshold", "100")
    a.send("EVAL", "local t = redis.call('TIME')[1] while redis.call('TIME')[1] - t < 3 do end return 1", "0")
    time.sleep(1)
    got = [b.ask(*x.split()) for x in ("SELECT 1", "MULTI", "SET k x")]
    a.read()
    got += [b.ask(*x.split()) for x in ("EXEC", "SELECT 0", "GET k")]
    if got != [ABSENT, OTHER, OTHER, OTHER, b"+OK", b"zero"]:
        raise SystemExit(f"SELECT beside a long script: {got}")
    a.ask("CONFIG", "SET", "busy-reply-threshold", kept)
    a.ask("FLUSHALL")
    print("nothing but SELECT 0 works after a refused SELECT")


def slow_readers(server):
    a, b = server.peer(), server.peer()
    value = bytes(range(256)) * 4096
    assert a.ask("SET", "big", value) == b"+OK"
    for _ in range(40):
        a.send("GET", "big")
    start = time.time()
    for _ in range(200):
        assert b.ask("PING") == b"+PONG"
    assert time.time() - start < 5
    for _ in range(40):
        assert a.read() == value
    text = b"*1\r\n$4\r\nPING\r\n" * 100000
    a.sock.setblocking(False)
    sent = 0
    got = b""
    while len(got) < 700000:
        try:
            sent += a.sock.send(text[sent : sent + 65536]) if sent < len(text) else 0
        except BlockingIOError:
            pass
        try:
            got += a.sock.recv(1 << 16)
        except BlockingIOError:
            time.sleep(0.001)
    assert got == b"+PONG\r\n" * 100000
    listener = server.peer()
    listener.ask("SUBSCRIBE", "flood")
    message = b"m" * 60000
    heard = [b.ask("PUBLISH", "flood", message) for _ in range(20000)]
    assert heard[0] == 1 and heard[-1] == 0
    assert b.ask("PING") == b"+PONG"
    print("slow readers do not stop the others")


def crowds(server, n):
    peers = [server.peer() for _ in range(n)]
    for round in range(3):
        for k, p in enumerate(peers):
            p.send("SET", f"crowd:{k}", k * round)
        for p in peers:
            assert p.read() == b"+OK"
        for k, p in enumerate(peers):
            p.send("GET", f"crowd:{k}")
        for k, p in enumerate(peers):
            assert p.read() == b"%d" % (k * round)
    for p in peers[::2]:
        p.sock.close()
    more = [server.peer() for _ in range(n // 2)]
    assert all(p.ask("PING") == b"+PONG" for p in more + peers[1::2])
    print(f"{n} clients at once")


def alone(command, work):
    port = free_port()
    file = work / "serve.conf"
    file.write_text(
        f'# a file\nport {port}\nbind 127.0.0.1\nrequirepass "two words"\n'
        "maxclients 3\ntimeout 1\nmaxmemory 3mb\nmaxmemory-policy allkeys-lru\n"
    )
    server = Server([command, file], port)
    try:
        time.sleep(0.2)
        a = server.peer()
        assert a.ask("GET", "x") == b"-NOAUTH Authentication required."
        assert a.ask("AUTH", "two words") == b"+OK"
        assert a.ask("CONFIG", "GET", "maxmemory") == [b"maxmemory", b"3145728"]
        assert a.ask("CONFIG", "GET", "maxclients") == [b"maxclients", b"3"]
        assert a.ask("CONFIG", "SET", "port", "1").startswith(b"-ERR CONFIG SET failed")
        others = [server.peer(), server.peer()]
        extra = server.peer()
        assert extra.line() == b"-ERR max number of clients reached"
        assert extra.closed()
        for k in range(200):
            assert a.ask("SET", f"k{k}", b"v" * 40000) == b"+OK"
        assert a.ask("DBSIZE") < 90
        heard = others[1]
        assert heard.ask("AUTH", "two words") == b"+OK"
        heard.ask("SUBSCRIBE", "x")
        start = time.time()
        assert others[0].closed()
        assert 0.5 < time.time() - start < 4
        assert heard.quiet(1.5)
        b = server.peer()
        b.ask("AUTH", "two words")
        b.send("SHUTDOWN")
        assert b.closed()
        assert server.process.wait(5) == 0
    finally:
        server.stop()
    for words in (
        ["--port", "0"],
        ["--nothing", "1"],
        [work / "missing"],
        ["--maxmemory", "x"],
    ):
        run = subprocess.run([command, *words], capture_output=True, timeout=5)
        assert run.returncode == 2 and run.stderr.startswith(b"serve: "), run
    run = subprocess.run([command, work / "missing"], capture_output=True, timeout=5)
    assert run.stderr.endswith(b": no such file or folder\n"), run
    with socket.create_server(("127.0.0.1", 0)) as taken:
        words = ["--port", str(taken.getsockname()[1])]
        run = subprocess.run([command, *words], capture_output=True, timeout=5)
        assert run.returncode == 2 and run.stderr.endswith(b": the address is in use\n"), run
    file.write_text("port 6379\nport x\n")
    run = subprocess.run([command, file], capture_output=True, timeout=5)
    assert run.stderr == b"serve: cannot use line 2 of the file\n", run
    print("settings, limits, time-outs and shutdown")


def stored(command, work):
    for policy in ("always", "everysec", "no"):
        port = free_port()
        log = work / f"{policy}.log"
        words = [
            command,
            "--port",
            port,
            "--appendonly",
            "yes",
            "--appendfsync",
            policy,
        ]
        words += ["--appendfilename", log]
        server = Server(words, port)
        try:
            a = server.peer()
            for k in range(500):
                assert a.ask("SET", f"k{k}", k) == b"+OK"
            assert a.ask("BGREWRITEAOF").startswith(b"+Background")
            for k in range(500):
                assert a.ask("INCR", f"k{k}") == k + 1
            a.send("SHUTDOWN")
            assert a.closed()
            assert server.process.wait(10) == 0
        finally:
            server.stop()
        server = Server(words, port)
        try:
            a, b = server.peer(), server.peer()
            assert a.ask("PING") == b.ask("PING") == b"+PONG"
            rows = a.ask("CLIENT", "LIST").splitlines()
            assert 2 <= len(rows) <= 3 and all(b"addr=127.0.0.1:" in r for r in rows), (
                rows
            )
            assert b.ask("SUBSCRIBE", "x")[2] == 1 and a.ask("PUBLISH", "x", "y") == 1
            assert a.ask("DBSIZE") == 500
            assert all(a.ask("GET", f"k{k}") == b"%d" % (k + 1) for k in range(500))
        finally:
            server.stop()
    print("three log policies")


def switched(command, work):
    port = free_port()
    folder = work / "later"
    log = folder / "switched.log"
    words = [command, "--port", port, "--appendfilename", log]
    on = [*words, "--appendonly", "yes"]

    def filled(peer, first):
        for k in range(300):
            assert peer.ask("SET", f"k{k}", first + k) == b"+OK"
            assert peer.ask("RPUSH", f"l{k % 7}", first + k) > 0
            assert peer.ask("HSET", f"h{k % 5}", k, first + k) in (0, 1)
        assert peer.ask("SET", "late", "x", "PX", 9000000) == b"+OK"
        assert peer.ask("ZADD", "z", 1.5, "a", 2, "b") in (0, 2)
        assert peer.ask("XADD", "x", f"{first + 1}-1", "f", "v")[:1] != b"-"

    def state(peer):
        keys = [f"k{k}" for k in range(300)]
        rows = [peer.ask("MGET", *keys), peer.ask("DBSIZE")]
        rows += [peer.ask("LRANGE", f"l{k}", 0, -1) for k in range(7)]
        rows += [sorted(peer.ask("HGETALL", f"h{k}")) for k in range(5)]
        rows += [peer.ask("ZRANGE", "z", 0, -1, "WITHSCORES")]
        rows += [peer.ask("XRANGE", "x", "-", "+")]
        assert 0 < peer.ask("PTTL", "late") <= 9000000
        return rows

    def logged(peer):
        return peer.ask("CONFIG", "GET", "appendonly")[1]

    server = Server(words, port)
    try:
        a = server.peer()
        filled(a, 0)
        assert a.ask("CONFIG", "SET", "appendonly", "yes")[:4] == b"-ERR"
        assert logged(a) == b"no" and a.ask("PING") == b"+PONG"
        folder.mkdir()
        assert a.ask("CONFIG", "SET", "appendonly", "maybe")[:4] == b"-ERR"
        assert a.ask("CONFIG", "SET", "appendonly", "yes", "none", 1)[:4] == b"-ERR"
        assert logged(a) == b"no" and not log.exists()
        a.send("CONFIG", "SET", "appendonly", "yes")
        a.send("SET", "k0", "next")
        assert a.read() == b"+OK" and a.read() == b"+OK" and logged(a) == b"yes"
        filled(a, 1000)
        assert a.ask("MULTI") == b"+OK"
        assert a.ask("CONFIG", "SET", "appendonly", "no") == b"+QUEUED"
        assert a.ask("EXEC")[0][:4] == b"-ERR"
        kept = state(a)
    finally:
        server.stop()
    server = Server(on, port)
    try:
        a = server.peer()
        assert state(a) == kept
        size = log.stat().st_size
        assert a.ask("BGREWRITEAOF").startswith(b"+Background")
        assert a.ask("CONFIG", "SET", "appendonly", "no") == b"+OK"
        assert logged(a) == b"no" and a.ask("BGREWRITEAOF")[:4] == b"-ERR"
        size = log.stat().st_size
        filled(a, 5000)
        text = b"y" * 1000000
        assert all(a.ask("SET", f"big{k}", text) == b"+OK" for k in range(200))
        assert a.ask("DEL", *[f"big{k}" for k in range(200)]) == 200
        assert log.stat().st_size == size
        for _ in range(3):
            assert a.ask("CONFIG", "SET", "appendonly", "yes") == b"+OK"
            assert a.ask("INCR", "count") > 0
            assert a.ask("CONFIG", "SET", "appendonly", "no") == b"+OK"
        assert a.ask("CONFIG", "SET", "appendonly", "yes") == b"+OK"
        assert a.ask("SET", "k1", "last") == b"+OK"
        kept = state(a)
    finally:
        server.stop()
    server = Server(on, port)
    try:
        a = server.peer()
        assert state(a) == kept and a.ask("GET", "count") == b"3"
    finally:
        server.stop()
    print("the log can be switched on and off")


def main():
    p = argparse.ArgumentParser()
    p.add_argument("server", type=Path)
    p.add_argument("--clients", type=int, default=500)
    a = p.parse_args()
    with tempfile.TemporaryDirectory() as folder:
        work = Path(folder)
        port = free_port()
        pel = Server([a.server, "--port", port], port)
        real = shutil.which("redis-server")
        other = None
        try:
            if real:
                port = free_port()
                other = Server(
                    [real, "--port", port, "--save", "", "--dir", folder]
                    + ["--enable-debug-command", "yes"],
                    port,
                )
                for run in (
                    channels,
                    many_channels,
                    clients,
                    settings,
                    transactions,
                    encodings,
                    waits,
                    visitors,
                    slow_log,
                    claims,
                    pauses,
                    monitors,
                    memory_limit,
                ):
                    compare(run.__name__, run, pel, other)
            one_database(pel)
            eviction(pel)
            whole_transactions(pel)
            deep_queues(pel)
            slow_readers(pel)
            crowds(pel, a.clients)
        finally:
            pel.stop()
            if other:
                other.stop()
        alone(a.server, work)
        stored(a.server, work)
        switched(a.server, work)


if __name__ == "__main__":
    sys.exit(main())
