from contextlib import contextmanager
from pathlib import Path
import random
import signal
import socket
import struct
import subprocess
import sys
import tempfile
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
from btree_archive import archive, check, run, xxh32
from live_archive import packed, typed
from serve import Peer
import expiry_sweep
import keywalk
import watch_cases
import collection_batches
from tcp_service import HOST, connect, ended, expect
from timed_store import MARKER, encoded, snapshot


OK = b"+OK"
QUEUED = b"+QUEUED"
ABORT = b"-EXECABORT Transaction discarded because of previous errors."
OVERFLOW = b"-ERR increment or decrement would overflow"
NOT_INTEGER = b"-ERR value is not an integer or out of range"
WRONG = b"-WRONGTYPE Operation against a key holding the wrong kind of value"


def frame(*args):
    words = [x if isinstance(x, bytes) else str(x).encode() for x in args]
    return b"*%d\r\n" % len(words) + b"".join(b"$%d\r\n%b\r\n" % (len(w), w) for w in words)


def free_port():
    with socket.socket() as tmp:
        tmp.bind((HOST, 0))
        port = tmp.getsockname()[1]
        assert port != 6379
        return port


@contextmanager
def service(binary, path, count=12, *, damaged=False):
    port = free_port()
    child = subprocess.Popen([binary, path, str(port), str(count)], stdin=subprocess.DEVNULL, stderr=subprocess.PIPE)
    peers = []

    def client():
        p = Peer(port)
        peers.append(p)
        return p

    try:
        limit = time.monotonic() + 8
        while True:
            if child.poll() is not None:
                raise RuntimeError(f"startup failed with {child.returncode}, {child.stderr.read()!r}")
            try:
                control = client()
                break
            except ConnectionRefusedError:
                if time.monotonic() >= limit:
                    raise
                time.sleep(0.02)
        assert control.ask("PING") == b"+PONG"
        yield port, control, client
        if damaged:
            assert child.wait(timeout=5) == 1
        else:
            assert child.poll() is None
            child.kill()
            assert child.wait(timeout=5) == -signal.SIGKILL
    finally:
        if child.poll() is None:
            child.kill()
        child.wait(timeout=5)
        for p in peers:
            p.sock.close()
        errors = child.stderr.read()
        child.stderr.close()
        expected = b"disk_server: cannot start or continue serving\n" if damaged else b""
        if errors != expected:
            raise RuntimeError(errors)


def conversation(binary, path):
    key = b"\0\r\n\xff"
    with service(binary, path) as (port, a, client):
        b = client()
        assert a.ask("DBSIZE") == 0
        with connect((HOST, port)) as sock:
            req = frame("sEt", key, b"")
            for byte in req[:-1]:
                sock.sendall(bytes([byte]))
            assert b.ask("GET", key) is None
            sock.sendall(req[-1:] + frame("gEt", key) + frame("PING") + frame("QUIT"))
            expect(sock, b"+OK\r\n$0\r\n\r\n+PONG\r\n+OK\r\n")
            ended(sock)
        assert b.ask("MGET", key, b"") == [b"", None]
        assert a.ask("MSET", b"", b"a", key, b"b", b"", b"c") == OK
        assert a.ask("MGET", key, b"", "missing", b"") == [b"b", b"c", None, b"c"]
        assert a.ask("EXISTS", key, b"", key) == 3
        assert b.ask("DEL", key, key, "missing") == 1
        assert b.ask("SET", key, 9, "XX") is None
        assert b.ask("SET", key, 7, "NX") == OK
        assert b.ask("SET", key, 9, "NX", "GET") == b"7"
        assert b.ask("SET", key, 9, "XX", "GET") == b"7"
        assert b.ask("SET", key, 8, "NX", "XX") == b"-ERR syntax error"
        assert b.ask("SET", key, 8, "PX", 0) == b"-ERR invalid expire time in 'set' command"
        assert b.ask("GET", key) == b"9"
        assert a.ask("SET", b"x" * 511, b"\xff") == OK
        assert a.ask("MSET", key, "no", b"x" * 512, "bad") == b"-ERR key too long"
        assert a.ask("GET", key) == b"9"
        assert b.ask("SET", "deadline", 1, "PX", 60000) == OK
        assert b.ask("INCRBY", "deadline", -7) == -6
        assert b.ask("SET", "deadline", 3, "KEEPTTL") == OK
        assert 0 < b.ask("TTL", "deadline") <= 60
        assert b.ask("PERSIST", "deadline") == 1
        assert b.ask("PERSIST", "deadline") == 0
        assert b.ask("PTTL", "deadline") == -1
        assert b.ask("PEXPIRE", "deadline", 0) == 1
        assert b.ask("PTTL", "deadline") == -2
        assert a.ask("SET", "short", "yes", "PX", 150) == OK
        assert a.ask("SET", "long", "yes", "EX", 600) == OK
        assert a.ask("MULTI") == OK
        assert a.ask("SET", "unsent", 1) == QUEUED
        assert b.ask("MULTI") == OK
        assert b.ask("SET", "k", -2) == QUEUED
        assert b.ask("INCR", "k") == QUEUED
        assert b.ask("GET", "k") == QUEUED
        assert b.ask("MGET", "k", "unsent") == QUEUED
        assert client().ask("GET", "k") is None
        assert b.ask("EXEC") == [OK, -1, b"-1", [b"-1", None]]
    time.sleep(0.2)
    with service(binary, path) as (_, a, _):
        assert a.ask("MGET", "short", "long", "unsent", "k", key) == [None, b"yes", None, b"-1", b"9"]
        assert 0 < a.ask("PTTL", "long") <= 600000
        assert a.ask("DBSIZE") == 5
        assert a.ask("EXPIRE", "long", -1) == 1
        assert a.ask("GET", "long") is None


def conditional(binary, path):
    with service(binary, path, 3) as (_, a, client):
        b, c = client(), client()
        watch_cases.history(a, b, c)
        watch_cases.rollback(a, b)
        watch_cases.capacity(a, b)
        a.sock.sendall(frame("WATCH", "pipe") + frame("MULTI") + frame("SET", "pipe", "new"))
        assert [a.read() for _ in range(3)] == [OK, OK, QUEUED]
        assert b.ask("SET", "pipe", "old") == OK
        a.sock.sendall(frame("EXEC") + frame("GET", "pipe"))
        assert a.line() == b"*-1" and a.read() == b"old"
        assert a.ask("WATCH", "pipe") == OK
        watch_cases.queue(a, ("SET", "pipe", "abandoned"))
    with service(binary, path, 1) as (_, a, client):
        assert a.ask("GET", "pipe") == b"old"
        assert a.ask("EXEC") == b"-ERR EXEC without MULTI"
        for explicit in (False, True):
            assert a.ask("WATCH", "pipe") == OK
            assert a.ask("SET", "pipe", "committed") == OK
            watch_cases.queue(a, ("DEL", "pipe"))
            if explicit:
                assert a.ask("QUIT") == OK
            a.sock.close()
            a = client()
            assert a.ask("EXEC") == b"-ERR EXEC without MULTI"
            watch_cases.queue(a, ("GET", "pipe"))
            assert a.ask("EXEC") == [b"committed"]
    print("watched edits, rollback, limits, pipelining, restart and slot reuse matched")


def numbers(p):
    minimum = -(1 << 63)
    maximum = (1 << 63) - 1
    assert p.ask("INCR", "n") == 1
    assert p.ask("DECR", "n") == 0
    assert p.ask("INCRBY", "n", minimum) == minimum
    assert p.ask("DECR", "n") == OVERFLOW
    assert p.ask("GET", "n") == str(minimum).encode()
    assert p.ask("INCRBY", "n", maximum) == -1
    assert p.ask("DECRBY", "n", minimum) == b"-ERR decrement would overflow"
    assert p.ask("GET", "n") == b"-1"
    assert p.ask("DECRBY", "n", -1) == 0
    assert p.ask("INCRBY", "n", maximum) == maximum
    assert p.ask("INCR", "n") == OVERFLOW
    assert p.ask("GET", "n") == str(maximum).encode()
    for v in (b"", b"01", b"+1", b"-0", b" 1", b"\x00", b"1.0", str(maximum + 1).encode()):
        assert p.ask("SET", "n", v) == OK
        assert p.ask("INCR", "n") == NOT_INTEGER
        assert p.ask("GET", "n") == v


def limits(binary, path):
    with service(binary, path) as (port, p, client):
        numbers(p)
        assert p.ask("EXEC") == b"-ERR EXEC without MULTI"
        assert p.ask("MULTI") == OK
        assert p.ask("SET", "lost", 1) == QUEUED
        assert p.ask("GET") == b"-ERR wrong number of arguments for 'get' command"
        assert p.ask("EXEC") == ABORT
        assert p.ask("GET", "lost") is None
        assert p.ask("MULTI") == OK
        assert p.ask("SET", "first", "bad") == QUEUED
        assert p.ask("INCR", "first") == QUEUED
        assert p.ask("SET", "other", 2) == QUEUED
        assert p.ask("EXEC") == [OK, NOT_INTEGER, OK]
        assert p.ask("MGET", "first", "other") == [b"bad", b"2"]
        limit = bytes(262144 - 32)
        assert p.ask("SET", b"", limit[:-1]) == OK
        assert p.ask("APPEND", b"", b"\0") == len(limit)
        assert p.ask("APPEND", b"", b"z") == b"-ERR value too large"
        assert p.ask("GET", b"") == limit
        for cmd in ("MSET", "SET"):
            extended = limit + b"!"
            assert len(frame(cmd, b"", extended)) <= 262144
            assert p.ask(cmd, b"", extended) == b"-ERR value too large"
            assert p.ask("GET", b"") == limit
        big = bytes(range(256)) * 640
        assert p.ask("SET", "large", big) == OK
        assert p.ask("MULTI") == OK
        assert p.ask("SET", "prior", "uncommitted") == QUEUED
        assert p.ask("MGET", "large", "large") == QUEUED
        assert p.ask("EXEC") == b"-ERR reply too large"
        assert p.ask("GET", "prior") is None
        assert p.ask("MULTI") == OK
        assert p.ask("SET", "queued", big) == QUEUED
        assert p.ask("SET", "full", big) == b"-ERR transaction too large"
        assert p.ask("EXEC") == ABORT
        assert p.ask("MGET", "queued", "full") == [None, None]
        assert p.ask("MULTI") == OK
        assert p.ask("SET", "lost", "no") == QUEUED
        assert p.ask("DISCARD") == OK
        assert p.ask("GET", "lost") is None
        with connect((HOST, port)) as sock:
            sock.sendall(b"*1\r\n!4\r\nTEST\r\n")
            expect(sock, b"-ERR invalid or oversized request\r\n")
            ended(sock)
        clients = [p, client(), client()]
        for peer in clients:
            peer.sock.sendall(frame("INCR", "counter") * 32)
        batches = [[peer.read() for _ in range(32)] for peer in clients]
        assert all(sorted(xs) == xs for xs in batches)
        assert sorted(sum(batches, [])) == list(range(1, 97))
    with service(binary, path) as (_, p, _):
        assert p.ask("MGET", "prior", "queued", "full", "counter") == [None, None, None, b"96"]
        assert p.ask("GET", b"") == limit
        assert p.ask("GET", "large") == big


def spill(binary, tool, path):
    rng = random.Random(783)
    state = {rng.randbytes(31): (rng.randbytes(64713), 0) for _ in range(128)}
    keys = list(state)
    assert sum(len(v) for v, _ in state.values()) > 4194304
    with service(binary, path) as (_, p, _):
        for k in keys:
            assert p.ask("SET", k, state[k][0]) == OK
        assert p.ask("DBSIZE") == len(state)
    assert path.stat().st_size > 4194304
    with service(binary, path) as (_, a, _):
        rng.shuffle(keys)
        for k in keys:
            assert a.ask("GET", k) == state[k][0]
        for k in keys[::4]:
            assert a.ask("DEL", k, k) == 1
            del state[k]
        assert a.ask("DBSIZE") == len(state)
    check(tool, path, snapshot(state))
    print("128 records survived cache eviction and restart, 96 matched the offline dump")


def collections(binary, tree, live, root):
    path = root / "collections"
    fields = [b"", b"x", b"\x00\r\n", b"\xff"]
    with service(binary, path) as (_, p, client):
        assert p.ask("TYPE", "record") == b"+none"
        assert p.ask("HMGET", "record", "a", "b") == [None, None]
        assert p.ask("HSET", "record", *fields) == 2
        assert p.ask("TYPE", "record") == b"+hash"
        assert p.ask("HGETALL", "record") == fields
        assert p.ask("HSET", "record", b"", b"a", b"", b"longer") == 0
        assert p.ask("HGET", "record", b"") == b"longer"
        assert p.ask("HEXISTS", "record", b"") == 1
        assert p.ask("HMGET", "record", "x", b"\x00\r\n", b"") == [None, b"\xff", b"longer"]
        assert p.ask("HLEN", "record") == 2
        assert p.ask("HDEL", "record", b"", b"") == 1
        assert p.ask("HGET", "record", b"") is None
        assert p.ask("SET", "record", 42, "GET") == WRONG
        assert p.ask("SETNX", "record", 13) == 0
        assert p.ask("MSETNX", "absent", 1, "record", 2) == 0
        assert p.ask("GET", "absent") is None
        assert p.ask("MSETNX", "str", b"", "str", b"first", "other", b"") == 1
        assert p.ask("APPEND", "str", b"\0") == 6
        assert p.ask("STRLEN", "str") == 6
        assert p.ask("TYPE", "str") == b"+string"
        assert p.ask("GETDEL", "other") == b""
        assert p.ask("GETDEL", "other") is None
        assert p.ask("SADD", "group", *fields, b"", b"x") == 4
        assert p.ask("SCARD", "group") == 4
        assert p.ask("SiSmEmBeR", "group", b"") == 1
        assert p.ask("SISMEMBER", "group", b"missing") == 0
        assert p.ask("SREM", "group", b"", b"no", b"") == 1
        assert sorted(p.ask("SMEMBERS", "group")) == sorted(fields[1:])
        assert p.ask("RPUSH", "queue", "b", "c") == 2
        assert p.ask("LPUSH", "queue", "a", b"", b"\xff") == 5
        assert p.ask("LRANGE", "queue", -4, -2) == [b"", b"a", b"b"]
        assert p.ask("LRANGE", "queue", -8, 99) == [b"\xff", b"", b"a", b"b", b"c"]
        assert p.ask("LRANGE", "queue", -90, -6) == []
        assert p.ask("LINDEX", "queue", -6) is None
        assert p.ask("LINDEX", "queue", -2) == b"b"
        assert p.ask("LINDEX", "queue", 5) is None
        assert p.ask("LPOP", "queue") == b"\xff"
        assert p.ask("RPOP", "queue") == b"c"
        assert p.ask("TYPE", "queue") == b"+list"
        assert p.ask("TYPE", "group") == b"+set"
        assert p.ask("LLEN", "queue") == 3
        assert p.ask("MGET", "group", "record", "str", "queue") == [None, None, b"first\0", None]
        assert p.ask("PEXPIRE", "group", 600000) == 1
        assert p.ask("MULTI") == OK
        assert p.ask("HSET", "record", "a", b"") == QUEUED
        assert p.ask("SADD", "queue", "bad") == QUEUED
        assert p.ask("SADD", "group", "last") == QUEUED
        assert p.ask("LPOP", "queue") == QUEUED
        assert p.ask("DBSIZE") == QUEUED
        assert client().ask("LLEN", "queue") == 3
        assert p.ask("EXEC") == [1, WRONG, 1, b"", 4]
        assert p.ask("HSET", "record", "oversized", bytes(141000), "second", bytes(119000)) == 2
        assert p.ask("HSET", "record", "a", "lost", "overflow", bytes(5000)) == b"-ERR value too large"
        assert p.ask("HGET", "record", "a") == b""
        assert 0 < p.ask("PTTL", "group") <= 600000
    fresh = root / "restored"
    data = run(live, "--disk-server", path, "0")
    assert data == run(live, path, "0")
    run(tree, fresh, "restore", data=data)
    for database in (path, fresh):
        with service(binary, database) as (_, p, _):
            assert p.ask("SISMEMBER", "group", "last") == 1
            assert 0 < p.ask("PTTL", "group") <= 600000
            assert p.ask("HGET", "record", "a") == b""
            assert p.ask("LRANGE", "queue", 0, -1) == [b"a", b"b"]
            assert p.ask("INCR", "queue") == WRONG
            assert p.ask("GET", "record") == WRONG
            assert p.ask("GETDEL", "group") == WRONG
            assert p.ask("HSET", "str", "x", "y") == WRONG
            assert p.ask("HDEL", "record", "oversized", "second", "a", b"\x00\r\n") == 4
            assert p.ask("TYPE", "record") == b"+none"
            assert p.ask("SET", "group", "flat") == OK
            assert p.ask("GET", "group") == b"flat"
            assert p.ask("LPOP", "queue") == b"a"
            assert p.ask("LPOP", "queue") == b"b"
            assert p.ask("RPOP", "queue") is None
            assert p.ask("DBSIZE") == 2
    print("strings, hashes, sets and lists matched after restart and offline restore")


def ordered_record(name, score):
    return struct.pack("<I", len(name)) + name + struct.pack("<d", score)


def ordered_archive(key, payload):
    value = struct.pack("<4sIQ", b"PTK\x04", len(payload), 0) + payload
    return archive([MARKER, (b"\x01" + key, value)])


def ordered_damage(binary, tree, live, root):
    a = ordered_record(b"a", 1)
    b = ordered_record(b"b", 1)
    broken = [
        b"", a[:3], a[:-1], b"\xff" * 12, ordered_record(b"", -0.0),
        ordered_record(b"nan", float("nan")), b + a, ordered_record(b"a", 2) + b,
        a + a, a + b + ordered_record(b"a", 2),
    ]
    for i, payload in enumerate(broken):
        path = root / f"broken-{i}"
        data = ordered_archive(b"bad", payload)
        run(tree, path, "restore", data=data)
        assert run(live, path, "0") == data
        run(live, "--disk-server", path, "0", code=3)
        with service(binary, path, damaged=True) as (_, p, _):
            p.send("ZCARD", "bad")
            ended(p.sock, reset=True)
        check(tree, path, data)


def ordered_limits(p):
    a = b"a" * 130000
    b = b"b" * (262144 - 24 - len(a))
    assert p.ask("ZADD", "big", 1, a) == 1
    assert p.ask("ZADD", "big", 2, b) == 1
    assert p.ask("ZADD", "big", 4, a, 1, b"") == b"-ERR value too large"
    assert p.ask("ZSCORE", "big", a) == b"1"
    assert p.ask("ZADD", "big", 3, a) == 0
    assert p.ask("ZRANGE", "big", 0, 0, "WITHSCORES") == [b, b"2"]
    assert p.ask("MULTI") == OK
    assert p.ask("ZADD", "big", 1, a) == QUEUED
    assert p.ask("ZRANGE", "big", 0, -1, "WITHSCORES") == QUEUED
    assert p.ask("EXEC") == b"-ERR reply too large"
    assert p.ask("ZSCORE", "big", a) == b"3"
    assert p.ask("ZREM", "big", b) == 1
    assert p.ask("ZREM", "big", a) == 1
    assert p.ask("TYPE", "big") == b"+none"


def ordered_requests(p, other):
    key = b"z\0\r\n\xff"
    invalid = b"-ERR value is not a valid float"
    syntax = b"-ERR syntax error"
    assert p.ask("ZCARD", key) == 0
    assert p.ask("ZREM", key, b"") == 0
    assert p.ask("ZSCORE", key, b"") is None
    assert p.ask("ZRANK", key, b"") is None
    assert p.ask("ZRANGE", key, 0, -1) == []
    assert p.ask("ZADD", key, 1, "x", 2) == syntax
    for opt in [b"bad", b"WITHSCOR", b"withscores\0", b"WITHSCORex"]:
        assert p.ask("ZRANGE", key, 0, -1, opt) == syntax
    assert p.ask("ZRANGE", key, 0, -1, "WITHSCORES", "WITHSCORES") == syntax
    assert p.ask("ZRANGE", key, b"1.5", -1) == NOT_INTEGER
    assert p.ask("ZRANGE", key, 0, 2**63) == NOT_INTEGER
    assert p.ask("TYPE", key) == b"+none"
    assert p.ask("zaDd", key, 3, "a", "-0", b"", "0x1.8p+2", "a", 6, b"a\0", 6, b"\xff") == 4
    assert p.ask("TYPE", key) == b"+zset"
    assert p.ask("GET", key) == WRONG
    assert p.ask("SADD", key, "a") == WRONG
    assert p.ask("SET", "str", "x") == OK
    assert p.ask("ZADD", "str", 1, "a") == WRONG
    assert p.ask("DEL", "str") == 1
    expected = [b"", b"0", b"a", b"6", b"a\0", b"6", b"\xff", b"6"]
    for bad in [b"", b" ", b".", b"+", b"nan", b"1e", b"0x", b"1\0", b"1e309", b"1e-400"]:
        assert p.ask("ZADD", key, -1, "a", 7, "x", bad, "c") == invalid
    assert p.ask("ZRANGE", key, -(2**63), 2**63 - 1, "WithScores") == expected
    assert p.ask("ZRANGE", key, -2, -1) == expected[-4::2]
    assert p.ask("ZRANGE", key, -6, -5) == []
    assert p.ask("ZRANGE", key, 3, 2) == []
    assert p.ask("MULTI") == OK
    assert p.ask("ZREM", key, b"") == QUEUED
    assert p.ask("ZADD", key, 1) == b"-ERR wrong number of arguments for 'zadd' command"
    assert p.ask("EXEC") == ABORT
    assert p.ask("PEXPIRE", key, 600000) == 1
    assert p.ask("MULTI") == OK
    assert p.ask("ZADD", key, "-1.25e1", "a", "+inf", "end", "-infinity", "begin") == QUEUED
    assert p.ask("ZADD", key, 3, "a", "NaN", "b") == QUEUED
    assert p.ask("ZREM", key, b"a\0", b"a\0", b"missing") == QUEUED
    assert p.ask("ZRANK", key, "a") == QUEUED
    assert p.ask("ZRANGE", key, 0, -1, "WITHSCORES") == QUEUED
    assert other.ask("ZRANGE", key, 0, -1, "WITHSCORES") == expected
    after = [b"begin", b"-inf", b"a", b"-12.5", b"", b"0", b"\xff", b"6", b"end", b"inf"]
    assert p.ask("EXEC") == [2, invalid, 1, 1, after]
    assert 0 < p.ask("PTTL", key) <= 600000
    return key, after


def ordered_model(p, key):
    rng = random.Random(74981)
    names = [b"", b"x", b"x\0", b"\xff", *(rng.randbytes(i % 24 + 1) for i in range(384))]
    assert xxh32(b"key403")[:2] == xxh32(b"key452")[:2]
    state = {b"min": 5e-324, b"max": 1.7976931348623157e308, b"fraction": 0.1, b"key403": 2, b"key452": -3}

    def scored(items):
        return [v for x in items for v in (x, str(state[x]).removesuffix(".0").encode())]

    assert p.ask("ZADD", key, *(v for x, score in state.items() for v in (score, x))) == len(state)
    for _ in range(160):
        batch = rng.choices(names, k=rng.randrange(1, 10))
        if rng.randrange(4) == 0:
            removed = len(set(batch) & state.keys())
            assert p.ask("ZREM", key, *batch) == removed
            for name in batch:
                state.pop(name, None)
        else:
            pairs = [(rng.randrange(-20, 21) / 4, name) for name in batch]
            added = len(set(batch) - state.keys())
            assert p.ask("ZADD", key, *(v for pair in pairs for v in pair)) == added
            for score, name in pairs:
                state[name] = score
        items = sorted(state, key=lambda x: (state[x], x))
        n = len(items)
        assert p.ask("ZCARD", key) == n
        probe = rng.choice(batch)
        assert p.ask("ZRANK", key, probe) == (items.index(probe) if probe in state else None)
        assert p.ask("ZSCORE", key, probe) == (scored([probe])[1] if probe in state else None)
        first, last = (rng.randint(-n - 4, n + 4) for _ in range(2))
        subset = items[first:] if last == -1 else items[first:last + 1]
        assert p.ask("ZRANGE", key, first, last, "WITHSCORES") == scored(subset)
    assert p.ask("ZRANGE", key, 0, -1, "WITHSCORES") == scored(items)
    return items, b"".join(ordered_record(x, state[x]) for x in items)


def ordered(binary, tree, live, root):
    path = root / "ordered"
    key = b"model"
    with service(binary, path) as (_, p, _):
        ordered_limits(p)
        items, payload = ordered_model(p, key)
    check(tree, path, ordered_archive(key, payload))
    with service(binary, path) as (_, p, client):
        timed, scores = ordered_requests(p, client())
    fresh = root / "ordered-restored"
    data = run(live, "--disk-server", path, "0")
    assert data == run(live, path, "0")
    run(tree, fresh, "restore", data=data)
    for database in (path, fresh):
        with service(binary, database) as (_, p, _):
            assert p.ask("ZRANGE", key, 0, -1) == items
            assert p.ask("ZRANGE", timed, 0, -1, "WITHSCORES") == scores
            assert 0 < p.ask("PTTL", timed) <= 600000
            assert p.ask("EXPIRE", timed, 0) == 1
            assert p.ask("ZCARD", timed) == 0
            assert p.ask("ZADD", timed, 0, "new") == 1
            assert p.ask("PTTL", timed) == -1
            assert p.ask("ZRANGE", timed, 0, -1) == [b"new"]
    ordered_damage(binary, tree, live, root)
    print("sorted sets matched a binary64 model, disk bytes, restart and offline restore")


def archive_limits(binary, tree, live, root):
    names = [b""] + [bytes([i]) for i in range(256)]
    names.extend(struct.pack("<H", i) for i in range(43475))
    names.append(b"\xff" * 6)
    members = packed(*names)
    assert len(members) == 262144 and len(set(names)) == len(names) == 43733
    full = bytes(262112)
    fields = packed(b"a", b"", b"b", b"", b"", b"b")
    raw = archive([
        MARKER, (b"\x01h", typed(1, fields)), (b"\x01l", typed(3, bytes(262144))),
        (b"\x01s", typed(2, members)), (b"\x01v", encoded(full, 0)),
    ])
    source, fresh, bad = (root / n for n in ("full-records", "full-restored", "duplicate-tail"))
    run(tree, source, "restore", data=raw)
    data = run(live, "--disk-server", source, "0")
    assert data == raw
    run(tree, fresh, "restore", data=data)
    with service(binary, fresh) as (_, p, _):
        assert p.ask("HGETALL", "h") == [b"a", b"", b"b", b"", b"", b"b"]
        assert p.ask("LLEN", "l") == 65536
        assert p.ask("SCARD", "s") == len(names)
        assert p.ask("SISMEMBER", "s", names[-1]) == 1
        assert p.ask("GET", "v") == full
    repeated = packed(*names[:-1], names[1])
    broken = archive([MARKER, (b"\x01s", typed(2, repeated))])
    run(tree, bad, "restore", data=broken)
    assert run(live, bad, "0") == broken
    run(live, "--disk-server", bad, "0", code=3)
    print("strict restore matched 43,733 set members, 65,536 list entries and a maximum string")


def main(binary, tool, live):
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        for args in ([], ["0"], ["65536"], ["12345", "0"], ["12345", "257"]):
            run = subprocess.run([binary, root / "missing", *args], capture_output=True, timeout=5)
            assert run.returncode == 2 and b"usage:" in run.stderr and not (root / "missing").exists()
        conversation(binary, root / "data")
        limits(binary, root / "limits")
        conditional(binary, root / "conditional")
        keywalk.exercise(binary, tool, root, service)
        expiry_sweep.exercise(binary, tool, root, service)
        collections(binary, tool, live, root)
        collection_batches.exercise(binary, root / "batches", service)
        ordered(binary, tool, live, root)
        archive_limits(binary, tool, live, root)
        spill(binary, tool, root / "spill")


if __name__ == "__main__":
    main(*sys.argv[1:])
