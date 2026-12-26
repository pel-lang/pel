import random
import time

OK = b"+OK"
QUEUED = b"+QUEUED"
ABORT = b"-EXECABORT Transaction discarded because of previous errors."
WRONG = b"-WRONGTYPE Operation against a key holding the wrong kind of value"


def expect(peer, expected, *words):
    actual = peer.ask(*words)
    assert actual == expected, (words, actual, expected)


def queue(peer, *commands):
    expect(peer, OK, "MULTI")
    for cmd in commands:
        expect(peer, QUEUED, *cmd)


def conflict(peer):
    peer.send("EXEC")
    reply = peer.line()
    assert reply == b"*-1", reply


def controls(a, b):
    key = b"watch-controls"
    bad_watch = b"-ERR wrong number of arguments for 'watch' command"
    bad_unwatch = b"-ERR wrong number of arguments for 'unwatch' command"
    bad_discard = b"-ERR wrong number of arguments for 'discard' command"
    bad_exec = b"-EXECABORT Transaction discarded because of: wrong number of arguments for 'exec' command"
    expect(a, bad_watch, "WATCH")
    expect(a, bad_unwatch, "UNWATCH", key)
    expect(a, OK, "wAtCh", key)
    expect(a, b"-ERR EXEC without MULTI", "EXEC")
    expect(a, b"-ERR DISCARD without MULTI", "DISCARD")
    expect(a, bad_discard, "DISCARD", key)
    expect(b, OK, "SET", key, "1")
    queue(a, ("UNWATCH",), ("DEL", key))
    conflict(a)
    expect(a, b"1", "GET", key)
    queue(a, ("UNWATCH",))
    expect(a, b"-ERR WATCH inside MULTI is not allowed", "WATCH", key)
    expect(a, b"-ERR MULTI calls can not be nested", "MULTI")
    expect(a, [OK], "EXEC")
    for error, cmd in ((bad_watch, ("WATCH",)), (bad_unwatch, ("UNWATCH", key)), (bad_discard, ("DISCARD", key))):
        expect(a, OK, "WATCH", key)
        queue(a, ("DEL", key))
        expect(a, error, *cmd)
        expect(b, OK, "SET", key, "1")
        expect(a, ABORT, "EXEC")
        queue(a, ("GET", key))
        expect(a, [b"1"], "EXEC")
    for active in (False, True):
        expect(a, OK, "WATCH", key)
        if active:
            queue(a, ("DEL", key))
        expect(a, bad_exec, "EXEC", key)
        expect(a, b"-ERR EXEC without MULTI", "EXEC")
        expect(b, OK, "SET", key, "2")
        queue(a, ("GET", key))
        expect(a, [b"2"], "EXEC")
    for cancel in ("DISCARD", "uNwAtCh"):
        expect(a, OK, "WATCH", key)
        expect(b, OK, "SET", key, "3")
        if cancel == "DISCARD":
            queue(a, ("DEL", key))
        expect(a, OK, cancel)
        queue(a, ("GET", key))
        expect(a, [b"3"], "EXEC")


def writes(a, b, c):
    key = b"\x00watch\xff\r\n"
    other = key + b"\x00"
    expect(a, OK, "WATCH", key, key)
    expect(b, OK, "WATCH", key)
    expect(c, OK, "WATCH", other)
    queue(a, ("SET", key, b"original"))
    queue(b, ("SET", key, b"competing"))
    expect(a, [OK], "EXEC")
    conflict(b)
    queue(c, ("GET", key))
    expect(c, [b"original"], "EXEC")

    def edit(changed, expected, *cmd):
        expect(a, OK, "WATCH", key)
        expect(b, expected, *cmd)
        queue(a)
        if changed:
            conflict(a)
        else:
            expect(a, [], "EXEC")

    edit(False, None, "SET", key, "x", "NX")
    edit(False, 0, "SETNX", key, "x")
    edit(False, 0, "MSETNX", other, "y", key, "x")
    edit(False, 0, "PERSIST", key)
    edit(False, WRONG, "SADD", key, "member")
    edit(False, b"-ERR value is not an integer or out of range", "INCR", key)
    edit(True, OK, "SET", key, "original")
    edit(True, b"original", "SET", key, "original", "GET", "XX")
    edit(True, 8, "APPEND", key, b"")
    edit(True, OK, "MSET", other, "y", key, "1")
    edit(True, 1, "INCRBY", key, 0)
    edit(True, 1, "PEXPIRE", key, 60000)
    edit(True, 1, "PERSIST", key)
    edit(True, b"1", "GETDEL", key)
    edit(False, 0, "DEL", key)
    edit(False, 0, "EXPIRE", key, 2)
    edit(False, None, "SET", key, "x", "XX")
    edit(True, 1, "MSETNX", key, "x", "new", "y")
    edit(True, 1, "PEXPIRE", key, 0)
    edit(True, 1, "HSET", key, "f", "v")
    edit(True, 0, "HSET", key, "f", "v")
    edit(False, 0, "HDEL", key, "other")
    edit(True, 1, "HDEL", key, "f")
    edit(True, 1, "SADD", key, "m")
    edit(False, 0, "SADD", key, "m")
    edit(True, 1, "SREM", key, "m")
    edit(True, 1, "RPUSH", key, "v")
    edit(True, b"v", "LPOP", key)
    edit(True, 1, "ZADD", key, 1, "m")
    edit(False, 0, "ZADD", key, 1, "m")
    edit(False, b"-ERR value is not a valid float", "ZADD", key, 7, "m", "oops", "n")
    expect(b, b"1", "ZSCORE", key, "m")
    edit(True, 0, "ZADD", key, 2, "m")
    edit(True, 1, "ZREM", key, "m")
    expect(a, OK, "WATCH", key)
    expect(b, OK, "SET", key, "temp")
    expect(b, 1, "DEL", key)
    expect(a, OK, "WATCH", key, other)
    queue(a, ("SET", key, "stale"))
    conflict(a)
    expect(a, None, "GET", key)
    expect(a, OK, "SET", key, "A")
    expect(a, OK, "WATCH", key)
    expect(b, OK, "SET", key, "B")
    expect(b, OK, "SET", key, "A")
    queue(a)
    conflict(a)
    expect(a, OK, "WATCH", key)
    expect(a, OK, "SET", key, "A")
    queue(a)
    conflict(a)
    expect(a, OK, "WATCH", key)
    expect(c, OK, "WATCH", key)
    queue(b, ("DEL", key), ("SET", key, "A"))
    queue(a, ("GET", key))
    expect(a, [b"A"], "EXEC")
    expect(b, [1, OK], "EXEC")
    queue(c)
    conflict(c)
    expect(a, OK, "WATCH", key)
    expect(c, OK, "WATCH", other)
    queue(b, ("INCR", key), ("SET", other, "ok"))
    expect(b, [b"-ERR value is not an integer or out of range", OK], "EXEC")
    queue(a, ("GET", key))
    expect(a, [b"A"], "EXEC")
    queue(c)
    conflict(c)


def expiration(a, b):
    expect(b, OK, "SET", "sooner", "v", "PX", 400)
    expect(b, OK, "SET", "later", "v", "PX", 60000)
    expect(a, OK, "WATCH", "later", "sooner")
    expect(a, OK, "WATCH", "sooner")
    queue(a, ("SET", "guarded", "stale"))
    expect(b, b"v", "GET", "sooner")
    time.sleep(0.5)
    conflict(a)
    expect(a, None, "GET", "guarded")
    expect(a, OK, "WATCH", "sooner")
    expect(b, None, "GET", "sooner")
    queue(a, ("GET", "sooner"))
    expect(a, [None], "EXEC")


def model(peers, seed=78201):
    rng = random.Random(seed)
    keys = [b"model\0" + bytes([i]) for i in range(6)]
    values = {}
    versions = dict.fromkeys(keys, 0)
    successes = failures = 0
    for _ in range(60):
        plans = []
        for p in peers:
            watched = rng.sample(keys, rng.randrange(1, 4))
            expect(p, OK, "WATCH", *watched)
            before = {k: versions[k] for k in watched}
            key = rng.choice(keys)
            value = rng.randbytes(9)
            queue(p, ("GET", key), ("SET", key, value))
            plans.append((p, before, key, value))
        rng.shuffle(plans)
        for p, before, key, value in plans:
            if any(versions[k] != v for k, v in before.items()):
                conflict(p)
                failures += 1
            else:
                expect(p, [values.get(key), OK], "EXEC")
                values[key] = value
                versions[key] += 1
                successes += 1
    expect(peers[0], [values.get(k) for k in keys], "MGET", *keys)
    assert successes >= 60 and failures >= 20
    print(f"watch seed {seed}, {successes} committed edits and {failures} conflicts")


def history(a, b, c):
    controls(a, b)
    writes(a, b, c)
    expiration(a, b)
    model([a, b, c])


def rollback(a, b):
    key = b"rollback"
    large = bytes(range(256)) * 640
    expect(b, OK, "SET", "large", large)
    expect(b, OK, "SET", key, "original")
    for command, reply in (
        (("MGET", "large", "large"), b"-ERR reply too large"),
        (("SET", "first", large), ABORT),
    ):
        expect(a, OK, "WATCH", key)
        queue(a, ("GET", key))
        queue(b, ("SET", key, "changed"), command)
        if reply == ABORT:
            expect(b, b"-ERR transaction too large", "SET", "second", large)
        expect(b, reply, "EXEC")
        expect(a, [b"original"], "EXEC")
    expect(a, OK, "WATCH", key)
    queue(b, ("DEL", key))
    expect(b, OK, "DISCARD")
    queue(a, ("GET", key))
    expect(a, [b"original"], "EXEC")


def capacity(a, b):
    keys = [b""] + [b"\xff" * 510 + bytes([i]) for i in range(15)]
    more = b"\xff" * 511
    limit = b"-ERR too many watched keys"
    expect(a, OK, "WATCH", *keys, *keys)
    expect(b, OK, "WATCH", *keys)
    expect(a, OK, "WATCH", *reversed(keys))
    expect(a, limit, "WATCH", more)
    queue(a, ("SET", more, "unsafe"))
    conflict(a)
    expect(a, None, "GET", more)
    expect(a, OK, "SET", keys[-1], "changed")
    queue(b)
    conflict(b)
    expect(a, limit, "WATCH", *keys, more)
    expect(a, OK, "UNWATCH")
    expect(a, OK, "WATCH", more)
    expect(b, OK, "SET", keys[-1], "changed")
    queue(a, ("GET", more))
    expect(a, [None], "EXEC")
    expect(a, b"-ERR key too long", "WATCH", "initial", bytes(512))
    queue(a, ("SET", "initial", "unsafe"))
    conflict(a)
    expect(a, None, "GET", "initial")
    expect(a, OK, "WATCH", *keys)
    expect(b, OK, "SET", b"", b"")
    queue(a)
    conflict(a)
