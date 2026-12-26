import random

from watch_cases import ABORT, OK, QUEUED, WRONG, conflict, queue


TOO_BIG = b"-ERR value too large"
SET = b"\xff\x00set"
HASH = b"\r\nhash"
SEED = 428701


def model(p):
    rng = random.Random(SEED)
    choices = [b"", b"\xff", b"\0", b"\r\n", b"abc\0", b"abc"]
    choices += [b"x" * 24 + i.to_bytes(2, "little") for i in range(71)]
    members, fields = {}, {}
    for size in (1, 15, 16, 17, 33, 64, 31, 127):
        for op in ("SADD", "HSET", "SREM", "HDEL"):
            names = rng.choices(choices, k=size)
            entries = fields if op[0] == "H" else members
            before = len(entries)
            args = []
            for name in names:
                args.append(name)
                if op == "HSET":
                    entries[name] = rng.randbytes(rng.randrange(81))
                    args.append(entries[name])
                elif op == "SADD":
                    entries[name] = True
                else:
                    entries.pop(name, None)
            key = HASH if entries is fields else SET
            assert p.ask(op, key, *args) == abs(len(entries) - before)
            expected = [part for pair in fields.items() for part in pair]
            assert p.ask("HGETALL", HASH) == expected
            assert p.ask("SMEMBERS", SET) == list(members)
    return list(members), expected


def atomicity(p, other):
    key = b"\0edits"
    names = [bytes([i]) for i in range(24)]
    updates = [part for name in names for part in (name, name * 2)]
    assert p.ask("SADD", key, *names) == len(names)
    assert p.ask("PEXPIRE", key, 600000) == 1
    assert p.ask("WATCH", key) == OK
    assert other.ask("SADD", key, *names) == 0
    assert other.ask("SREM", key, *([b"absent"] * 17)) == 0
    queue(p, ("SCARD", key))
    assert p.ask("EXEC") == [len(names)]
    assert p.ask("WATCH", key) == OK
    assert other.ask("SREM", key, *(names[::2] * 2)) == 12
    queue(p, ("SCARD", key))
    conflict(p)
    assert 0 < p.ask("PTTL", key) <= 600000
    assert p.ask("SREM", key, *names) == 12
    assert p.ask("TYPE", key) == b"+none"
    assert p.ask("HSET", key, *updates) == len(names)
    assert p.ask("WATCH", key) == OK
    assert other.ask("HSET", key, *updates) == 0
    queue(p, ("HLEN", key))
    conflict(p)
    assert p.ask("WATCH", key) == OK
    assert other.ask("HDEL", key, *([b"absent"] * 20)) == 0
    assert other.ask("SET", "big", bytes(140000)) == OK
    queue(other, ("HDEL", key, *names), ("GET", "big"), ("GET", "big"))
    assert other.ask("EXEC") == b"-ERR reply too large"
    queue(p, ("HGETALL", key))
    assert p.ask("EXEC") == [updates]
    queue(p, ("HDEL", key, *names), ("SADD", key, *names), ("HSET", key, *updates), ("SCARD", key))
    assert p.ask("EXEC") == [24, 24, WRONG, 24]
    assert p.ask("MULTI") == OK
    assert p.ask("SREM", key, *names) == QUEUED
    assert p.ask("HSET", key, *updates[:-1]).startswith(b"-ERR wrong number")
    assert p.ask("EXEC") == ABORT
    assert p.ask("SMEMBERS", key) == names


def capacity(p, other):
    key = b"full"
    left = b"x" * 130000
    right = b"y" * (262144 - len(left) - 18)
    assert p.ask("HSET", key, b"a", left) == 1
    assert p.ask("HSET", key, *([b"b", b""] * 15), b"b", right) == 1
    assert p.ask("PEXPIRE", key, 600000) == 1
    assert p.ask("WATCH", key) == OK
    too_much = ("HSET", key, b"a", left + b"!", *([b"a", b""] * 15))
    assert other.ask(*too_much) == TOO_BIG
    queue(p, ("HGET", key, b"a"))
    assert p.ask("EXEC") == [left]
    queue(p, too_much, ("HGET", key, b"b"), ("SET", "after", b"ok"))
    assert p.ask("EXEC") == [TOO_BIG, right, OK]
    assert p.ask("GET", "after") == b"ok"
    assert p.ask("HSET", key, *([b"a", b""] * 15), b"b", right + b"!") == 0
    assert p.ask("HGET", key, b"a") == b""
    assert p.ask("HGET", key, b"b") == right + b"!"
    assert 0 < p.ask("PTTL", key) <= 600000


def exercise(binary, path, service):
    with service(binary, path) as (_, p, client):
        members, fields = model(p)
        other = client()
        atomicity(p, other)
        capacity(p, other)
    with service(binary, path) as (_, p, _):
        assert p.ask("SMEMBERS", SET) == members
        assert p.ask("HGETALL", HASH) == fields
        assert p.ask("HGET", "full", "a") == b""
        assert p.ask("HGET", "full", "b") == b"y" * (262144 - 130000 - 18) + b"!"
    print(f"binary collection batches seed {SEED}, exact order, capacity, transaction rollback, WATCH and restart matched")
