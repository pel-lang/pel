from bisect import bisect_right
import random
import struct
import time

from btree_archive import archive, check, run
from live_archive import packed, typed
from timed_store import MARKER, encoded
from watch_cases import ABORT, OK, conflict, expect, queue


FAR = 2**63 - 1
STALE = b"-ERR stale cursor"
SYNTAX = b"-ERR syntax error"
BAD_INT = b"-ERR value is not an integer or out of range"
KINDS = ("string", "hash", "set", "list", "zset")
START = b"0", None
PREFIX = b"shared\0\xff\r\n".ljust(509, b"\x80")


def verify(reply, keys, done):
    assert isinstance(reply, list) and len(reply) == 2, reply
    ticket, found = reply
    assert isinstance(ticket, bytes) and ticket.isdigit() and 0 <= int(ticket) <= FAR
    assert str(int(ticket)).encode() == ticket and (ticket == b"0") == done
    assert found == keys, (found[:2], keys[:2], len(found), len(keys))
    return ticket


def step(peer, state, position=START, count=None, kind=None):
    ticket, last = position
    keys = sorted(state)
    first = 0 if last is None else bisect_right(keys, last)
    limit = min(count or 10, 64)
    rows = keys[first:first + limit]
    matches = [k for k in rows if state[k] and (kind is None or state[k] == kind)]
    args = ["sCaN", ticket]
    if kind:
        args.extend(("TYPE", kind.upper()))
    if count:
        args.extend(("coUnT", count))
    following = verify(peer.ask(*args), matches, len(rows) < limit)
    if following == b"0":
        return START
    assert following != ticket
    return following, rows[-1]


def walk(peer, state, count, kind=None):
    position = START
    for n in range(len(state) + 1):
        position = step(peer, state, position, count, kind)
        if position == START:
            return n + 1
    raise AssertionError("scan did not finish")


def fixture(tree, path):
    state = {b"": "string", b"\x00": "set", b"\xff" * 511: "string", b"\xff\x00\r\n": "list"}
    state.update({b"\0" + bytes([n]): None for n in range(70)})
    state.update({PREFIX + struct.pack(">H", 2 * n): KINDS[n % len(KINDS)] for n in range(192)})
    values = {
        "string": encoded(b"value", 0),
        "hash": typed(1, packed(b"", b"v")),
        "set": typed(2, packed(b"member")),
        "list": typed(3, packed(b"entry")),
        "zset": typed(4, packed(b"score") + struct.pack("<d", 3.25)),
        None: encoded(b"expired", 1),
    }
    rows = [(b"\x01" + key, values[kind]) for key, kind in sorted(state.items())]
    rows[-1] = (rows[-1][0], encoded(bytes(262112), 0))
    raw = archive([MARKER, *rows])
    run(tree, path, "restore", data=raw)
    return state, raw


def changing(a, b, state):
    rng = random.Random(10983)
    position = step(a, state, count=1)
    assert position[1] == b""
    expect(b, 1, "DEL", b"")
    del state[b""]
    position = step(a, state, position, 1)
    assert position[1] == b"\0"
    position = step(a, state, position, 64)
    position = step(a, state, position, 7)
    assert position[1] == PREFIX + bytes(2)
    edits = 0
    while position != START:
        last = position[1]
        if last.startswith(PREFIX) and edits < 32:
            k = int.from_bytes(last[-2:], "big")
            after = PREFIX + (k + 1).to_bytes(2, "big")
            earlier = bytes([edits])
            queue(b, ("DEL", last), ("SET", after, 1), ("SET", earlier, 1))
            expect(b, [1, OK, OK], "EXEC")
            del state[last]
            state[after] = state[earlier] = "string"
            if edits % 3 == 1:
                expect(b, 1, "HSET", last, "f", 2)
                state[last] = "hash"
            edits += 1
        position = step(a, state, position, rng.randrange(1, 8), rng.choice((None, *KINDS)))
    assert edits == 32


def model(binary, tree, path, service):
    state, raw = fixture(tree, path)
    with service(binary, path) as (_, a, client):
        b = client()
        expect(a, sum(bool(k) for k in state.values()), "DBSIZE")
        pages = sum(walk(a, state, count) for count in (None, 1, 64, FAR))
        pages += sum(walk(b, state, 7, kind) for kind in KINDS)
        old = step(a, state, count=1)
        other = step(b, state, count=2)
        expect(b, STALE, "SCAN", old[0])
        expect(a, STALE, "SCAN", other[0])
        other = step(b, state, other, 10)
        current = step(a, state, old, 1)
        expect(a, STALE, "SCAN", old[0])
        step(a, state, count=3)
        expect(a, STALE, "SCAN", current[0])
    check(tree, path, raw)
    with service(binary, path) as (_, a, client):
        expect(a, STALE, "SCAN", other[0])
        changing(a, client(), state)
        pages += walk(a, state, 9)
        stale, _ = step(a, state, count=5)
    with service(binary, path) as (_, a, _):
        expect(a, STALE, "SCAN", stale)
        pages += walk(a, state, 11)
        expect(a, STALE, "SCAN", stale)
    print(f"key iteration matched {pages} stable pages, 32 intervening edit batches and restart")


def controls(p):
    expect(p, [b"0", []], "SCAN", 0)
    expect(p, OK, "MSET", "a", 1, "b", 2, "c", 3)
    first = verify(p.ask("SCAN", 0, "count", 1), [b"a"], False)
    for cursor in (b"", "01", "+1", "-1", "-0", b"0\0", b"9" * 4096, FAR + 1):
        expect(p, b"-ERR invalid cursor", "SCAN", cursor)
    for bad in ("-0", "001", "+1", "NaN", b"1\x00", FAR + 1):
        expect(p, BAD_INT, "SCAN", first, "COUNT", bad)
    for opts in (
        ("COUNT",), ("TYPE",), ("COUNT", 0), ("COUNT", -1), ("TYPE", "unknown"),
        ("MATCH", "*"), ("COUNT", 1, "count", 2), ("TYPE", "hash", "TYPE", "list"),
        ("COUNT", 1, "type", "string", "COUNT", 1),
    ):
        expect(p, SYNTAX, "SCAN", first, *opts)
    queue(p, ("SCAN", first))
    expect(p, b"-ERR wrong number of arguments for 'scan' command", "SCAN")
    expect(p, ABORT, "EXEC")
    expect(p, 1, "PEXPIRE", "b", 1)
    until = time.monotonic() + 3
    while p.ask("EXISTS", "b"):
        assert time.monotonic() < until
        time.sleep(0.002)
    second = verify(p.ask("SCAN", first, "count", 1), [], False)
    p.send("SCAN", second, "COUNT", 10, "TYPE", "StRiNg")
    p.send("SCAN", second)
    p.send("PING")
    assert p.read() == [b"0", [b"c"]] and p.read() == STALE and p.read() == b"+PONG"


def transactions(a, b):
    expect(a, OK, "MSET", "a", 1, "b", 2, "d", 4)
    expect(b, OK, "WATCH", "a", "b", "c")
    t = verify(a.ask("SCAN", 0, "COUNT", 1), [b"a"], False)
    queue(b, ("GET", "a"))
    expect(b, [b"1"], "EXEC")
    queue(a, ("SCAN", t))
    expect(a, OK, "DISCARD")
    expect(a, OK, "WATCH", "a")
    queue(a, ("SCAN", t))
    expect(b, OK, "SET", "a", 1)
    conflict(a)
    expect(b, OK, "SET", "z", bytes(140000))
    queue(a, ("DEL", "b"), ("SCAN", t), ("MGET", "z", "z"))
    expect(a, b"-ERR reply too large", "EXEC")
    expect(a, b"2", "GET", "b")
    queue(a, ("SET", "c", 3), ("SCAN", t, "COUNT", 2), ("DEL", "d"), ("GET", "c"))
    first, page, deleted, value = a.ask("EXEC")
    assert (first, deleted, value) == (OK, 1, b"3")
    following = verify(page, [b"b", b"c"], False)
    expect(a, STALE, "SCAN", t)
    expect(a, [b"0", [b"z"]], "SCAN", following)
    queue(a, ("SCAN", 0, "COUNT", 63), ("SCAN", 0), ("SCAN", 0), ("INCR", "c"))
    wide, page, error, count = a.ask("EXEC")
    assert wide == [b"0", [b"a", b"b", b"c", b"z"]]
    assert error == b"-ERR SCAN budget exhausted" and count == 4
    following = verify(page, [b"a"], False)
    expect(a, [b"0", [b"b", b"c", b"z"]], "SCAN", following)
    wide_keys = [b"y" * 510 + bytes([i]) for i in range(8)]
    expect(a, OK, "MSET", *(item for k in wide_keys for item in (k, 1)))
    expect(a, OK, "SET", "z", bytes(260000))
    ticket = verify(a.ask("SCAN", 0, "COUNT", 1), [b"a"], False)
    queue(a, ("GET", "z"), ("SCAN", ticket, "COUNT", FAR))
    expect(a, b"-ERR reply too large", "EXEC")
    expect(a, [b"0", [b"b", b"c", *wide_keys, b"z"]], "SCAN", ticket, "COUNT", FAR)
    ticket = verify(a.ask("SCAN", 0, "COUNT", 4), [b"a", b"b", b"c", wide_keys[0]], False)
    queue(a, ("SCAN", ticket, "COUNT", 1), ("SCAN", ticket), ("PING",))
    page, stale, pong = a.ask("EXEC")
    assert stale == STALE and pong == b"+PONG"
    following = verify(page, [wide_keys[1]], False)
    expect(a, [b"0", [*wide_keys[2:], b"z"]], "SCAN", following)


def damaged_header(binary, tree, path, service):
    rows = [(b"\x01" + bytes([i]), encoded(b"", i % 2)) for i in range(64)]
    raw = archive([MARKER, *rows, (b"\x01x", encoded(b"x", 0)[:-1])])
    run(tree, path, "restore", data=raw)
    with service(binary, path, damaged=True) as (_, p, _):
        ticket = verify(p.ask("SCAN", 0, "TYPE", "list", "COUNT", FAR), [], False)
        expect(p, b"+PONG", "PING")
        p.send("SCAN", ticket)
        assert p.sock.recv(1) == b""
    check(tree, path, raw)


def exercise(binary, tree, root, service):
    model(binary, tree, root / "walk", service)
    damaged_header(binary, tree, root / "walk-damaged", service)
    with service(binary, root / "walk-control", 1) as (_, a, client):
        controls(a)
        ticket = verify(a.ask("SCAN", 0, "COUNT", 1), [b"a"], False)
        expect(a, OK, "QUIT")
        assert a.sock.recv(1) == b""
        b = client()
        expect(b, STALE, "SCAN", ticket)
        verify(b.ask("SCAN", 0, "COUNT", 1), [b"a"], False)
        expect(b, STALE, "SCAN", ticket)
    with service(binary, root / "walk-txn") as (_, a, client):
        transactions(a, client())
