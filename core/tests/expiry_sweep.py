from bisect import bisect_right
import random
import struct
import time

from btree_archive import archive, check, run
from keywalk import FAR, PREFIX, verify
from live_archive import packed, typed
from timed_store import MARKER, encoded
from watch_cases import ABORT, OK, conflict, expect, queue


def image(state):
    return archive([MARKER, *((b"\x01" + k, v) for k, v in sorted(state.items()))])


def expired(value):
    return struct.unpack_from("<Q", value, 8)[0] == 1


def step(peer, state, count, after=None):
    keys = sorted(state)
    begin = 0 if after is None else bisect_right(keys, after)
    rows = keys[begin:begin + count]
    stale = [k for k in rows if expired(state[k])]
    deleted = [k for k in stale if len(state[k]) <= 262160]
    following = rows[-1] if len(rows) == count else None
    args = [] if after is None else [after]
    expect(peer, [following, len(rows), len(deleted), len(stale) - len(deleted)], "PeLSwEeP", count, *args)
    for key in deleted:
        del state[key]
    return following


def controls(binary, path, service):
    with service(binary, path) as (_, a, client):
        b, c = client(), client()
        expect(a, [None, 0, 0, 0], "PELSWEEP", 16)
        for args in ((), (1, b"a", b"b")):
            expect(a, b"-ERR wrong number of arguments for 'pelsweep' command", "PELSWEEP", *args)
        for bad in (b"", "01", "-0", "+1", b"2\0", FAR + 1, b"1" * 4096):
            expect(a, b"-ERR value is not an integer or out of range", "PELSWEEP", bad)
        for bad in (0, -1, 17, FAR):
            expect(a, b"-ERR invalid sweep count", "PELSWEEP", bad)
        expect(a, b"-ERR key too long", "PELSWEEP", 1, bytes(512))
        key = b"\0\r\n\xff"
        expect(b, OK, "SET", key, "gone", "PX", 500)
        expect(a, OK, "WATCH", key)
        queue(a, ("SET", "stale", 1))
        expect(b, b"gone", "GET", key)
        until = time.monotonic() + 4
        while b.ask("EXISTS", key):
            assert time.monotonic() < until
            time.sleep(0.005)
        expect(c, OK, "WATCH", key, key + b"\0")
        queue(c, ("GET", key))
        queue(b, ("SET", "lost", 1))
        expect(b, b"-ERR wrong number of arguments for 'pelsweep' command", "PELSWEEP")
        expect(b, ABORT, "EXEC")
        queue(b, ("PING",))
        expect(b, b"-ERR PELSWEEP inside MULTI is not allowed", "PELSWEEP", 1)
        expect(b, [b"+PONG"], "EXEC")
        expect(b, [key, 1, 1, 0], "PELSWEEP", 1)
        conflict(a)
        expect(c, [None], "EXEC")
        expect(c, 0, "EXISTS", "lost", "stale")
        b.send("PELSWEEP", 1, key)
        b.send("PING")
        assert b.read() == [None, 0, 0, 0] and b.read() == b"+PONG"


def model(binary, tree, path, service):
    rng = random.Random(57834)
    state = {
        b"": encoded(b"", 1), b"\0": encoded(b"stay", 0), b"\0\xff": encoded(b"gone", 1),
        b"\xff" * 511: typed(4, packed(b"\0") + struct.pack("<d", 0.5), FAR),
    }
    for i in range(192):
        key = PREFIX + struct.pack(">H", 2 * i)
        deadline = (1, 1, FAR, 0, 1)[i % 5]
        kind = i % 4 + 1
        payload = packed(b"f", b"v") if kind == 1 else packed(bytes([i]))
        if kind == 4:
            payload += struct.pack("<d", 1.5)
        state[key] = typed(kind, payload, deadline)
    for i in range(18):
        state[b"\x01" + bytes([i])] = typed(3, packed(rng.randbytes(262140)), 1)
    assert sum(len(v) for v in state.values() if expired(v)) > 4 << 20
    run(tree, path, "restore", data=image(state))
    with service(binary, path) as (_, a, client):
        b = client()
        ticket = verify(a.ask("SCAN", 0, "COUNT", 1), [], False)
        after = step(a, state, 1)
        assert after == b""
        ticket = verify(a.ask("SCAN", ticket, "COUNT", 1), [b"\0"], False)
        after = step(b, state, 2, after)
        assert after == b"\0\xff"
        expect(b, OK, "SET", after, b"restored")
        state[after] = encoded(b"restored", 0)
        after = step(b, state, 16, after)
        assert after == b"\x01\x0f"
        verify(a.ask("SCAN", ticket, "COUNT", 1), [b"\0\xff"], False)
    check(tree, path, image(state))
    with service(binary, path) as (_, a, client):
        b = client()
        edits = 0
        for page in range(1, 257):
            after = step(a, state, rng.randrange(1, 8), after)
            if after is None:
                break
            if not after.startswith(PREFIX) or edits >= 24:
                continue
            next_key = PREFIX + (int.from_bytes(after[-2:], "big") + 1).to_bytes(2, "big")
            earlier = b"\0" + bytes([edits])
            queue(b, ("SET", earlier, "behind"), ("SET", next_key, "ahead"), ("SET", after, "at"))
            expect(b, [OK, OK, OK], "EXEC")
            state[earlier] = encoded(b"behind", 0)
            state[next_key] = encoded(b"ahead", 0)
            state[after] = encoded(b"at", 0)
            edits += 1
        assert after is None and page >= 30 and edits == 24
        assert not any(expired(v) for v in state.values())
        expect(a, len(state), "DBSIZE")
        expect(a, b"0.5", "ZSCORE", b"\xff" * 511, b"\0")
        expect(a, [None, 0, 0, 0], "PELSWEEP", 16, b"\xff" * 511)
    check(tree, path, image(state))
    size = path.stat().st_size
    with service(binary, path) as (_, a, _):
        for i in range(8):
            key, value = bytes([i]), rng.randbytes(200000)
            expect(a, OK, "SET", key, value)
            state[key] = encoded(value, 0)
    assert path.stat().st_size - size < 200000
    check(tree, path, image(state))
    print(f"expiry sweep matched {page + 3} pages, {edits} concurrent edit batches, restart and free page reuse")


def oversized(binary, tree, path, service):
    state = {
        b"a": encoded(bytes(262145), 1), b"b": encoded(bytes(4194305), 1),
        b"c": encoded(bytes(262145), FAR), b"d": encoded(b"ok", 1),
    }
    run(tree, path, "restore", data=image(state))
    with service(binary, path) as (_, p, _):
        after = step(p, state, 2)
        assert after == b"b"
        assert step(p, state, 3, after) is None
        expect(p, [b"0", [b"c"]], "SCAN", 0)
    assert sorted(state) == [b"a", b"b", b"c"]
    check(tree, path, image(state))


def damaged(binary, tree, path, service):
    raw = image({b"a": encoded(b"expired", 1), b"b": encoded(b"truncated", 1)[:-1]})
    run(tree, path, "restore", data=raw)
    with service(binary, path, damaged=True) as (_, p, _):
        p.send("PELSWEEP", 2)
        assert p.sock.recv(1) == b""
    check(tree, path, raw)


def exercise(binary, tree, root, service):
    controls(binary, root / "sweep-controls", service)
    model(binary, tree, root / "sweep-model", service)
    oversized(binary, tree, root / "sweep-large", service)
    damaged(binary, tree, root / "sweep-damaged", service)
