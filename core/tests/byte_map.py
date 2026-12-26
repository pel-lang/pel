import collections
import random
import struct
import subprocess
import sys


MAX = (1 << 64) - 1
REQUEST = struct.Struct("<BHQ")
FRAME = struct.Struct("<4BQBQ23Q130Q384s")
SEED = 6831
totals = collections.Counter()


def digest(key):
    h = 14695981039346656037
    for byte in key:
        h = ((h ^ byte) * 1099511628211) & MAX
    return h


def inspect(slots, meta, data, serial, expected):
    high = meta[5]
    assert meta[2:5] == [384, 0, 1] and meta[7] == serial
    assert 10 <= high <= len(meta) and high % 5 == 0
    assert meta[high:] == [999] * (len(meta) - high)
    assert meta[9] == sum(8 + len(k) for k in expected)
    active = {d for d in range(10, high, 5) if meta[d + 4]}
    assert sorted(d for d in slots if d) == sorted(active)
    assert meta[8] == 0 or meta[8] in active
    free = set(range(10, high, 5)) - active
    d = meta[6]
    while d:
        free.remove(d)
        d = meta[d + 1]
    assert not free
    records = {}
    previous = end = 0
    d = meta[1]
    while d:
        active.remove(d)
        left, right, start, stop, stamp = meta[d : d + 5]
        assert left == previous and end <= start and start + 8 <= stop <= len(data)
        assert 0 < stamp <= serial
        key = data[start + 8 : stop]
        assert key not in records and int.from_bytes(data[start : start + 8], "little") == expected[key]
        records[key] = (d, stamp, start)
        i = digest(key) % len(slots)
        for _ in slots:
            assert slots[i]
            if slots[i] == d:
                break
            i = (i + 1) % len(slots)
        else:
            raise AssertionError((key, d, slots))
        previous, end, d = d, stop, right
    assert not active and previous == meta[0] and records.keys() == expected.keys()
    return records


def trace(operations, serial=0):
    requests = bytearray(struct.pack("<Q", serial))
    for op, key, value in operations:
        requests.extend(REQUEST.pack(op, len(key), value))
        requests.extend(key)
    done = subprocess.run([sys.argv[1]], input=requests, capture_output=True, timeout=15)
    assert (done.returncode, done.stderr) == (0, b""), (done.returncode, done.stderr)
    assert len(done.stdout) == FRAME.size * len(operations)
    capacity = 8
    expected = {}
    old_slots = [0] * 8 + [999] * 15
    old_meta = [0, 0, 384, 0, 1, 10, 0, serial, 0, 0] + [999] * 120
    old_data = bytes([165]) * 384
    old_records = {}
    for step, (op, key, value) in enumerate(operations):
        frame = FRAME.unpack_from(done.stdout, step * FRAME.size)
        size, count, status, present, before, found, after, *words, data = frame
        slots, meta = words[:23], words[23:]
        try:
            assert (present, before) == (key in expected, expected.get(key, 0))
            if op == 2:
                code = 7
            elif op == 1:
                code = 5 if key in expected else 6
                expected.pop(key, None)
            elif key in expected:
                code = 1
                expected[key] = value
            elif len(expected) == len(slots):
                code = 2
            elif sum(8 + len(k) for k in expected) + 8 + len(key) > len(data):
                code = 3
            elif serial == MAX:
                code = 4
            else:
                code = 0
                if len(expected) >= capacity - capacity // 4:
                    capacity = min(capacity * 2, len(slots))
                serial += 1
                expected[key] = value
            assert (status, count, size) == (code, len(expected), capacity)
            assert (found, after) == (key in expected, expected.get(key, 0))
            assert slots[capacity:] == old_slots[capacity:]
            if code not in (0, 5):
                assert slots == old_slots and meta == old_meta
            if code == 1:
                start = old_records[key][2]
                assert data == old_data[:start] + value.to_bytes(8, "little") + old_data[start + 8 :]
            elif code != 0:
                assert data == old_data
            records = inspect(slots[:capacity], meta, data, serial, expected)
            for k in records.keys() & old_records.keys():
                assert records[k][:2] == old_records[k][:2]
                if records[k][2] != old_records[k][2]:
                    assert code == 0
                    totals["moves"] += 1
            if code == 0:
                assert records[key][:2] == (old_meta[6] or old_meta[5], serial)
            totals[code] += 1
            old_slots, old_meta, old_data, old_records = slots, meta, data, records
        except Exception:
            print(f"Seed {SEED}, operation {step}: {op}, {key!r}, {value}, {frame[:7]}", flush=True)
            raise


def put(key, value=1):
    return 0, key, value


def delete(key):
    return 1, key, 0


def get(key):
    return 2, key, 0


def tests():
    collision = []
    for n in range(50000):
        key = n.to_bytes(4, "little")
        if digest(key) % (16 * 23) == 16 * 23 - 1:
            collision.append(key)
            if len(collision) == 26:
                break
    assert len(collision) == 26
    trace(
        [put(k, i) for i, k in enumerate(collision)]
        + [get(k) for k in reversed(collision)]
        + [put(collision[0], MAX), delete(collision[0]), delete(collision[0])]
        + [put(collision[23]), delete(collision[11]), put(collision[24])]
        + [get(k) for k in collision]
        + [delete(k) for k in collision]
        + [put(b"", 0), get(b""), put(b"", MAX), delete(b"")]
    )
    a, b, c, d = [bytes([i]) * 88 for i in range(4)]
    trace(
        [put(a), put(b), put(c), put(d), put(b""), put(b, MAX), delete(a), delete(c)]
        + [put(b"x" * 184), get(b), get(d), put(b"fail"), delete(b"x" * 184), put(b"ok")]
    )
    assert totals["moves"] == 2
    trace([put(b"x" * 377), put(b"x" * 376), put(b""), delete(b"x" * 376), put(b"")])
    trace([put(b""), put(b"x"), put(b"", 9), delete(b""), put(b"y"), get(b"y")], MAX - 1)
    rng = random.Random(SEED)
    for _ in range(8):
        keys = [b"", b"\0", b"\xff\n", b"\xff\n\0", b"\t"] + [
            rng.randbytes(rng.randrange(1, 37)) for _ in range(29)
        ]
        ops = [put(k, i) for i, k in enumerate(keys[:5])]
        for _ in range(400):
            k = rng.choice(keys)
            choice = rng.randrange(10)
            if choice < 5:
                ops.append(put(k, rng.getrandbits(64)))
            elif choice < 8:
                ops.append(delete(k))
            else:
                ops.append(get(k))
        trace(ops + [get(k) for k in keys] + [delete(k) for k in keys] + [put(b"z" * 376)])
    assert all(totals[i] for i in range(8))
    assert min(totals[0], totals[1], totals[5], totals[7]) > 250
    assert totals["moves"] > 100
    print(f"{sum(totals[i] for i in range(8))} map operations checked, {totals['moves']} live records moved", flush=True)


if __name__ == "__main__":
    tests()
