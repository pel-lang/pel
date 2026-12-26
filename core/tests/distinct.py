import os
import random
import select
import struct
import subprocess
import sys


tool, tiny, inspect = sys.argv[1:]
rng = random.Random(507)
frame = struct.Struct("<BBB64Q1024s")


def model(data):
    seen = set()
    out = bytearray()
    lines = data.split(b"\n")
    for key in lines[:-1]:
        if key not in seen:
            out.extend(key + b"\n")
            seen.add(key)
    if lines[-1] not in seen:
        out.extend(lines[-1])
    return bytes(out)


def run(exe, data, error=b"", prefix=b"", args=()):
    done = subprocess.run([exe, *args], input=data, capture_output=True, timeout=15)
    want = prefix if error else model(data)
    code = 2 if args else int(bool(error))
    assert (done.returncode, done.stderr) == (code, error), (
        data[:80],
        done.returncode,
        done.stderr,
    )
    if done.stdout != want:
        at = next(
            (i for i, (a, b) in enumerate(zip(done.stdout, want)) if a != b),
            min(len(done.stdout), len(want)),
        )
        raise AssertionError((data[:80], at, done.stdout[at : at + 60], want[at : at + 60]))


def fragmented():
    with subprocess.Popen(
        [tool], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, bufsize=0
    ) as p:
        for piece, want in (
            (b"one\ntw", b"one\n"),
            (b"o\none\n\0", b"two\n"),
            (b"z\nend", b"\0z\n"),
        ):
            p.stdin.write(piece)
            assert select.select([p.stdout], [], [], 5)[0], piece
            assert p.stdout.read(len(want)) == want, piece
        out, errors = p.communicate(timeout=5)
        assert (p.returncode, out, errors) == (0, b"end", b""), (p.returncode, out, errors)


def faults():
    read_end, write_end = os.pipe()
    try:
        p = subprocess.run([tool], stdin=write_end, capture_output=True, timeout=5)
        assert (p.returncode, p.stdout, p.stderr) == (1, b"", b"distinct: cannot read\n"), p
        for data in (b"line\n", b"last"):
            p = subprocess.run(
                [tool], input=data, stdout=read_end, stderr=subprocess.PIPE, timeout=5
            )
            assert (p.returncode, p.stderr) == (1, b"distinct: cannot write\n"), p
    finally:
        os.close(read_end)
        os.close(write_end)


def home(key, capacity):
    h = 14695981039346656037
    for byte in key:
        h = ((h ^ byte) * 1099511628211) % (1 << 64)
    return (h >> 32) & (capacity - 1)


def audit(operations):
    data = b"".join(bytes([len(key)]) + key for key in operations)
    p = subprocess.run([inspect], input=data, capture_output=True, timeout=10)
    assert p.returncode == 0, (p.returncode, p.stderr)
    assert len(p.stdout) == frame.size * len(operations)
    capacity = 8
    previous = [0] * 8 + [999] * 56
    records = bytearray(8) + bytearray([165]) * 1016
    used = 8
    offsets = {}
    for step, key in enumerate(operations):
        size, count, status, *slots, keys = frame.unpack_from(p.stdout, step * frame.size)
        if key in offsets:
            expected = 1
        elif len(offsets) == 64:
            expected = 2
        elif used + 8 + len(key) > len(records):
            expected = 3
        else:
            expected = 0
            if len(offsets) == 3 * capacity // 4 and capacity < 64:
                capacity *= 2
            offsets[key] = used
            struct.pack_into("<II", records, used, len(key), 0)
            used += 8
            records[used : used + len(key)] = key
            used += len(key)
            struct.pack_into("<Q", records, 0, used - 8)
        assert (size, count, status) == (capacity, len(offsets), expected), (
            step,
            key,
            size,
            count,
            status,
        )
        assert keys == records, (step, key)
        if expected:
            assert slots == previous, (step, key)
        assert slots[capacity:] == previous[capacity:], (step, key)
        active = slots[:capacity]
        assert sorted(x for x in active if x) == sorted(offsets.values()), (step, key)
        for entry, offset in offsets.items():
            i = home(entry, capacity)
            while active[i] != offset:
                assert active[i], (step, key, entry, i)
                i = (i + 1) % capacity
        previous = slots
    return len(operations)


matching = []
for i in range(10000):
    key = i.to_bytes(4, "little")
    if b"\n" not in key and home(key, 64) == 63:
        matching.append(key)
assert len(matching) >= 70
checks = audit(matching[:70] + matching[63::-1])
large = [bytes([i]) * 160 for i in range(6)]
checks += audit(large + [b"x", large[0], b"", b"", b"x"])
for _ in range(8):
    pool = [b"", b"\x00\n", b"\xff"] + [rng.randbytes(rng.randrange(1, 60)) for _ in range(50)]
    checks += audit(rng.choices(pool, k=120))
assert checks >= 1000
print(f"{checks} byte set operations checked", flush=True)

for data in (
    b"",
    b"\n",
    b"\n\n\n",
    b"\x00\n\x00\n\xff\r\n\xff",
    b"one\ntwo\none",
    b"abc\nab\na\nabc\n",
    b"a\r\na\na\r",
):
    run(tool, data)
    run(tiny, data)
for n in (4095, 4096, 4097, 1 << 20):
    key = b"x" * (n - 1) + b"y"
    run(tool, key + b"\n\n" + key + b"\n" + key)
    run(tool, b"first\n" + key)
run(tool, b"\n".join(matching + matching[::-1]))
pool = [rng.randbytes(rng.randrange(1, 160)).replace(b"\n", b"\0") for _ in range(6000)]
data = b"\n".join(pool + rng.choices(pool, k=12000) + pool[::-1])
assert len(set(pool)) > 5900 and len(data) > 1000000
run(tool, data)
print(f"{len(pool) * 2 + 12000} lines compared against the model", flush=True)
fragmented()
faults()
run(tool, b"ignored", b"usage: distinct\n", args=("extra",))
run(tiny, b"x" * 31 + b"\n" + b"x" * 31)
run(tiny, b"x" * 32)
run(tiny, b"ok\n" + b"x" * 32 + b"\n", b"distinct: line too long\n", b"ok\n")
run(tiny, b"x" * 33, b"distinct: line too long\n")
full = b"".join(bytes([i, 10]) for i in range(8))
run(tiny, full * 3)
run(tiny, full + b"new\n", b"distinct: no more slots\n", full)
packed = b"".join(bytes([i]) * 14 + b"\n" for i in range(4))
run(tiny, packed * 3)
run(tiny, packed + b"new", b"distinct: no room for keys\n", packed)
