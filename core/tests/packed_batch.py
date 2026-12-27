from collections import Counter
import random
import struct
import subprocess
import sys


ADD, REMOVE, SET, DELETE = range(4)
DONE, INVALID, FULL, WORKSPACE = range(4)
SEED = 483271


def record(value):
    return struct.pack("<I", len(value)) + value


def encode(rows):
    return b"".join(record(value) for row in rows for value in row)


def sequential(op, initial, edits, limit):
    rows = list(initial)
    size = len(encode(rows))
    changed = 0
    for item in edits:
        match = next((i for i, row in enumerate(rows) if row[0] == item[0]), None)
        if op in (REMOVE, DELETE):
            if match is not None:
                size -= len(encode([rows.pop(match)]))
                changed += 1
        elif match is None:
            rows.append(item)
            size += len(encode([item]))
            changed += 1
        elif op == SET:
            size += len(item[1]) - len(rows[match][1])
            rows[match] = item
        if size > limit:
            return FULL, 0, encode(initial)
    result = encode(rows)
    assert len(result) == size
    return DONE, changed, result


def main(binary, scale=False):
    rng = random.Random(SEED)
    tests = []
    totals = Counter()

    def case(op, initial, edits, expected, limit, *, room=None, used=None):
        before = initial if isinstance(initial, bytes) else encode(initial)
        incoming = edits if isinstance(edits, bytes) else encode(edits)
        status, changed, after = expected
        if room is None:
            room = limit + 16 * len(edits)
        if used is None:
            used = len(before)
        buf = rng.randbytes(7) + before + rng.randbytes(limit - len(before) + 9)
        request = struct.pack("<5Q", op, limit, used, len(incoming), room) + buf + incoming
        if status == DONE:
            expected_buf = buf[:7] + after + buf[7 + len(after):]
            size = len(after)
        else:
            expected_buf = buf
            size = used
        reply = struct.pack("<3Q", size, changed, status) + expected_buf
        tests.append((request, reply))
        totals[status] += 1

    for op in (ADD, REMOVE, SET, DELETE):
        case(op, [], [], (DONE, 0, b""), 0)
        case(op, [], [], (INVALID, 0, b""), 0, used=2**64 - 1)
        case(op, [], [], (WORKSPACE, 0, b""), 8, room=7)
        item = (b"k", b"v") if op == SET else (b"k",)
        case(op, [], [item], (WORKSPACE, 0, b""), 8, room=23)
        for malformed in (b"\0", b"\xff" * 4, b"\x02\0\0\0a"):
            case(op, malformed, [], (INVALID, 0, b""), 12)
            case(op, [], malformed, (INVALID, 0, b""), 12)
        for _ in range(420 if scale else 84):
            keys = [b"", b"\0", b"\xff", b"\r\n", b"a", b"a\0", b"a\xff"]
            keys.extend(rng.randbytes(rng.randrange(1, 29)) for _ in range(rng.randrange(1, 48)))
            initial = []
            for _ in range(rng.randrange(48)):
                key = rng.choice(keys)
                value = rng.randbytes(rng.randrange(33))
                initial.append((key, value) if op in (SET, DELETE) else (key,))
            edits = []
            for _ in range(rng.choice([1, 2, 15, 16, 17, 32, 33, 63, 97])):
                key = rng.choice(keys)
                edits.append((key, rng.randbytes(rng.randrange(49))) if op == SET else (key,))
            limit = len(encode(initial)) + rng.choice([0, 1, 4, 32, 73, 1024])
            expected = sequential(op, initial, edits, limit)
            case(op, initial, edits, expected, limit)
    for size in (0, 1, 8, 32, 1000):
        first = [(b"name", b"x" * size)]
        edits = [(b"name", b"a" * (size + 1)), (b"name", b"")]
        case(SET, first, edits, (FULL, 0, b""), len(encode(first)))
        case(SET, first, edits, (DONE, 0, encode(edits[-1:])), len(encode(first)) + 1)
    for op in (SET, DELETE):
        case(op, [(b"name",)], [], (INVALID, 0, b""), 40)
    case(SET, [], [(b"unpaired",)], (INVALID, 0, b""), 40)
    if scale:
        few = [(b"",)] * 43690
        case(ADD, [], few, (DONE, 1, record(b"")), 4)
        keys = [(i.to_bytes(4, "big"),) for i in range(12000)]
        case(ADD, [], keys[::-1] + keys, (DONE, len(keys), encode(keys[::-1])), 96000)
        case(REMOVE, keys, keys[::2] * 2, (DONE, len(keys) // 2, encode(keys[1::2])), 96000)
    run = subprocess.run([binary], input=b"".join(t[0] for t in tests), capture_output=True, timeout=90)
    assert run.returncode == 0, (run.returncode, run.stderr)
    at = 0
    for i, (request, expected) in enumerate(tests):
        actual = run.stdout[at:at + len(expected)]
        assert actual == expected, (i, struct.unpack("<5Q", request[:40]), actual[:100], expected[:100])
        at += len(expected)
    assert at == len(run.stdout)
    print(f"packed batch seed {SEED}, {len(tests)} cases matched including all guard and unused bytes, {dict(totals)}")


if __name__ == "__main__":
    main(sys.argv[1], "--scale" in sys.argv[2:])
