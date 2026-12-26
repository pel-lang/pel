import collections
import itertools
import random
import struct
import subprocess
import sys


SEED = 8083
MAX = (1 << 64) - 1
LIMIT = 521
REQUEST = struct.Struct("<6Q")
REPLY = struct.Struct("<4Q3B541s")
rng = random.Random(SEED)


def record(value):
    return struct.pack("<I", len(value)) + value


def bounds(data, at):
    header = data[at : at + 4]
    if len(header) == 4:
        end = at + 4 + int.from_bytes(header, "little")
        if end <= len(data):
            return at + 4, end, True
    return 0, 0, False


def count(data):
    at = n = 0
    while at < len(data):
        _, at, ok = bounds(data, at)
        if not ok:
            return n, False
        n += 1
    return n, True


class Cases:
    def __init__(self):
        self.requests = bytearray()
        self.expected = []
        self.totals = collections.Counter()

    def add(self, data, start, stop=0, value=None, *, cap=LIMIT, used=None, read=False):
        op = 0 if read else 2 if value is None else 1
        if used is None:
            used = len(data)
        prefix = rng.randbytes(9)
        room = prefix + data + rng.randbytes(541 - len(prefix) - len(data))
        args = op, cap, used, start, stop, len(value or b"")
        self.requests.extend(REQUEST.pack(*args) + room + (value or b""))
        success = True
        if op:
            new = b"" if value is None else record(value)
            size = used - (stop - start) + len(new)
            success = start <= stop <= used <= cap and size <= cap
            if success:
                edited = data[:start] + new + data[stop:used]
                assert len(edited) == size
                if 0 < abs(size - used) < used - stop:
                    self.totals["right" if size > used else "left"] += 1
                used = size
                room = prefix + edited + room[len(prefix) + size :]
        data = room[9 : 9 + used] if used <= cap else b""
        n, valid = count(data)
        first, last, found = bounds(data, start)
        self.totals[op, success] += 1
        self.totals["malformed"] += not valid
        self.expected.append((args, (used, n, first, last, success, valid, found, room)))
        return success, data

    def run(self, path):
        done = subprocess.run([path], input=self.requests, capture_output=True, timeout=30)
        assert (done.returncode, done.stderr) == (0, b""), (done.returncode, done.stderr)
        assert len(done.stdout) == REPLY.size * len(self.expected)
        for i, ((args, wanted), observed) in enumerate(zip(self.expected, REPLY.iter_unpack(done.stdout), strict=True)):
            if observed != wanted:
                mismatch = next((j for j, (a, b) in enumerate(zip(observed[-1], wanted[-1])) if a != b), None)
                raise AssertionError((SEED, i, args, observed[:-1], wanted[:-1], "first differing byte", mismatch))
        t = self.totals
        assert t[1, True] >= 500 and t[2, True] >= 500, t
        assert t[1, False] >= 200 and t[2, False] >= 50, t
        assert t["left"] >= 100 and t["right"] >= 100 and t["malformed"] >= 500, t
        print(
            f"{len(self.expected)} cases, {t[1, True]} splices, {t[2, True]} erases, "
            f"{t[1, False] + t[2, False]} refused edits, {t['malformed']} malformed sequences, "
            f"{t['left']} overlapping left moves, {t['right']} overlapping right moves, seed {SEED}"
        )


def readers(cases):
    data = b"".join(map(record, (b"", b"\x00\xff", bytes(range(256)), b"", b"x" * 219)))
    for cut in range(len(data) + 1):
        for at in (0, 4, 10, 270, 274, cut, MAX):
            cases.add(data[:cut], at, cap=cut, read=True)
    for length in (1, 256, 1 << 24, 1 << 31, (1 << 32) - 1):
        for prefix in (b"", record(b""), record(b"abc") * 3):
            cases.add(prefix + struct.pack("<I", length), len(prefix), read=True)
    cases.add(bytes(520), 516, read=True)
    cases.add(bytes(521), 520, read=True)


def edits(cases):
    for cap in (0, 1, 3, 4, 5, 8, 16, 256, LIMIT):
        for size in (0, 1, 4, 255, 256, 516, 517, 518, 541):
            cases.add(b"", 0, 0, rng.randbytes(size), cap=cap)
    for n in range(1, 65):
        old = record(rng.randbytes(n))
        data = record(b"p") + old + record(rng.randbytes(159))
        for value in (None, b"", b"z" * (n - 1), b"x" * n, b"y" * (n + 1)):
            cases.add(data, 5, 5 + len(old), value)
            cases.add(data, 0, 0, value)
            cases.add(data, 0, len(data), value)
            cases.add(data, len(data), len(data), value)
    data = record(b"abcd") * 3
    for a, b in itertools.product((0, 8, 16, 24, 25, MAX), repeat=2):
        for used in (24, 25, MAX):
            for value in (None, b"", b"x" * 20):
                cases.add(data, a, b, value, cap=24, used=used)
    for a in range(8):
        for b in range(a, 9):
            cases.add(data, a, b, b"\xff\x00")
            cases.add(data, a, b)


def histories(cases):
    for capacity in (13, 35, 63, 127, 257, LIMIT):
        values = []
        data = b""
        for _ in range(500):
            i = rng.randrange(len(values) + 1)
            j = rng.randrange(i, len(values) + 1)
            value = rng.randbytes(rng.randrange(40)) if rng.randrange(4) else None
            a = sum(4 + len(v) for v in values[:i])
            b = sum(4 + len(v) for v in values[:j])
            ok, data = cases.add(data, a, b, value, cap=capacity)
            if ok:
                values[i:j] = [] if value is None else [value]
            assert data == b"".join(map(record, values))
            assert count(data) == (len(values), True)


if __name__ == "__main__":
    cases = Cases()
    readers(cases)
    edits(cases)
    histories(cases)
    cases.run(sys.argv[1])
