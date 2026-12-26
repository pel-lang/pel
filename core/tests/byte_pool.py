import collections
import random
import struct
import subprocess
import sys


MAX = (1 << 64) - 1
REPLY = struct.Struct("<4Q50Q97s")
SEED = 731
rng = random.Random(SEED)


class Pool:
    def __init__(self, process):
        self.process = process
        self.live = {}
        self.meta = [0, 0, 97, 0, 1, 10, 0, 0, 0, 0] + [999] * 40
        self.data = bytearray(97)
        self.totals = collections.Counter()

    def exchange(self, op, a=0, b=0, c=0):
        self.process.stdin.write(struct.pack("<4Q", op, a, b, c))
        self.process.stdin.flush()
        raw = self.process.stdout.read(REPLY.size)
        assert len(raw) == REPLY.size, (self.process.poll(), op, a, b, c)
        code, pool, slot, stamp, *meta, data = REPLY.unpack(raw)
        if code:
            assert meta == self.meta and data == self.data, (op, a, b, c, code)
        self.totals[op, code] += 1
        return code, (pool, slot, stamp), meta, data

    def addresses(self):
        return sorted(self.live, key=lambda key: self.live[key][0])

    def gaps(self):
        at = 0
        for key in self.addresses():
            start, contents = self.live[key]
            yield at, start - at
            at = start + len(contents)
        yield at, 97 - at

    def check(self, m, data, pool, serial):
        assert m[2:5] == [97, 0, pool] and m[7] == serial
        high = m[5]
        assert 10 <= high <= len(m) and high % 5 == 0
        assert m[high:] == self.meta[high:]
        assert m[9] == sum(len(value) for _, value in self.live.values())
        assert data == self.data
        active = self.addresses()
        slots = [0] + [key[1] for key in active] + [0]
        assert m[8] in slots and m[0] == slots[-2] and m[1] == slots[1]
        assert len(set(slots)) == len(active) + 1
        free = set(range(10, high, 5))
        for index, key in enumerate(active, 1):
            tag, slot, stamp = key
            start, contents = self.live[key]
            end = start + len(contents)
            assert tag == pool and 0 < stamp <= serial and 0 <= start < end <= 97
            assert m[slot : slot + 5] == [slots[index - 1], slots[index + 1], start, end, stamp]
            assert data[start:end] == contents, (key, contents)
            free.remove(slot)
        assert all(width >= 0 for _, width in self.gaps())
        i = m[6]
        while i:
            assert i in free and m[i + 4] == 0
            free.remove(i)
            i = m[i + 1]
        assert not free
        self.meta = m

    def alloc(self, n):
        pool, serial = self.meta[4], self.meta[7]
        gaps = {at for at, width in self.gaps() if width >= n}
        if not n:
            expected = 1
        elif n > 97 - self.meta[9]:
            expected = 2
        elif serial == MAX:
            expected = 5
        elif len(self.live) == 8:
            expected = 4
        elif not gaps:
            expected = 3
        else:
            expected = 0
        code, key, m, data = self.exchange(0, n)
        assert code == expected, (n, code, expected, gaps)
        if code:
            assert key == (0, 0, 0)
            return None
        serial += 1
        slot = key[1]
        assert key == (pool, self.meta[6] or self.meta[5], serial)
        start = m[slot + 2]
        assert start in gaps
        value = bytes((serial + j) & 255 for j in range(n))
        self.live[key] = start, value
        self.data[start : start + n] = value
        self.check(m, data, pool, serial)
        return key

    def release(self, key):
        code, echoed, m, data = self.exchange(1, *key)
        assert echoed == key
        assert code == (0 if key in self.live else 6), (code, key)
        if code == 0:
            del self.live[key]
            self.check(m, data, self.meta[4], self.meta[7])

    def compact(self):
        code, _, m, data = self.exchange(2)
        assert not code
        at = 0
        for key in self.addresses():
            _, value = self.live[key]
            self.live[key] = at, value
            self.data[at : at + len(value)] = value
            at += len(value)
        self.check(m, data, self.meta[4], self.meta[7])

    def reset(self, pool, serial=0):
        code, _, m, data = self.exchange(3, pool, serial)
        assert not code and m[5] == 10
        self.live.clear()
        self.check(m, data, pool, serial)


def trace(pool):
    for n in (0, 98, MAX):
        pool.alloc(n)
    a, b, c, d = [pool.alloc(n) for n in (17, 31, 26, 20)]
    pool.release(b)
    pool.release(b)
    pool.alloc(32)
    replacement = pool.alloc(14)
    assert replacement[1] == b[1]
    pool.release(b)
    pool.release(c)
    joined = pool.alloc(42)
    assert joined
    pool.compact()
    for slot in (0, 1, 9, 11, 30, 45, 50, MAX):
        pool.release((1, slot, a[2]))
    pool.release((0, a[1], a[2]))
    pool.release((1, a[1], 0))
    pool.reset(2)
    first = pool.alloc(1)
    assert first[1:] == a[1:]
    pool.release(a)
    for _ in range(7):
        pool.alloc(2)
    pool.alloc(1)
    pool.release(first)
    pool.compact()
    pool.reset(3, MAX - 1)
    last = pool.alloc(10)
    assert last[2] == MAX
    pool.alloc(2)
    pool.release(last)
    pool.alloc(2)
    pool.reset(4)
    pool.release(d)
    pool.release(last)
    pool.release(pool.alloc(97))
    retired = [a, b, c, d]
    for _ in range(2000):
        choice = rng.randrange(100)
        if not pool.live or choice < 50:
            pool.alloc(rng.randrange(1, 44))
        elif choice < 79:
            key = rng.choice(list(pool.live))
            pool.release(key)
            retired.append(key)
        elif choice < 90:
            pool.release(rng.choice(retired))
        else:
            pool.compact()
    for key in list(pool.live):
        pool.release(key)
    pool.compact()
    whole = pool.alloc(97)
    assert whole
    assert pool.totals[0, 0] > 400 and pool.totals[1, 0] > 400
    assert all(pool.totals[0, code] for code in range(6))
    assert pool.totals[1, 6] > 100 and pool.totals[2, 0] > 100


with subprocess.Popen([sys.argv[1]], stdin=subprocess.PIPE, stdout=subprocess.PIPE) as process:
    pool = Pool(process)
    try:
        trace(pool)
    except Exception:
        print(f"Seed {SEED}, operation {pool.totals.total()}, metadata {pool.meta}", flush=True)
        raise
    process.stdin.close()
    assert process.wait(timeout=5) == 0
    print(
        f"{pool.totals.total()} pool operations checked, {pool.totals[2, 0]} compactions",
        flush=True,
    )
