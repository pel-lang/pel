import ctypes
import itertools
import re
import sys
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
import crossed
from aside import LARGE, LASTING, Follower, encode, log_of, parsed, shown

STORE, POOL, NOW = 1 << 18, 1 << 20, 10**12
KINDS = "none text number hash dated list set numbers sorted stream".split()
MORE = """
mset N1 a N2 b|msetnx N1 a N2 b|msetex 2 N1 a N2 b ex 1000|setex N1 100 v|sadd N1 a1 a2|sadd K a1 a2 a3 a4 a5 a6 a7 a8 a9
rpush K a1 a2 a3 a4 a5 a6 a7 a8 a9|lpush N1 a1 a2|hset N1 a1 b|hset K a1 b a2 b a3 b a4 b a5 b|hsetex N1 ex 1000 fields 1 a1 b
hsetex K ex 1000 fields 3 a1 b a2 b a3 b|zadd N1 1 a1 2 a2|zadd K 1 a1 2 a2 3 a3 4 a4 5 a5 6 a6|geoadd N1 1 2 a1 3 4 a2|xadd N1 1-1 a b|rpoplpush K N1|hmset K a1 b a2 b a3 b a4 b a5 b
geosearchstore D K fromlonlat -179 -85 byradius 20000 km|geosearchstore N1 K fromlonlat -179 -85 byradius 20000 km
"""
KEEPS_A_PART = set()
GIVES_LESS = set()
MUST = """
copy geoadd geosearchstore hexpire hgetex hincrby hset hsetex hsetnx linsert lmove lpush lset restore rpoplpush rpush sadd sdiffstore sinterstore
smove sort sunionstore xadd xclaim xgroup xreadgroup zadd zdiffstore zincrby zinterstore zrangestore zunionstore
""".split()
SIZES = (crossed.SMALL, False), (crossed.LARGE, False), (crossed.SMALL, True)


def words(call, long):
    out = []
    for x in call:
        x = x if isinstance(x, bytes) else str(x).encode()
        out.append(x + b"x" * 600 if long and re.fullmatch(rb"[eav]\d+", x) else x)
    return out


def look(side):
    was, side.table[0] = side.table[0], NOW
    try:
        return shown(side, [b"K", b"O", b"D", b"N1", b"N2"])
    finally:
        side.table[0] = was


def flat(reply):
    return sorted(map(str, crossed.flat([parsed(reply)])))


class Pair:
    def __init__(self, path, evict):
        self.live, self.copy = (Follower(path, STORE, POOL) for _ in range(2))
        self.live.table[0], self.live.table[12] = NOW, evict
        self.copy.table[0], self.copy.table[28] = 0, NOW
        self.fault = ctypes.c_uint64.from_buffer(self.live.memory, self.live.whole - 8)
        self.blank = self.state()

    def state(self):
        sides = self.live, self.copy
        return [(x, bytes(x)) for side in sides for x in (side.table, side.memory)]

    def back(self, state):
        for x, was in state:
            ctypes.memmove(x, was, len(was))

    def tell(self, call):
        reply = self.live.ask(encode(call))
        self.copy.follow(log_of(self.live))
        return reply


def tried(pair, state, before, call, met):
    pair.back(state)
    whole = pair.live.ask(encode(call))
    done, name = look(pair.live), call[0].decode()
    faults = [form + n for n in range(1, 500) for form in LASTING]
    faults += [(2 << 32) + size for size in LARGE]
    asked, first = True, faults[0]
    for fault in faults:
        form = fault >> 32 << 32
        if form in LASTING and not asked:
            continue
        pair.back(state)
        pair.fault.value = fault
        reply = pair.live.ask(encode(call))
        left, pair.fault.value = pair.fault.value, 0
        if form in LASTING and left > form:
            if fault == first:
                return
            asked = False
            continue
        pair.live.right()
        met[name] += 1
        told = " ".join(x[:12].decode("latin-1") for x in call[:12]), fault, reply[:40]
        pair.copy.follow(log_of(pair.live))
        now = look(pair.live)
        assert now == look(pair.copy), ("the log says something else", *told)
        if pair.live.table[12]:
            continue
        if reply[:4] == b"-OOM":
            if now != before:
                met["part", name] += 1
                assert name in KEEPS_A_PART, ("a part of it stays", *told)
        elif now != done or flat(reply) != flat(whole):
            met["less", name] += 1
            assert name in GIVES_LESS, ("another answer without an error", *told)
    assert not asked, (call[:4], "asks for memory without end")


def main():
    path, met = sys.argv[1], Counter()
    rows = (crossed.CALLS + MORE).replace("\n", "|").split("|")
    calls = [row.split() for row in rows if row and row.split()[0] not in ("debug",)]
    for evict in (0, 1):
        pair = Pair(path, evict)
        pair.tell([b"SADD", b"D", b"moved", b"m" * 600])
        dumped = parsed(pair.live.ask(encode([b"DUMP", b"D"])))
        for kind, (some, long), dies in itertools.product(KINDS, SIZES, (False, True)):
            if kind == "none" and dies:
                continue
            pair.back(pair.blank)
            start = [["HSET", "O", "a", "1", "b", "2"], ["SADD", "D", "e1", "d2"]]
            start += crossed.filled(kind, some)
            if dies:
                start.append(["PEXPIREAT", "K", 3 * NOW])
            for call in start:
                assert pair.tell(words(call, long))[:1] != b"-", call
            state, before = pair.state(), look(pair.live)
            assert before == look(pair.copy), (kind, long, dies)
            for call in calls:
                call = [dumped if x == "DUMPED" else x for x in call]
                tried(pair, state, before, words(call, long), met)
    missing = [x for x in MUST if not met[x]]
    missing += [x for x in KEEPS_A_PART if not met["part", x]]
    missing += [x for x in GIVES_LESS if not met["less", x]]
    assert not missing, ("no request of these was refused", missing)
    count = sum(n for name, n in met.items() if isinstance(name, str))
    print(f"{count} refused requests for memory: the log is right, the old value stays")


if __name__ == "__main__":
    main()
