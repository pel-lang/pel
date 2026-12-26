import ctypes as c
import random
import sys

word = c.c_uint64
unit = c.c_uint32
issued = 1 << 63
retired = issued - 1
maximum = (1 << 64) - 1


class Pair(c.Structure):
    _fields_ = [("first", word), ("second", word)]


def load(path):
    lib = c.CDLL(path)
    state = [c.POINTER(word), word]
    lib.issue.argtypes = state
    lib.issue.restype = Pair
    lib.give_back.argtypes = [*state, Pair]
    lib.give_back.restype = word
    lib.set_first.argtypes = [c.POINTER(unit), word, *state, word, Pair, unit]
    lib.set_first.restype = word
    lib.use_pair.argtypes = [*state, word]
    lib.use_pair.restype = Pair
    lib.use_last.argtypes = state
    lib.use_last.restype = Pair
    return lib


def history(lib, rng, count, width):
    version = [rng.choice([0, 1, 0, retired - 1, retired, maximum]) for _ in range(count)]
    busy, past = {}, []
    guard = [maximum - 5, 31]
    state = (word * (count + 2))(*version, *guard)
    space = [rng.getrandbits(32) for _ in range(count * width + 5)]
    data = (unit * len(space))(*space)
    checked = 0
    for step in range(512):
        op = rng.randrange(4)
        if op == 0:
            free = (i for i, v in enumerate(version) if v < retired and i not in busy)
            slot = next(free, count)
            stamp = 0
            if slot != count:
                stamp = issued + version[slot]
                busy[slot] = stamp
            got = lib.issue(state, count)
            assert (got.first, got.second) == (slot, stamp)
        else:
            invalid = [(maximum, issued), (count, issued), (0, 0), (0, maximum)]
            choices = list(busy.items()) * 4 + past[-3:] + invalid
            slot, stamp = rng.choice(choices)
            if rng.randrange(6) == 0:
                stamp ^= 1
            valid = busy.get(slot) == stamp
            if op == 1:
                result = lib.give_back(state, count, Pair(slot, stamp))
                if valid:
                    past.append((slot, busy.pop(slot)))
                    version[slot] += 1
            else:
                value = rng.getrandbits(32)
                result = lib.set_first(data, len(data) - 3, state, count, width, Pair(slot, stamp), value)
                if valid:
                    space[slot * width] = value
            assert result == int(not valid), (step, slot, stamp)
        assert list(state) == [busy.get(i, v) for i, v in enumerate(version)] + guard
        assert list(data) == space
        checked += 1
    return checked


def reuse(lib):
    state = (word * 2)(retired - 2, 0)
    data = (unit * 4)(11, 12, 13, 14)
    old = lib.issue(state, 2)
    assert (old.first, old.second) == (0, maximum - 2)
    assert lib.give_back(state, 2, old) == 0
    assert lib.give_back(state, 2, old) == 1
    new = lib.issue(state, 2)
    assert (new.first, new.second) == (0, maximum - 1)
    assert lib.set_first(data, 4, state, 2, 2, old, 0) == 1
    assert lib.give_back(state, 2, old) == 1
    assert list(data) == [11, 12, 13, 14]
    assert list(state) == [new.second, 0]
    assert lib.give_back(state, 2, new) == 0
    last = lib.issue(state, 2)
    assert (last.first, last.second) == (1, issued)
    full = lib.issue(state, 2)
    assert (full.first, full.second) == (2, 0)
    assert list(state) == [retired, issued]


def cleanup(lib):
    for a in (0, 17, retired - 1):
        for b in (0, 1, retired - 1):
            for code in (0, 1, 17, maximum):
                state = (word * 4)(a, b, issued + 7, 11)
                result = lib.use_pair(state, 4, code)
                assert (result.first, result.second) == (0 if code else 17, code)
                assert list(state) == [a + 1, b + 1, issued + 7, 11]
                state[0] = a
                result = lib.use_last(state, 1)
                assert (result.first, result.second) == (0, 1)
                assert list(state) == [a + 1, b + 1, issued + 7, 11]


if __name__ == "__main__":
    lib = load(sys.argv[1])
    rng = random.Random(1987)
    total = 0
    for count in (0, 1, 2, 7, 16, 31):
        for width in (1, 3, 8, 15):
            total += history(lib, rng, count, width)
    reuse(lib)
    cleanup(lib)
    print(f"{total} random slot operations")
    assert total >= 12288
