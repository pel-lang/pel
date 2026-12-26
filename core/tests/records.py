import ctypes as c
import random
import struct
import sys

word = c.c_uint64
byte = c.c_uint8
issued = 1 << 63
retired = issued - 1
maximum = (1 << 64) - 1


class Pair(c.Structure):
    _fields_ = [("first", word), ("second", word)]


def load(path):
    library = c.CDLL(path)
    data = [c.POINTER(byte), word]
    state = [c.POINTER(word), word]
    layout = [*data, *state, word]
    library.insert_note.argtypes = [*layout, *data, *data, word]
    library.insert_note.restype = Pair
    library.find_note.argtypes = [*layout, word, word, *data, *data]
    library.find_note.restype = Pair
    library.discard_note.argtypes = [*state, Pair]
    library.discard_note.restype = word
    return library


def buffer(s):
    return (byte * len(s)).from_buffer_copy(s)


def history(lib, rng, count, width):
    version = [0] * count
    if count > 1:
        version[1] = retired - 2
    guard = [maximum, 41]
    state = (word * (count + 2))(*version, *guard)
    expected = bytearray(rng.randbytes(count * width + 11))
    space = buffer(expected)
    layout = (space, len(space) - 7, state, count, width)
    live, stale = {}, []

    def insert(key, value, time):
        free = (i for i, v in enumerate(version) if i not in live and v < retired)
        image = struct.pack("<BIIQ", 0, len(key), len(value), time) + key + value
        slot = next(free, count) if len(image) <= width else count
        stamp = 0
        if slot != count:
            stamp = issued + version[slot]
            live[slot] = (stamp, key, value)
            start = slot * width
            expected[start : start + len(image)] = image
        k, v = buffer(key), buffer(value)
        got = lib.insert_note(*layout, k, len(k), v, len(v), time)
        assert (got.first, got.second) == (slot, stamp)
        assert bytes(k) == key and bytes(v) == value
        return slot, stamp

    def discard(slot, stamp):
        valid = slot in live and live[slot][0] == stamp
        assert lib.discard_note(state, count, Pair(slot, stamp)) == int(not valid)
        if valid:
            stale.append((slot, stamp, live.pop(slot)[1]))
            version[slot] += 1

    def find(slot, stamp, key, limit):
        status, value = 1, b""
        if slot in live and live[slot][:2] == (stamp, key):
            stored = live[slot][2]
            status, value = (0, stored) if len(stored) <= limit else (3, b"")
        original = rng.randbytes(limit + 11)
        k, out = buffer(key), buffer(original)
        got = lib.find_note(*layout, slot, stamp, k, len(k), out, limit)
        assert (got.first, got.second) == (status, len(value))
        assert bytes(out) == value + original[len(value) :] and bytes(k) == key

    checked = 0

    def check_state():
        nonlocal checked
        checked += 1
        assert bytes(space) == expected
        assert list(state) == [live[i][0] if i in live else v for i, v in enumerate(version)] + guard

    old = insert(b"", b"", maximum)
    check_state()
    discard(*old)
    check_state()
    new = insert(b"", bytes(max(width - 17, 0)), 1)
    check_state()
    find(*old, b"", width)
    check_state()
    discard(*old)
    check_state()
    find(*new, b"", width)
    check_state()

    for _ in range(474):
        if rng.randrange(3) == 0:
            size = rng.choice((0, 1, 3, max(0, width - 17), max(0, width - 16), rng.randrange(width)))
            length = rng.randrange(size + 1)
            insert(rng.randbytes(length), rng.randbytes(size - length), rng.getrandbits(64))
        else:
            current = [(i, stamp, key) for i, (stamp, key, _) in live.items()]
            invalid = [(maximum, issued, b""), (count, 0, b"")]
            slot, stamp, key = rng.choice(current * 3 + stale[-4:] + invalid)
            if rng.randrange(6) == 0:
                stamp ^= 1
            if rng.randrange(3) == 0:
                discard(slot, stamp)
            else:
                if rng.randrange(3) == 0:
                    key += b"\x00"
                find(slot, stamp, key, rng.choice((0, width, rng.randrange(width))))
        check_state()
    return checked


def truncated(lib):
    for width in (1, 16, 17, 23):
        src = buffer(b"\xff" * (width + 64))
        state = (word * 2)(issued, issued + 1)
        out = buffer(b"sentinel")
        got = lib.find_note(src, len(src), state, 2, width, 0, issued, buffer(b""), 0, out, len(out))
        assert (got.first, got.second) == (2, 0)
        assert bytes(out) == b"sentinel"


if __name__ == "__main__":
    lib = load(sys.argv[1])
    rng = random.Random(11311)
    total = 0
    for count in (0, 1, 2, 7, 32):
        for width in (1, 16, 17, 18, 23, 32, 65, 256):
            total += history(lib, rng, count, width)
    truncated(lib)
    print(f"{total} record operations")
    assert total >= 19200
