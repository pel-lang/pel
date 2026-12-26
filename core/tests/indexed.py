import ctypes as c
from pathlib import Path
import random
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import mend


class Index(c.Structure):
    _fields_ = [("end", c.c_uint64), ("count", c.c_uint64)]


def scan(data, limit, seq, prev):
    offsets, kinds = [], []
    pos = 0
    while pos + 32 <= len(data) and len(offsets) < limit:
        size, number = struct.unpack_from("<QQ", data, pos)
        end = pos + 24 + (size + 7) // 8 * 8
        if end + 8 > len(data) or number != seq + len(offsets):
            break
        prev = mend.blend(data[pos:end], prev)
        if int.from_bytes(data[end : end + 8], "little") != prev:
            break
        offsets.append(pos)
        kinds.append(data[pos + 24] if size else 0)
        pos = end + 8
    return pos, offsets, kinds


def check(library):
    mend.constants()
    origin = mend.head()[1]
    word, byte = c.c_uint64, c.c_uint8
    index = c.CDLL(library).log_index
    index.argtypes = [c.POINTER(byte), word, c.POINTER(word), word, c.POINTER(byte), word, word, word]
    index.restype = Index

    def run(data, capacity, tags, seq=0, prev=origin):
        end, offsets, kinds = scan(data, min(capacity, tags), seq, prev)
        buf = (byte * len(data)).from_buffer_copy(data)
        empty = [0x1122334455667788] * (capacity + 3)
        unused = [201] * (tags + 3)
        positions = (word * len(empty))(*empty)
        codes = (byte * len(unused))(*unused)
        result = index(buf, len(data), positions, capacity, codes, tags, seq, prev)
        assert bytes(buf) == data
        assert (result.end, result.count) == (end, len(offsets))
        assert list(positions) == offsets + empty[len(offsets) :]
        assert list(codes) == kinds + unused[len(kinds) :]

    frames = [[mend.entry(b"SET", b"a", b"value")], [], [mend.entry(b"DEL", b"a")], [mend.entry(b"GET", b"a")]]
    full = mend.written(frames)[0][32:]
    for a in range(6):
        for b in range(6):
            for cut in range(len(full) + 1):
                run(full[:cut], a, b)
    for pos in range(len(full)):
        damaged = bytearray(full)
        damaged[pos] ^= 1 << (pos % 8)
        run(damaged, 5, 5)
    rng = random.Random(917)
    for _ in range(160):
        frames = [[rng.randbytes(rng.randrange(25)) for _ in range(rng.randrange(4))] for _ in range(rng.randrange(19))]
        buf = mend.written(frames)[0][32:]
        run(buf, rng.randrange(21), rng.randrange(21))
        run(buf, 32, 32, seq=1)
        run(buf + rng.randbytes(33), 32, 32)
        if frames:
            end, _, _ = scan(buf, 1, 0, origin)
            run(buf[end:], 32, 32, seq=1, prev=int.from_bytes(buf[end - 8 : end], "little"))
    run(bytes([255]) * 40, 1, 1)


class Append(c.Structure):
    _fields_ = [("end", c.c_uint64), ("error", c.c_uint64)]


class Reply(c.Structure):
    _fields_ = [("status", c.c_uint64), ("written", c.c_uint64)]


def notes(library):
    read = c.CDLL(library).read_note
    byte = c.c_uint8
    read.argtypes = [c.POINTER(byte), c.c_uint64] * 3
    read.restype = Reply

    def run(data, key, capacity):
        status, value = 2, b""
        if len(data) >= 17:
            _, k, v, _ = struct.unpack_from("<BIIQ", data)
            if k + v <= len(data) - 17:
                if data[17 : 17 + k] != key:
                    status = 1
                elif v > capacity:
                    status = 3
                else:
                    status, value = 0, data[17 + k : 17 + k + v]
        buf = (byte * len(data)).from_buffer_copy(data)
        query = (byte * len(key)).from_buffer_copy(key)
        untouched = bytes([211]) * (capacity + 16)
        out = (byte * len(untouched)).from_buffer_copy(untouched)
        result = read(buf, len(data), query, len(key), out, capacity)
        assert (result.status, result.written) == (status, len(value))
        assert bytes(out) == value + untouched[len(value) :]
        assert bytes(buf) == data and bytes(query) == key

    rng = random.Random(911)
    for length in (0, 1, 4, 7, 8, 9, 15, 16, 17, 31, 64, 255):
        key = rng.randbytes(length)
        for n in (0, 1, 7, 8, 15, 16, 17, 129):
            value = rng.randbytes(n)
            note = mend.entry(b"SET", key, value)
            for cut in range(len(note) + 1):
                run(note[:cut], key, n + 8)
            for capacity in {0, max(n - 1, 0), n, n + 9}:
                run(note, key, capacity)
                run(note, key + b"x", capacity)
                run(note + mend.entry(b"DEL", key), key, capacity)
                if key:
                    run(note, key[:-1] + bytes([key[-1] ^ 1]), capacity)
    run(bytes([255]) * 32, b"", 32)
    for _ in range(128):
        key = rng.randbytes(rng.randrange(80))
        note = bytearray(mend.entry(b"SET", key, rng.randbytes(rng.randrange(83))))
        note[rng.randrange(len(note))] ^= 1 << rng.randrange(8)
        run(note, key, rng.randrange(84))

    append = c.CDLL(library).append_note
    ptr, word = c.POINTER(byte), c.c_uint64
    append.argtypes = [ptr, word, word, word, ptr, word, ptr, word, word]
    append.restype = Append

    def write(buf, limit, used, kind, key, value, time):
        before = bytes(buf)
        record = struct.pack("<BIIQ", kind, len(key), len(value), time) + key + value
        name = (byte * len(key)).from_buffer_copy(key)
        data = (byte * len(value)).from_buffer_copy(value)
        result = append(buf, limit, used, kind, name, len(key), data, len(value), time)
        assert bytes(name) == key and bytes(data) == value
        end = used + len(record)
        if end > limit:
            assert (result.end, result.error) == (used, 1)
            assert bytes(buf) == before
        else:
            assert (result.end, result.error) == (end, 0)
            assert bytes(buf) == before[:used] + record + before[end:]
            written = bytes(buf[used:end])
            run(written, key, len(value))
            run(written, key + b"x", len(value))
            run(written[:-1], key, len(value))
        return result.end

    for prefix in (0, 1, 7, 32):
        for k in (0, 1, 15, 16, 17, 63):
            for n in (0, 1, 15, 16, 17, 257):
                key, value = rng.randbytes(k), rng.randbytes(n)
                end = prefix + 17 + k + n
                for limit in (prefix, end - 1, end, end + 1):
                    buf = (byte * (end + 16)).from_buffer_copy(rng.randbytes(end + 16))
                    write(buf, limit, prefix, 255, key, value, 2**64 - 1)
    for _ in range(64):
        buf = (byte * 1040).from_buffer_copy(rng.randbytes(1040))
        used = 0
        for _ in range(24):
            key, value = rng.randbytes(rng.randrange(25)), rng.randbytes(rng.randrange(90))
            used = write(buf, 1024, used, rng.randrange(256), key, value, rng.getrandbits(64))


if __name__ == "__main__":
    check(sys.argv[1])
    notes(sys.argv[1])
