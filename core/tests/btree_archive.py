import argparse
import random
import struct
import subprocess
import tempfile
from pathlib import Path


def xxh32(data):
    mask = (1 << 32) - 1
    p1, p2, p3, p4, p5 = 2654435761, 2246822519, 3266489917, 668265263, 374761393

    def rotate(value, bits):
        value &= mask
        return ((value << bits) | (value >> (32 - bits))) & mask

    n = len(data)
    at, h = 0, p5
    if n >= 16:
        lanes = [p1 + p2, p2, 0, -p1]
        while at <= n - 16:
            for index, value in enumerate(struct.unpack_from("<IIII", data, at)):
                lanes[index] = rotate(lanes[index] + p2 * value, 13) * p1
            at += 16
        h = sum(rotate(v, b) for v, b in zip(lanes, (1, 7, 12, 18)))
    h += n
    while at <= n - 4:
        h = rotate(h + struct.unpack_from("<I", data, at)[0] * p3, 17) * p4
        at += 4
    for value in data[at:]:
        h = rotate(h + value * p5, 11) * p1
    h &= mask
    h = ((h ^ (h >> 15)) * p2) & mask
    h = ((h ^ (h >> 13)) * p3) & mask
    return struct.pack("<I", h ^ (h >> 16))


def archive(rows):
    head = struct.pack("<8sQ", b"PelTree1", len(rows))
    parts = [head]
    for key, value in rows:
        record = struct.pack("<II", len(key), len(value)) + key + value
        parts.extend((record, xxh32(record)))
    return b"".join([*parts, b"done", xxh32(head)])


def run(tool, file, *args, data=b"", code=0):
    result = subprocess.run([tool, file, *args], input=data, capture_output=True, timeout=60)
    assert result.returncode == code, (args, code, result.returncode, result.stderr)
    if code:
        assert result.stderr and not result.stdout, (args, result)
    else:
        assert not result.stderr, (args, result.stderr)
    return result.stdout


def check(tool, file, data):
    assert run(tool, file, "check") == b""
    assert run(tool, file, "dump") == data


def invalid_orders(image):
    record = max((0, 4096), key=lambda at: struct.unpack_from("<Q", image, at + 16)[0])
    page = 4096 * struct.unpack_from("<Q", image, record + 32)[0]
    assert struct.unpack_from("<BBH", image, page + 12) == (1, 0, 2)
    a, b = page + 32, page + 40
    length, first, head = struct.unpack_from("<HHI", image, a)
    other, second = struct.unpack_from("<HH", image, b)
    assert length == other == 1
    swapped = bytearray(image)
    swapped[a:b], swapped[b:b + 8] = image[b:b + 8], image[a:b]
    duplicate = bytearray(image)
    duplicate[page + second + 2] = image[page + first + 2]
    struct.pack_into("<I", duplicate, b + 4, head)
    for damaged in (swapped, duplicate):
        damaged[page:page + 4] = xxh32(damaged[page + 4:page + 4096])
        yield damaged


def refused_dumps(tool, file):
    run(tool, file, "restore", data=archive([(b"a", b"1"), (b"b", b"2")]))
    for damaged in invalid_orders(file.read_bytes()):
        file.write_bytes(damaged)
        run(tool, file, "check", code=2)
        run(tool, file, "dump", code=2)
        assert file.read_bytes() == damaged


def refused(tool, root):
    small = archive([(b"", b"first"), (b"x", b"\x00")])
    file = root / "empty"
    empty = archive([])
    run(tool, file, "restore", data=empty)
    check(tool, file, empty)
    wrong = [
        small + b"x",
        small + small,
        archive([(b"x", b"a"), (b"x", b"b")]),
        archive([(b"zz", b""), (b"z", b"")]),
        archive([(b"k" * 513, b"")]),
        small[:16] + struct.pack("<II", 1, 2**32 - 1),
    ]
    wrong += [small[:at] for at in range(len(small))]
    for at in range(len(small)):
        altered = bytearray(small)
        altered[at] ^= 1
        wrong.append(altered)
    attempts = 0
    for data in wrong:
        run(tool, file, "restore", data=data, code=2)
        check(tool, file, empty)
        attempts += 1
    run(tool, file, "restore", data=small)
    run(tool, file, "restore", data=empty, code=2)
    run(tool, file, "restore", data=small, code=2)
    run(tool, file, "dump", "path", code=2)
    run(tool, file, "restore", "path", code=2)
    check(tool, file, small)
    return attempts


def data_set(rng):
    rows = {b"": b"", b"\x00": b"\xff\t\n", b"\xff" * 512: b"x" * 1001}
    for size in [999, 1000, 1001, 4096, 65537, 300000]:
        rows[b"format" + struct.pack(">I", size)] = rng.randbytes(size)
    while len(rows) < 2048:
        rows[rng.randbytes(rng.randrange(1, 80))] = rng.randbytes(rng.randrange(320))
    return sorted(rows.items())


def interrupted(tool, file, data):
    empty = archive([])
    run(tool, file, "restore", data=empty)
    for end in [len(data) // 2, len(data) - 1, len(data)]:
        with subprocess.Popen([tool, file, "restore"], stdin=subprocess.PIPE) as child:
            try:
                child.stdin.write(data[:end])
                child.stdin.flush()
                assert child.poll() is None
            finally:
                child.kill()
                child.wait(timeout=10)
        check(tool, file, empty)
    run(tool, file, "restore", data=data)
    check(tool, file, data)


def command(*parts):
    fields = [b"*%d\r\n" % len(parts)]
    for arg in parts:
        fields.extend((b"$%d\r\n" % len(arg), arg, b"\r\n"))
    return b"".join(fields)


def batches(tool, file, rng):
    first = command(b"MULTI")
    last = command(b"exec")
    put = command(b"SET", b"first", b"after")
    remove = command(b"dEl", b"keep")
    before = {b"first": b"before", b"keep": b"\0\r\n"}
    saved = archive(sorted(before.items()))
    run(tool, file, "restore", data=saved)
    run(tool, file, "batch", data=first + last)
    check(tool, file, saved)
    prefix = first + put + remove
    wrong = [
        put + last, prefix + last + b"x", prefix + last * 2, prefix + first + last,
        prefix + command(b"GET", b"first") + last, prefix + command(b"SET", b"key") + last,
        prefix + command(b"DEL", b"extra", b"key") + last, prefix + b"EXEC\r\n",
        prefix + command(b"SET", b"k" * 513, b"x") + last, prefix + b"*-1\r\n" + last,
        prefix + b"*1\r\n$4\r\nEXEC\n", prefix + b"*3\r\n$3\r\nSET\r\n$1\r\nx\r\n$9999999999\r\n",
    ]
    wrong.extend(prefix + last[:n] for n in range(len(last)))
    for bad in wrong:
        run(tool, file, "batch", data=bad, code=2)
        check(tool, file, saved)
    model = {b"first": b"after"}
    operations = [prefix, remove]
    keys = [b"", b"\x00\n\r\t", b"\xff" * 512] + [rng.randbytes(12) for _ in range(192)]
    for key in keys:
        value = rng.randbytes(11)
        operations.append(command(b"SET", key, value))
        model[key] = value
    for _ in range(1024):
        key = rng.choice(keys[3:])
        if rng.randrange(4) == 0:
            operations.append(command(b"DEL", key))
            model.pop(key, None)
        else:
            value = rng.randbytes(rng.choice((0, 17, 1024, 5009)))
            operations.append(command(b"set", key, value))
            model[key] = value
    operations.append(command(b"set", b"large", rng.randbytes(300000)))
    operations.append(command(b"del", b"large"))
    data = b"".join(operations) + last
    for stop in (len(data) // 2, len(data) - 1, len(data)):
        with subprocess.Popen([tool, file, "batch"], stdin=subprocess.PIPE) as child:
            try:
                child.stdin.write(data[:stop])
                child.stdin.flush()
                assert child.poll() is None
            finally:
                child.kill()
                child.wait(timeout=10)
        check(tool, file, saved)
    with subprocess.Popen([tool, file, "batch"], stdin=subprocess.PIPE, stdout=subprocess.PIPE) as child:
        for at in range(0, len(data), 257):
            child.stdin.write(data[at : at + 257])
        output, _ = child.communicate(timeout=60)
        assert child.returncode == 0 and not output
    check(tool, file, archive(sorted(model.items())))
    assert len(operations) >= 1200 and len(wrong) >= 24
    print(f"{len(operations)} batch groups, {len(wrong)} refused, 3 interrupted, {len(model)} keys")


def main(tool, folder):
    assert xxh32(b"") == bytes.fromhex("055dcc02")
    rng = random.Random(10584)
    batches(tool, folder / "batch", random.Random(3452))
    refused_dumps(tool, folder / "out of order")
    refused_count = refused(tool, folder)
    rows = data_set(rng)
    data = archive(rows)
    interrupted(tool, folder / "interrupted", data)
    first, second = folder / "one", folder / "another file"
    run(tool, first, "restore", data=data)
    check(tool, first, data)
    run(tool, first, "put", "colour", "blue")
    run(tool, first, "put", "obsolete", "gone")
    run(tool, first, "del", "obsolete")
    expected = archive(sorted([*rows, (b"colour", b"blue")]))
    check(tool, first, expected)
    run(tool, second, "restore", data=run(tool, first, "dump"))
    check(tool, second, expected)
    assert run(tool, second, "get", "colour") == b"blue\n"
    assert refused_count >= 110 and len(rows) >= 2048
    print(f"{len(rows)} binary entries, {refused_count} rejected archives, 3 interrupted restores")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("tool")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        main(args.tool, Path(directory))
