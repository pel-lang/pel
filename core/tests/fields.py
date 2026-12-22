import struct
import subprocess


def exercise(test, exe, cases):
    vectors = [
        b"",
        b"0" * 4096,
        b"0" * 4095 + b"1",
        b"9" * 4096,
        b"\0" * 4092 + b"\xff" * 4,
        b"1\x002",
        b"+1",
        b"-1",
        b" 0",
    ]
    for i in range(256):
        byte = bytes([i])
        vectors.extend((byte, b"123" + byte, byte + b"\xff" * 4))
    for i in range(-100, 101):
        text = str((1 << 63) + i).encode()
        vectors.extend((text, b"0000" + text, ((1 << 32) + i).to_bytes(5, "big")))
    data = b"".join(struct.pack("<H", len(s)) + s for s in vectors)
    answers = subprocess.check_output([exe], input=data)
    for s, pair in zip(vectors, struct.iter_unpack("<QQ", answers), strict=True):
        index = int(s) if s.isdigit() else 1 << 63
        value = int.from_bytes(s, "big")
        test.assertEqual(pair, (min(index, 1 << 63), min(value, 1 << 32)), s[:30])
    summaries = subprocess.check_output([exe, *cases]).splitlines()
    for path, observed in zip(cases, summaries, strict=True):
        rows = path.read_bytes().splitlines()
        indices = [
            int(x)
            for row in rows
            for x in row.split()
            if x.isdigit() and int(x) < 1 << 63
        ]
        expected = (
            len(rows),
            sum(len(row.split()) for row in rows),
            sum(row.split()[:1] == [b"begin"] for row in rows),
            len(indices),
            sum(indices) % (1 << 64),
        )
        test.assertEqual(tuple(map(int, observed.split())), expected)
