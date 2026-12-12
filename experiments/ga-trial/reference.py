import itertools
import random
import re

NAMES = ("checksum", "decimal", "header", "hex", "keyfold", "mask", "packet", "pad", "rotate", "stripcr")
CAPACITY = 1 << 20


def oracle(name, data):
    if name == "checksum":
        return bytes([sum(data) % 256])
    if name == "decimal":
        return bytes(c - 48 for c in itertools.takewhile(lambda c: 48 <= c <= 57, data))
    if name == "header":
        return data[:4][::-1] + data[4:] if len(data) >= 4 else b""
    if name == "hex":
        return data.hex().encode("ascii") if len(data) * 2 <= CAPACITY else b""
    if name == "keyfold":
        return data.partition(b"=")[0].lower()
    if name == "mask":
        return b"*" * max(0, len(data) - 4) + data[-4:]
    if name == "packet":
        return data[1:] if data and data[0] == len(data) - 1 else b""
    if name == "pad":
        return data.ljust(16, b"\0") if len(data) <= 16 else b""
    if name == "rotate":
        return data[1:] + data[:1]
    if name == "stripcr":
        return data.removesuffix(b"\r")
    raise ValueError(name)


def vectors(name):
    rng = random.Random(0x2FA3967)
    values = [b"", *[bytes([b]) for b in range(256)]]
    values.extend([b"a=", b"=a", b"KEY=a=b", b"@AZ[=", b"Name=\xff", b"ABC\0aZ",
                   b"09", b"00123-Z", b"/009", b"9876543210", b"1234:", b"\r\n", b"\r\r", b"x\r",
                   b"a\rb", b"\x01a", b"\x01ab", b"\x02ab", b"\xff" + bytes(range(255)), bytes(range(256))])
    for size in (2, 3, 4, 5, 7, 8, 15, 16, 17, 31, 32, 63, 127, 254, 255, 256, 257, 1024, 4096):
        blob = rng.randbytes(size)
        values.extend((blob, blob[::-1], b"7" * size, blob[:-1] + b"\r"))
    values.extend([b"!" * (CAPACITY - 1), b"8" * (CAPACITY - 1)])
    if name == "hex":
        values.extend([b"\xab" * (CAPACITY // 2), b"\x1f" * (CAPACITY // 2 + 1)])
    if name == "packet":
        values.extend(bytes([n]) + rng.randbytes(n) for n in range(256))
    if name == "decimal":
        values.extend(re.sub(b"\\D", b"x", rng.randbytes(n)) for n in (8, 16, 64))
    for data in dict.fromkeys(values):
        yield data, oracle(name, data)
