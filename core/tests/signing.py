import hashlib
import hmac
import random
import subprocess

PRIME = 2**255 - 19
ORDER = 2**252 + 27742317777372353535851937790883648493
CURVE = -121665 * pow(121666, -1, PRIME) % PRIME
KEEP = 0xA5
OK, SHAPE, SPACE = 0, 1, 2

MACS = (
    (
        "0b" * 20,
        b"Hi There".hex(),
        "b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7",
    ),
    (
        b"Jefe".hex(),
        b"what do ya want for nothing?".hex(),
        "5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843",
    ),
    (
        "aa" * 131,
        b"Test Using Larger Than Block-Size Key - Hash Key First".hex(),
        "60e431591ee0b67f0d8a26aacbf5b77f8e0bc6213728c5140546040f0ee37f54",
    ),
)
EXPANDED = (
    (
        "077709362c2e32df0ddc3f0dc47bba6390b6c73bb50f9c3122ec844ad7c2b3e5",
        "f0f1f2f3f4f5f6f7f8f9",
        "3cb25f25faacd57a90434f64d0362f2a2d2d0a90cf1a5a4c5db02d56ecc4c5bf34007208d5b887185865",
    ),
    (
        "19ef24a32c717b167f33a91d6f648bdf96596776afdb6377ac434c1c293ccb04",
        "",
        "8da4e775a563c18f715f802a063c5a31b8a11f5c5ee1879ec3454e5f3c738d2d9d201395faa4b61a96c8",
    ),
)
SIGNED = (
    (
        "9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60",
        "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a",
        "",
        "e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e065224901555fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b",
    ),
    (
        "4ccd089b28ff96da9db6c346ec114e0f5b8a319f35aba624da8cf6ed4fb8a6fb",
        "3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c",
        "72",
        "92a009a9f0d4cab8720e820b5f642540a2b27b5416503f8fb3762223ebdb69da085ac1e43e15996e458f3613d0f11d8c387b2eaeb4302aeeb00d291612bb0c00",
    ),
    (
        "c5aa8df43f9f837bedb7442f31dcb7b166d38535076f094b85ce3a2e0b4458f7",
        "fc51cd8e6218a1a38da47ed00230f0580816ed13ba3303ac5deb911548908025",
        "af82",
        "6291d657deec24024827e69c3abe01a30ce548a284743a445e3680d7db5ac3ac18ff9b538d16f290ae67f760984dc6594a7c15e9716ed28dc027beceea1ec40a",
    ),
)


def add(p, q):
    a, b = (p[1] - p[0]) * (q[1] - q[0]), (p[1] + p[0]) * (q[1] + q[0])
    c, d = 2 * p[3] * q[3] * CURVE, 2 * p[2] * q[2]
    e, f, g, h = b - a, d - c, d + c, b + a
    return e * f % PRIME, g * h % PRIME, f * g % PRIME, e * h % PRIME


def base():
    y = 4 * pow(5, -1, PRIME) % PRIME
    square = (y * y - 1) * pow(CURVE * y * y + 1, -1, PRIME) % PRIME
    x = pow(square, (PRIME + 3) // 8, PRIME)
    if (x * x - square) % PRIME:
        x = x * pow(2, (PRIME - 1) // 4, PRIME) % PRIME
    if x & 1:
        x = PRIME - x
    return x, y, 1, x * y % PRIME


def times(k):
    out, point = (0, 1, 1, 0), base()
    while k:
        if k & 1:
            out = add(out, point)
        point, k = add(point, point), k >> 1
    z = pow(out[2], -1, PRIME)
    x, y = out[0] * z % PRIME, out[1] * z % PRIME
    return (y | (x & 1) << 255).to_bytes(32, "little")


def number(*parts):
    return int.from_bytes(hashlib.sha512(b"".join(parts)).digest(), "little")


def signed(seed, text):
    head = hashlib.sha512(seed).digest()
    key = int.from_bytes(head[:32], "little") & (1 << 254) - 8 | 1 << 254
    nonce = number(head[32:], text) % ORDER
    public, point = times(key), times(nonce)
    return public, point + (
        (nonce + number(point, public, text) * key) % ORDER
    ).to_bytes(32, "little")


def expanded(key, info, size):
    out, last, k = b"", b"", 1
    while len(out) < size:
        last = hmac.new(key, last + info + bytes([k]), "sha256").digest()
        out, k = out + last, k + 1
    return out[:size]


def kept(size):
    return bytes([KEEP]) * size


def cases():
    for key, text, tag in MACS:
        yield (
            "hmac_sha256",
            bytes.fromhex(key),
            bytes.fromhex(text),
            OK,
            bytes.fromhex(tag),
        )
    for key, info, out in EXPANDED:
        yield (
            "hkdf_expand",
            bytes.fromhex(key),
            bytes.fromhex(info),
            OK,
            bytes.fromhex(out),
        )
    for seed, public, text, out in SIGNED:
        seed, public, text, out = map(bytes.fromhex, (seed, public, text, out))
        assert signed(seed, text) == (public, out)
        yield "ed25519_public", seed, b"", OK, public
        yield "ed25519_sign", seed, text, OK, out
    draw = random.Random(2026)
    for n in (*range(300), 4096, 60000):
        text, key = draw.randbytes(n), draw.randbytes(draw.randrange(200))
        yield "sha512", text, b"", OK, hashlib.sha512(text).digest()
        yield "hmac_sha256", key, text, OK, hmac.new(key, text, "sha256").digest()
        key, info = draw.randbytes(32), draw.randbytes(draw.randrange(150))
        yield "hkdf_expand", key, info, OK, expanded(key, info, n % 200)
    yield "hkdf_expand", key, info, OK, expanded(key, info, 255 * 32)
    yield "hkdf_expand", key, info, 3, kept(255 * 32 + 1)
    seeds = [bytes([b]) * 32 for b in (0, 1, 127, 128, 255)]
    for n in range(300):
        seed, text = seeds.pop() if seeds else draw.randbytes(32), draw.randbytes(n)
        public, out = signed(seed, text)
        yield "ed25519_public", seed, b"", OK, public
        yield "ed25519_sign", seed, text, OK, out
    for size in (0, 31, 33):
        yield "ed25519_public", bytes(size), b"", SHAPE, kept(32)
        yield "ed25519_sign", bytes(size), text, SHAPE, kept(64)
        yield "hkdf_expand", bytes(size), text, SHAPE, kept(32)
    yield "sha512", text, b"", 1, kept(63)
    yield "hmac_sha256", key, text, SPACE, kept(31)
    yield "ed25519_public", seed, b"", SPACE, kept(31)
    yield "ed25519_sign", seed, text, SPACE, kept(63)


def compare(exe):
    rows = list(cases())
    lines = "".join(
        f"{n} {len(out)} {a.hex() or '-'} {b.hex() or '-'}\n"
        for n, a, b, _, out in rows
    )
    told = subprocess.run(
        [exe], input=lines, capture_output=True, text=True, check=True, timeout=300
    )
    answers = told.stdout.split("\n")[:-1]
    assert len(answers) == len(rows)
    for (name, a, b, code, out), answer in zip(rows, answers, strict=True):
        assert answer == f"{code} {out.hex()}", (name, a.hex(), b.hex(), answer)
    return len(rows)
