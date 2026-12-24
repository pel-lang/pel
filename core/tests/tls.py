import contextlib
import hashlib
import hmac
import json
import os
import random
import shutil
import socket
import ssl
import struct
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
import signing

HERE = Path(__file__).parent
NEED, GO, SEND, OPEN, DATA, END, FAIL, SPACE, WRONG = range(9)
STATE, OUT = 8896, 16640
CHANGE, ALERT, SHAKE, DATA_RECORD = 20, 21, 22, 23
UNEXPECTED, BAD_RECORD, OVERFLOW, HANDSHAKE, ILLEGAL = 10, 20, 22, 40, 47
DECODE, DECRYPT, VERSION, MISSING = 50, 51, 70, 109
RETRIED = hashlib.sha256(b"HelloRetryRequest").digest()
PRIME = 2**255 - 19


def quarter(x, a, b, c, d):
    for p, q, r, n in ((a, b, d, 16), (c, d, b, 12), (a, b, d, 8), (c, d, b, 7)):
        x[p] = x[p] + x[q] & 0xFFFFFFFF
        y = x[r] ^ x[p]
        x[r] = (y << n | y >> 32 - n) & 0xFFFFFFFF


def block(key, count, nonce):
    first = struct.unpack(
        "<16I", b"expand 32-byte k" + key + struct.pack("<I", count) + nonce
    )
    x = list(first)
    for _ in range(10):
        for i in range(4):
            quarter(x, i, 4 + i, 8 + i, 12 + i)
        for i in range(4):
            quarter(x, i, 4 + (i + 1) % 4, 8 + (i + 2) % 4, 12 + (i + 3) % 4)
    return struct.pack(
        "<16I", *(a + b & 0xFFFFFFFF for a, b in zip(x, first, strict=True))
    )


def stream(key, nonce, text):
    pad = b"".join(block(key, 1 + i, nonce) for i in range((len(text) + 63) // 64))
    n = len(text)
    return (
        int.from_bytes(text, "little") ^ int.from_bytes(pad[:n], "little")
    ).to_bytes(n, "little")


def mark(key, nonce, extra, sealed):
    one = block(key, 0, nonce)
    r = int.from_bytes(one[:16], "little") & 0x0FFFFFFC0FFFFFFC0FFFFFFC0FFFFFFF
    text = b"".join(x + bytes(-len(x) % 16) for x in (extra, sealed))
    text, h = text + struct.pack("<QQ", len(extra), len(sealed)), 0
    for i in range(0, len(text), 16):
        h = (
            (h + int.from_bytes(text[i : i + 16] + b"\x01", "little"))
            * r
            % (2**130 - 5)
        )
    return ((h + int.from_bytes(one[16:32], "little")) % 2**128).to_bytes(16, "little")


def x25519(secret, point):
    k = int.from_bytes(secret, "little") & (1 << 255) - 8 | 1 << 254
    u = int.from_bytes(point, "little") % 2**255 % PRIME
    a, b, c, d = 1, 0, u, 1
    for i in reversed(range(255)):
        if k >> i & 1:
            a, b, c, d = c, d, a, b
        e, f, g, h = a + b, a - b, c + d, c - d
        m, n = h * e, g * f
        s, t = e * e, f * f
        w = s - t
        c, d = (m + n) ** 2 % PRIME, u * (m - n) ** 2 % PRIME
        a, b = s * t % PRIME, w * (s + 121665 * w) % PRIME
        if k >> i & 1:
            a, b, c, d = c, d, a, b
    return (a * pow(b, -1, PRIME) % PRIME).to_bytes(32, "little")


def mac(key, text):
    return hmac.new(key, text, "sha256").digest()


def label(secret, name, context=b"", size=32):
    name = b"tls13 " + name
    info = struct.pack(">HB", size, len(name)) + name + bytes([len(context)]) + context
    return mac(secret, info + b"\x01")[:size]


def secrets(shared, first, all_of_it):
    empty = hashlib.sha256().digest()
    early = mac(bytes(32), bytes(32))
    shake = mac(label(early, b"derived", empty), shared)
    main = mac(label(shake, b"derived", empty), bytes(32))
    a, b = (hashlib.sha256(x).digest() for x in (first, all_of_it))
    return (
        label(shake, b"c hs traffic", a),
        label(shake, b"s hs traffic", a),
        label(main, b"c ap traffic", b),
        label(main, b"s ap traffic", b),
    )


class Side:
    def __init__(self, secret):
        self.secret, self.count = secret, 0
        self.key, self.iv = label(secret, b"key"), label(secret, b"iv", size=12)

    def nonce(self):
        self.count += 1
        return (int.from_bytes(self.iv, "big") ^ self.count - 1).to_bytes(12, "big")

    def seal(self, kind, text, pad=0):
        text = text + bytes([kind]) + bytes(pad)
        head, nonce = struct.pack(">BHH", 23, 771, len(text) + 16), self.nonce()
        sealed = stream(self.key, nonce, text)
        return head + sealed + mark(self.key, nonce, head, sealed)

    def open(self, record):
        nonce, sealed = self.nonce(), record[5:-16]
        if mark(self.key, nonce, record[:5], sealed) != record[-16:]:
            return None
        text = stream(self.key, nonce, sealed).rstrip(b"\x00")
        return text[-1], text[:-1]

    def next(self):
        return Side(label(self.secret, b"traffic upd"))


def record(kind, text, version=771):
    return struct.pack(">BHH", kind, version, len(text)) + text


def message(kind, text):
    return bytes([kind]) + len(text).to_bytes(3, "big") + text


def sized(text, size=2):
    return len(text).to_bytes(size, "big") + text


def words(*values):
    return b"".join(v.to_bytes(2, "big") for v in values)


def split(data):
    out = []
    while data:
        n = 5 + int.from_bytes(data[3:5], "big")
        out.append(data[:n])
        data = data[n:]
    return out


class Client:
    def __init__(self, draw, session=32, share=True):
        self.private, self.random = draw.randbytes(32), draw.randbytes(32)
        self.public = x25519(self.private, (9).to_bytes(32, "little"))
        self.session = draw.randbytes(session)
        self.extensions = {
            0: sized(b"\x00" + sized(b"localhost")),
            10: sized(words(0x1A1A, 4588, 29, 23)),
            13: sized(words(0x0403, 0x0807, 0x0804)),
            16: sized(sized(b"h2", 1)),
            43: sized(words(0x2A2A, 772, 771), 1),
            45: sized(b"\x01", 1),
            51: self.share(True),
        }
        if not share:
            self.extensions[51] = self.share(False)
        self.suites, self.plain = words(0x3A3A, 0x1301, 0x1303), b"\x01\x00"
        self.version, self.order, self.heard = 771, None, b""

    def share(self, real):
        entries = words(0x1A1A) + sized(b"\x00")
        return sized(entries + (words(29) + sized(self.public) if real else b""))

    def hello(self, tail=None):
        kinds = self.order or list(self.extensions)
        rest = b"".join(words(k) + sized(self.extensions[k]) for k in kinds)
        rest = sized(rest) if tail is None else tail
        head = words(self.version) + self.random + sized(self.session, 1)
        return message(1, head + sized(self.suites) + self.plain + rest)

    def reply(self, record_, sent):
        body = record_[5:]
        assert record_[:3] == b"\x16\x03\x03" and body[0] == 2
        assert (
            body[4:6] == b"\x03\x03"
            and int.from_bytes(body[1:4], "big") == len(body) - 4
        )
        n = body[38]
        assert body[39 : 39 + n] == self.session
        assert body[39 + n : 42 + n] == b"\x13\x03\x00"
        rest = body[42 + n :]
        assert int.from_bytes(rest[:2], "big") == len(rest) - 2
        found, rest = {}, rest[2:]
        while rest:
            size = int.from_bytes(rest[2:4], "big")
            found[int.from_bytes(rest[:2], "big")] = rest[4 : 4 + size]
            rest = rest[4 + size :]
        assert set(found) == {43, 51} and found[43] == words(772)
        self.heard += sent + body
        if body[6:38] == RETRIED:
            assert found[51] == words(29)
            self.heard = message(254, hashlib.sha256(sent).digest()) + body
            return True
        assert found[51][:4] == words(29, 32)
        self.server_random, self.server_share = body[6:38], found[51][4:]
        return False

    def finish(self, rest, seed, chain):
        if self.session and rest[0][0] == CHANGE:
            assert rest.pop(0) == record(CHANGE, b"\x01")
        shared = x25519(self.private, self.server_share)
        inside, outside = (Side(s) for s in secrets(shared, self.heard, b"")[:2])
        (one,) = rest
        opened = outside.open(one)
        if opened is None:
            return False
        kind, text = opened
        assert kind == SHAKE
        first, self.first = self.heard, self.heard
        parts = []
        while text:
            n = 4 + int.from_bytes(text[1:4], "big")
            parts.append(text[:n])
            text = text[n:]
        assert [p[0] for p in parts] == [8, 11, 15, 20]
        assert parts[0] == message(8, b"\x00\x00")
        assert parts[1] == message(
            11, b"\x00" + sized(b"".join(sized(c, 3) + b"\x00\x00" for c in chain), 3)
        )
        self.heard += parts[0] + parts[1]
        told = (
            b" " * 64
            + b"TLS 1.3, server CertificateVerify\x00"
            + hashlib.sha256(self.heard).digest()
        )
        assert parts[2] == message(
            15, b"\x08\x07" + sized(signing.signed(seed, told)[1])
        )
        self.heard += parts[2]
        proof = mac(
            label(outside.secret, b"finished"), hashlib.sha256(self.heard).digest()
        )
        assert parts[3] == message(20, proof)
        self.heard += parts[3]
        self.inside = inside
        last = mac(
            label(inside.secret, b"finished"), hashlib.sha256(self.heard).digest()
        )
        self.finished = message(20, last)
        self.next, self.outside = (
            Side(s) for s in secrets(shared, first, self.heard)[2:]
        )
        return True


class Server:
    def __init__(self, exe, identity):
        self.run = subprocess.Popen(
            [exe], stdin=subprocess.PIPE, stdout=subprocess.PIPE
        )
        self.call("i", identity)

    def call(self, op, data=b"", slot=0, size=OUT):
        self.run.stdin.write(
            struct.pack("<BBII", ord(op), slot, size, len(data)) + data
        )
        self.run.stdin.flush()
        head = self.run.stdout.read(48)
        assert len(head) == 48, (op, data.hex(), self.run.wait())
        told, used, made, self.sent, self.got, self.held = struct.unpack("<6Q", head)
        return told, used, self.run.stdout.read(made)

    def begin(self, fresh):
        assert self.call("o", fresh)[0] == GO

    def refused(self, op, data, alert, outside=None):
        told, _, out = self.call(op, data)
        assert (told, self.sent, self.held) == (FAIL, alert, 0), (
            told,
            self.sent,
            alert,
            data.hex(),
        )
        if outside is None:
            assert out == record(ALERT, bytes([2, alert])), out
        else:
            assert outside.open(out) == (ALERT, bytes([2, alert]))
        for op in "arw":
            assert self.call(op, data)[0] == WRONG
        assert self.call("e")[0] == END

    def close(self):
        self.run.stdin.close()
        assert self.run.wait() == 0
        self.run.stdout.close()


class Suite:
    def __init__(self, exe, seed, chain):
        self.exe, self.seed, self.chain = exe, seed, chain
        self.identity = seed + b"".join(sized(c, 3) for c in chain)
        self.draw = random.Random(8446)
        self.server = Server(exe, self.identity)

    def shaken(self, client, pieces=None, slot=0):
        server = self.server
        server.begin(self.draw.randbytes(64))
        hello = client.hello()
        cut = pieces or [hello]
        for piece in cut[:-1]:
            told, used, out = server.call("a", record(SHAKE, piece))
            assert (told, used, out) == (GO, 5 + len(piece), b"")
        told, used, out = server.call("a", record(SHAKE, cut[-1], 769))
        assert (told, used) == (SEND, 5 + len(cut[-1])), (told, server.sent)
        if client.reply(split(out)[0], hello):
            assert split(out)[1:] == (
                [record(CHANGE, b"\x01")] if client.session else []
            )
            client.extensions[51] = client.share(True)
            hello = client.hello()
            told, used, out = server.call("a", record(SHAKE, hello))
            assert told == SEND
            assert not client.reply(split(out)[0], hello)
            assert len(split(out)) == 2
        assert client.finish(split(out)[1:], self.seed, self.chain)
        assert server.held == 0b0011111100
        server.call("s", slot=slot)
        return client

    def opened(self, **options):
        client = self.shaken(Client(self.draw, **options))
        if self.draw.random() < 0.5:
            assert self.server.call("a", record(CHANGE, b"\x01"))[::2] == (GO, b"")
        told, _, out = self.server.call("a", client.inside.seal(SHAKE, client.finished))
        assert (told, out, self.server.held) == (OPEN, b"", 0b0011101100)
        client.inside = client.next
        self.server.call("s")
        return client

    def exchange(self, client, sizes=(1, 100, 9000)):
        for n in sizes:
            text = self.draw.randbytes(n)
            told, _, out = self.server.call(
                "r", client.inside.seal(DATA_RECORD, text, n % 7)
            )
            assert (told, out) == (DATA, text)
            told, used, out = self.server.call("w", text)
            assert (told, used) == (SEND, n)
            back = [client.outside.open(r) for r in split(out)]
            assert b"".join(t for _, t in back) == text and {k for k, _ in back} == {
                DATA_RECORD
            }

    def handshakes(self):
        for session in (0, 1, 32):
            for share in (True, False):
                self.exchange(self.opened(session=session, share=share))
        for size in (1, 2, 7, 100):
            client = Client(self.draw)
            hello = client.hello()
            self.shaken(
                client, [hello[i : i + size] for i in range(0, len(hello), size)]
            )
        client = Client(self.draw)
        big = (
            words(4588)
            + sized(self.draw.randbytes(1216))
            + words(29)
            + sized(client.public)
        )
        client.extensions[51] = sized(big)
        self.shaken(client, [client.hello()])
        client = Client(self.draw)
        client.extensions[21] = bytes(8188 - len(client.hello()))
        assert len(client.hello()) == 8192
        self.shaken(client)
        client.extensions[21] += b"\x00"
        self.server.begin(self.draw.randbytes(64))
        self.server.refused("a", record(SHAKE, client.hello()), ILLEGAL)

    def fresh(self):
        seen = set()
        for i in range(8):
            client = Client(self.draw)
            fresh = self.draw.randbytes(64)
            for _ in range(2):
                self.server.begin(fresh)
                _, _, out = self.server.call("a", record(SHAKE, client.hello()))
                client.reply(split(out)[0], client.hello())
                assert client.server_random == fresh[:32]
                assert client.server_share == x25519(
                    fresh[32:], (9).to_bytes(32, "little")
                )
                seen |= {client.server_random, client.server_share}
            assert len(seen) == 2 * i + 2
        assert self.server.call("o", bytes(64))[0] == WRONG
        assert self.server.call("o", bytes(32) + fresh[32:])[0] == WRONG
        assert self.server.call("o", fresh[:63])[0] == WRONG

    def greetings(self):
        def told(alert, change, after=False):
            client = Client(self.draw)
            tail = change(client) if change else None
            self.server.begin(self.draw.randbytes(64))
            hello = client.hello(tail if isinstance(tail, bytes) else None)
            self.server.refused("a", record(SHAKE, hello), alert)

        def put(kind, value):
            return lambda c: c.extensions.update({kind: value})

        def drop(kind):
            return lambda c: c.extensions.pop(kind) and None

        def twice(kind):
            return lambda c: setattr(c, "order", [*c.extensions, kind])

        def attribute(name, value):
            return lambda c: setattr(c, name, value)

        def early(c):
            c.extensions = {41: b"\x00" * 40, **c.extensions}

        def lonely(c):
            c.extensions.pop(45)
            c.extensions[41] = b"\x00" * 40

        def doubled(c):
            c.extensions[51] = sized(2 * (words(29) + sized(c.public)))

        for alert, change in (
            (VERSION, drop(43)),
            (VERSION, put(43, sized(words(771, 770), 1))),
            (VERSION, lambda c: b""),
            (VERSION, attribute("version", 768)),
            (DECODE, put(43, b"")),
            (DECODE, put(43, sized(b"\x03\x04\x03", 1))),
            (DECODE, put(43, sized(words(772), 1) + b"\x00")),
            (MISSING, drop(10)),
            (MISSING, drop(13)),
            (MISSING, drop(51)),
            (MISSING, lonely),
            (HANDSHAKE, put(13, sized(words(0x0403, 0x0804)))),
            (HANDSHAKE, attribute("suites", words(0x1301, 0x1302))),
            (ILLEGAL, attribute("plain", b"\x02\x01\x00")),
            (ILLEGAL, attribute("plain", b"\x01\x01")),
            (DECODE, attribute("plain", b"\x00")),
            (DECODE, attribute("suites", b"")),
            (DECODE, attribute("suites", b"\x13\x03\x00")),
            (DECODE, attribute("session", bytes(33))),
            (ILLEGAL, twice(10)),
            (ILLEGAL, twice(0)),
            (ILLEGAL, twice(51)),
            (ILLEGAL, early),
            (ILLEGAL, doubled),
            (ILLEGAL, put(10, sized(words(23, 24)))),
            (ILLEGAL, put(51, sized(words(29) + sized(bytes(31))))),
            (ILLEGAL, put(51, sized(words(29) + sized(bytes(32))))),
            (ILLEGAL, put(51, sized(words(29) + sized((1).to_bytes(32, "little"))))),
            (DECODE, put(51, sized(words(29) + sized(b"")))),
            (DECODE, put(51, b"\x00")),
            (DECODE, put(51, sized(words(29, 32)))),
            (DECODE, put(51, sized(words(29, 32) + bytes(31)))),
            (DECODE, put(51, sized(words(23, 33) + bytes(32)))),
            (DECODE, put(10, sized(b""))),
            (DECODE, put(10, sized(b"\x00\x1d\x00"))),
            (DECODE, put(13, b"\x00")),
            (DECODE, put(45, b"\x00")),
            (DECODE, lambda c: b"\x00"),
            (DECODE, lambda c: b"\x00\x01"),
            (DECODE, lambda c: b"\x00\x02\x00\x00"),
        ):
            told(alert, change)
        client = Client(self.draw)
        client.extensions[10] = sized(words(23))
        client.extensions[51] = sized(words(23) + sized(b"\x04" + bytes(64)))
        self.server.begin(self.draw.randbytes(64))
        self.server.refused("a", record(SHAKE, client.hello()), HANDSHAKE)
        client = Client(self.draw, share=False)
        self.server.begin(self.draw.randbytes(64))
        assert self.server.call("a", record(SHAKE, client.hello()))[0] == SEND
        self.server.refused("a", record(SHAKE, client.hello()), ILLEGAL)
        hello = client.hello()
        for data, alert in (
            (b"GET / HTTP/1.1\r\n\r\n", UNEXPECTED),
            (record(CHANGE, b"\x01"), UNEXPECTED),
            (record(DATA_RECORD, bytes(40)), UNEXPECTED),
            (record(SHAKE, b""), UNEXPECTED),
            (record(SHAKE, message(2, b"")), UNEXPECTED),
            (record(SHAKE, hello + b"\x01"), UNEXPECTED),
            (record(ALERT, b""), UNEXPECTED),
            (record(ALERT, b"\x02"), DECODE),
            (struct.pack(">BHH", SHAKE, 771, 16385), OVERFLOW),
            (record(SHAKE, b"\x01\xff\xff\xff"), ILLEGAL),
        ):
            self.server.begin(self.draw.randbytes(64))
            self.server.refused("a", data, alert)
        for between in (
            record(CHANGE, b"\x01"),
            record(ALERT, b"\x01\x00"),
            record(DATA_RECORD, bytes(40)),
        ):
            self.server.begin(self.draw.randbytes(64))
            assert self.server.call("a", record(SHAKE, hello[:50]))[0] == GO
            self.server.refused("a", between, UNEXPECTED)
        for code, event in ((0, END), (40, FAIL)):
            self.server.begin(self.draw.randbytes(64))
            assert self.server.call("a", record(ALERT, bytes([2, code]))) == (
                event,
                7,
                b"",
            )
            assert (self.server.got, self.server.held) == (code, 0)

    def cuts(self):
        client = Client(self.draw)
        hello, fresh = client.hello(), self.draw.randbytes(64)
        whole = record(SHAKE, hello)
        self.server.begin(fresh)
        self.server.call("s", slot=1)
        for n in range(len(whole)):
            assert self.server.call("a", whole[:n]) == (NEED, 0, b"")
        assert self.server.call("a", whole + b"\x17")[:2] == (SEND, len(whole))
        for n in range(len(hello) - 4):
            self.server.call("l", slot=1)
            _, _, out = self.server.call(
                "a", record(SHAKE, message(1, hello[4 : 4 + n]))
            )
            assert self.server.sent in (DECODE, VERSION) and out, n
        for at in range(len(whole)):
            for by in (1, 128, 255):
                self.server.call("l", slot=1)
                other = bytearray(whole)
                other[at] ^= by
                told, _, out = self.server.call("a", bytes(other))
                if told in (NEED, GO):
                    assert at in (3, 4, 6, 7, 8)
                    continue
                if told == FAIL:
                    assert out == record(ALERT, bytes([2, self.server.sent]))
                    continue
                assert told == SEND
                view = Client(self.draw)
                view.__dict__.update(client.__dict__)
                if at in (1, 2):
                    view.heard = b""
                    view.reply(split(out)[0], hello)
                    assert view.finish(split(out)[1:], self.seed, self.chain)
                    continue
                if 44 <= at < 76:
                    view.session = bytes(other[44:76])
                view.heard = b""
                if view.reply(split(out)[0], hello):
                    continue
                assert not view.finish(split(out)[1:], self.seed, self.chain)

    def proofs(self):
        client = self.shaken(Client(self.draw))
        secret = client.inside.secret
        good = Side(secret).seal(SHAKE, client.finished)
        for n in range(len(good)):
            assert self.server.call("a", good[:n]) == (NEED, 0, b"")

        def alerts():
            return Side(client.outside.secret)

        for at in range(len(good)):
            for by in (1, 128):
                self.server.call("l")
                other = bytearray(good)
                other[at] ^= by
                if at in (3, 4) and int.from_bytes(other[3:5], "big") > len(good) - 5:
                    if int.from_bytes(other[3:5], "big") <= 16640:
                        assert self.server.call("a", bytes(other))[0] == NEED
                        continue
                want = BAD_RECORD if at else UNEXPECTED
                if at == 3 and by == 128:
                    want = OVERFLOW
                self.server.refused("a", bytes(other), want, alerts())
        for at in range(36):
            self.server.call("l")
            other = bytearray(client.finished)
            other[at] ^= 1
            want = UNEXPECTED if at == 0 else DECODE if at < 4 else DECRYPT
            self.server.refused(
                "a", Side(secret).seal(SHAKE, bytes(other)), want, alerts()
            )
        for kind, text, want in (
            (DATA_RECORD, b"early", UNEXPECTED),
            (DATA_RECORD, b"", UNEXPECTED),
            (SHAKE, b"", UNEXPECTED),
            (SHAKE, client.finished + b"\x14", UNEXPECTED),
            (SHAKE, message(11, b"\x00\x00\x00\x00"), UNEXPECTED),
            (ALERT, b"", UNEXPECTED),
            (ALERT, b"\x01", DECODE),
            (CHANGE, b"\x01", UNEXPECTED),
            (0, b"", UNEXPECTED),
        ):
            self.server.call("l")
            self.server.refused("a", Side(secret).seal(kind, text), want, alerts())
        for plain in (
            record(SHAKE, client.finished),
            record(CHANGE, b"\x02"),
            record(CHANGE, b"\x01\x01"),
        ):
            self.server.call("l")
            self.server.refused("a", plain, UNEXPECTED, alerts())
        self.server.call("l")
        for op in "rw":
            assert self.server.call(op, good) == (WRONG, 0, b"")
        side = Side(secret)
        for piece in (client.finished[:1], client.finished[1:20]):
            assert self.server.call("a", side.seal(SHAKE, piece))[::2] == (GO, b"")
            assert self.server.call("w", b"text")[0] == WRONG
        assert self.server.call("a", side.seal(SHAKE, client.finished[20:]))[0] == OPEN
        self.server.call("l")
        assert self.server.call("a", record(ALERT, b"\x02\x30"))[0] == FAIL
        assert (self.server.got, self.server.held) == (48, 0)
        self.server.call("l")
        told, _, out = self.server.call("e")
        assert (told, self.server.held) == (SEND, 0) and alerts().open(out) == (
            ALERT,
            b"\x01\x00",
        )

    def records(self):
        client = self.opened()
        secret, back = client.inside.secret, client.outside.secret
        text = b"a short text"
        good = Side(secret).seal(DATA_RECORD, text)
        for n in range(len(good)):
            assert self.server.call("r", good[:n]) == (NEED, 0, b"")
        for size in (0, 100, OUT - 1):
            assert self.server.call("r", good, size=size) == (SPACE, 0, b"")
        assert self.server.call("r", good) == (DATA, len(good), text)
        self.server.refused("r", good, BAD_RECORD, Side(back))
        for at in range(5, len(good)):
            self.server.call("l")
            other = bytearray(good)
            other[at] ^= 1 << at % 8
            self.server.refused("r", bytes(other), BAD_RECORD, Side(back))
        full = bytes(range(256)) * 64
        for kind, body, pad, want in (
            (DATA_RECORD, full + b"\x00", 0, OVERFLOW),
            (DATA_RECORD, full, 1, OVERFLOW),
            (0, b"", 30, UNEXPECTED),
            (SHAKE, b"", 0, UNEXPECTED),
            (ALERT, b"", 0, UNEXPECTED),
            (ALERT, b"\x01\x00\x00", 0, DECODE),
            (SHAKE, message(1, b"\x00"), 0, UNEXPECTED),
            (SHAKE, message(4, bytes(20)), 0, UNEXPECTED),
            (SHAKE, message(24, b"\x02"), 0, ILLEGAL),
            (SHAKE, message(24, b""), 0, DECODE),
            (SHAKE, message(24, b"\x00\x00"), 0, DECODE),
            (SHAKE, 2 * message(24, b"\x00"), 0, UNEXPECTED),
        ):
            self.server.call("l")
            self.server.refused(
                "r", Side(secret).seal(kind, body, pad), want, Side(back)
            )
        for plain in (
            record(SHAKE, b"\x01"),
            record(CHANGE, b"\x01"),
            record(ALERT, b"\x01\x00"),
        ):
            self.server.call("l")
            self.server.refused("r", plain, UNEXPECTED, Side(back))
        self.server.call("l")
        self.server.refused(
            "r", struct.pack(">BHH", 23, 771, 16641), OVERFLOW, Side(back)
        )
        self.server.call("l")
        side = Side(secret)
        for body, pad in ((full, 0), (full[:-9], 9), (b"x", 16383)):
            assert self.server.call("r", side.seal(DATA_RECORD, body, pad))[::2] == (
                DATA,
                body,
            )
        assert self.server.call("r", side.seal(DATA_RECORD, b"", 5))[::2] == (GO, b"")
        for room in (0, 22, 23, 24, 100, 8214, 8215, 8237, 8238, OUT):
            told, used, out = self.server.call("w", full, size=room)
            assert (told == SPACE) == (room < 23) and len(out) <= room
            assert used == len(b"".join(r[5:-17] for r in split(out))) and (
                used > 0
            ) == (room >= 23)
        assert self.server.call("w", b"") == (SEND, 0, b"")

    def updates(self):
        client = self.opened()
        for asked in (0, 1, 1, 0):
            update = message(24, bytes([asked]))
            pieces = [update] if asked else [update[:2], update[2:]]
            for piece in pieces[:-1]:
                assert self.server.call("r", client.inside.seal(SHAKE, piece))[::2] == (
                    GO,
                    b"",
                )
            told, _, out = self.server.call("r", client.inside.seal(SHAKE, pieces[-1]))
            client.inside = client.inside.next()
            assert told == (SEND if asked else GO)
            if asked:
                assert client.outside.open(out) == (SHAKE, message(24, b"\x00"))
                client.outside = client.outside.next()
            self.exchange(client)
        assert self.server.call("r", client.inside.seal(SHAKE, b"\x18"))[0] == GO
        self.exchange_refused(client)

    def exchange_refused(self, client):
        told, _, out = self.server.call("w", b"text")
        assert told == SEND and client.outside.open(out) == (DATA_RECORD, b"text")
        assert (
            self.server.call("r", client.inside.seal(DATA_RECORD, b"text"))[0] == FAIL
        )
        assert self.server.sent == UNEXPECTED

    def closings(self):
        client = self.opened()
        assert self.server.call("r", client.inside.seal(ALERT, b"\x01\x5a"))[0] == GO
        assert self.server.call("r", client.inside.seal(ALERT, b"\x01\x00"))[0] == END
        assert self.server.held
        assert self.server.call("r", b"anything")[0] == END
        told, _, out = self.server.call("w", b"last")
        assert told == SEND and client.outside.open(out) == (DATA_RECORD, b"last")
        told, _, out = self.server.call("e")
        assert (told, self.server.held) == (SEND, 0) and client.outside.open(out) == (
            ALERT,
            b"\x01\x00",
        )
        assert self.server.call("w", b"more")[0] == WRONG
        client = self.opened()
        assert self.server.call("e")[0] == SEND
        assert self.server.held and self.server.call("w", b"more")[0] == WRONG
        told, _, out = self.server.call("r", client.inside.seal(DATA_RECORD, b"late"))
        assert (told, out) == (DATA, b"late")
        assert self.server.call("r", client.inside.seal(SHAKE, message(24, b"\x01")))[
            ::2
        ] == (GO, b"")
        client.inside = client.inside.next()
        assert self.server.call("r", client.inside.seal(ALERT, b"\x01\x00"))[0] == END
        assert not self.server.held
        client = self.opened()
        assert self.server.call("r", client.inside.seal(ALERT, b"\x02\x14"))[0] == FAIL
        assert (self.server.got, self.server.held) == (20, 0)

    def identities(self):
        client = Client(self.draw)
        most = 8896 - 256 - 576 - 14 - 5
        for chain in (
            [],
            [b""],
            [bytes(5), b""],
            [bytes(most + 1)],
            [bytes(4000), bytes(4055)],
        ):
            other = Server(self.exe, self.seed + b"".join(sized(c, 3) for c in chain))
            other.begin(self.draw.randbytes(64))
            assert other.call("a", record(SHAKE, client.hello())) == (
                WRONG,
                5 + len(client.hello()),
                b"",
            )
            assert not other.held
            other.close()
        for chain in ([bytes(most)], [b"\x01", b"\x02" * 300, b"\x03" * 3000]):
            other = Suite(self.exe, self.seed, chain)
            other.exchange(other.opened())
            other.server.close()
        other = Server(self.exe, self.seed + b"\x00\x00")
        other.begin(self.draw.randbytes(64))
        assert other.call("a", record(SHAKE, client.hello()))[0] == WRONG
        other.close()

    def mixed(self, rounds):
        client = self.opened()
        self.server.call("s", slot=2)
        self.server.begin(self.draw.randbytes(64))
        self.server.call("s", slot=3)
        hello = record(SHAKE, Client(self.draw).hello())
        for _ in range(rounds):
            op, slot = self.draw.choice((("a", 3), ("r", 2)))
            self.server.call("l", slot=slot)
            data = bytearray(hello)
            if op == "r":
                kind = self.draw.choice((21, 22, 23, 24))
                text = self.draw.randbytes(self.draw.randrange(12))
                data = bytearray(
                    Side(client.inside.secret).seal(kind, text, self.draw.randrange(3))
                )
            for _ in range(self.draw.randrange(4)):
                at = self.draw.randrange(len(data))
                if self.draw.random() < 0.5:
                    del data[at : at + self.draw.randrange(1, 9)]
                else:
                    data[at:at] = self.draw.randbytes(self.draw.randrange(1, 9))
                if not data:
                    break
            told, used, _ = self.server.call(op, bytes(data))
            assert told in (NEED, GO, SEND, DATA, END, FAIL) and used <= len(data)
            assert told != FAIL or not self.server.held

    def all(self):
        self.handshakes()
        self.fresh()
        self.greetings()
        self.cuts()
        self.proofs()
        self.records()
        self.updates()
        self.closings()
        self.identities()
        self.mixed(3000)
        self.server.close()


def vectors(rehearse):
    v = {
        k: bytes.fromhex(x)
        for k, x in json.loads((HERE / "tls.json").read_text()).items()
    }
    first = v["hello"] + v["reply"]
    want = [
        v[k]
        for k in ("client_handshake", "server_handshake", "client_data", "server_data")
    ]
    assert list(secrets(v["shared"], first, first + v["flight"])) == want
    text = v["shared"] + first + v["flight"]
    last = len(text) - 36
    text = f"{32 + len(first)} {last} {text.hex()}"
    told = subprocess.run(
        [rehearse], input=text, capture_output=True, text=True, check=True
    )
    rows = [bytes.fromhex(x) for x in told.stdout.split()]
    assert rows == [*want[:2], v["server_finished"], *want[2:], v["client_finished"]]


def made(work, openssl):
    key, cert = work / "key.pem", work / "cert.pem"
    subprocess.run(
        [
            openssl,
            "req",
            "-x509",
            "-newkey",
            "ed25519",
            "-nodes",
            "-keyout",
            key,
            "-out",
            cert,
        ]
        + [
            "-days",
            "2",
            "-subj",
            "/CN=localhost",
            "-addext",
            "subjectAltName=DNS:localhost",
        ],
        check=True,
        capture_output=True,
    )

    def der(*args):
        args = [openssl, *args, "-outform", "DER"]
        return subprocess.run(args, check=True, capture_output=True).stdout

    return der("pkey", "-in", key)[-32:], [der("x509", "-in", cert)], cert


class Loopback:
    def __init__(self, exe, work, identity):
        (work / "identity").write_bytes(identity)
        self.run = subprocess.Popen([exe, work / "identity"], stdout=subprocess.PIPE)
        self.port = int(self.run.stdout.readline())

    def __enter__(self):
        return self

    def __exit__(self, *_):
        self.run.kill()
        self.run.wait()
        self.run.stdout.close()


def with_openssl(openssl, port, cert):
    base = [
        openssl,
        "s_client",
        "-connect",
        f"127.0.0.1:{port}",
        "-CAfile",
        cert,
        "-brief",
    ]
    base += [
        "-verify_return_error",
        "-verify_hostname",
        "localhost",
        "-servername",
        "localhost",
    ]

    def talk(*options):
        run = subprocess.Popen(
            [*base, *options],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
        )
        with contextlib.suppress(BrokenPipeError):
            run.stdin.write(b"hello over tls\n")
            run.stdin.flush()
        line = run.stdout.readline()
        with contextlib.suppress(BrokenPipeError):
            run.stdin.close()
        told = run.stderr.read().decode()
        run.stdout.close()
        run.stderr.close()
        return run.wait(timeout=60), line, told

    for options in (
        (),
        ("-groups", "P-256:X25519"),
        ("-no_middlebox",),
        ("-groups", "P-256:X25519", "-no_middlebox"),
        ("-max_send_frag", "512"),
    ):
        code, line, told = talk(*options)
        assert (code, line) == (0, b"hello over tls\n"), (options, told)
        assert "Verification: OK" in told and "TLS_CHACHA20_POLY1305_SHA256" in told, (
            told
        )
    for options, alert in (
        (("-tls1_2",), "protocol version"),
        (("-ciphersuites", "TLS_AES_128_GCM_SHA256"), "handshake failure"),
        (("-groups", "P-256"), "handshake failure"),
        (("-sigalgs", "ECDSA+SHA256"), "handshake failure"),
    ):
        code, line, told = talk(*options)
        assert code and not line and alert in told, (options, told)


def with_python(port, cert):
    context = ssl.create_default_context(cafile=cert)
    draw = random.Random(1)
    for size in (0, 1, 16384, 16385, 1000000):
        text = draw.randbytes(size)
        with socket.create_connection(("127.0.0.1", port), timeout=60) as plain:
            with context.wrap_socket(plain, server_hostname="localhost") as side:
                assert side.version() == "TLSv1.3"
                assert side.cipher()[0] == "TLS_CHACHA20_POLY1305_SHA256"
                for i in range(0, size, 20000):
                    side.sendall(text[i : i + 20000])
                    back = b""
                    while len(back) < len(text[i : i + 20000]):
                        back += side.recv(65536)
                    assert back == text[i : i + 20000]
                side.unwrap()
    other = ssl.create_default_context()
    with socket.create_connection(("127.0.0.1", port), timeout=60) as plain:
        try:
            other.wrap_socket(plain, server_hostname="localhost")
        except ssl.SSLCertVerificationError:
            pass
        else:
            raise AssertionError("an unknown certificate was accepted")


def not_shared(port):
    seen = set()
    for i in range(4):
        client = Client(random.Random(7))
        with socket.create_connection(("127.0.0.1", port), timeout=60) as plain:
            plain.sendall(record(SHAKE, client.hello()))
            file = plain.makefile("rb")
            head = file.read(5)
            client.reply(
                head + file.read(int.from_bytes(head[3:], "big")), client.hello()
            )
        seen |= {client.server_random, client.server_share}
        assert len(seen) == 2 * i + 2


def modern():
    for path in (
        shutil.which("openssl"),
        "/opt/homebrew/bin/openssl",
        "/usr/bin/openssl",
    ):
        if path and os.path.exists(path):
            told = subprocess.run(
                [path, "version"], capture_output=True, text=True
            ).stdout
            if told.startswith("OpenSSL 3"):
                return path
    raise AssertionError("OpenSSL 3 is needed")


def main(exe, work):
    openssl = modern()
    seed, chain, cert = made(work, openssl)
    suite = Suite(exe, seed, chain)
    suite.all()
    with Loopback(exe, work, suite.identity) as host:
        with_openssl(openssl, host.port, cert)
        with_python(host.port, cert)
        not_shared(host.port)


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve())
