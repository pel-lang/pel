import argparse
import random
import select
import signal
import socket
import ssl
import subprocess
import sys
import tempfile
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from cache import Replies, encode, unused
from pem import pair


class Host:
    def __init__(self, server, work, *words):
        self.port, self.plain = unused(), unused()
        words = [
            *("--tls-port", self.port, "--port", self.plain),
            *("--tls-cert-file", work / "one.crt", "--tls-key-file", work / "one.key"),
            *("--tls-auth-clients", "no", *words),
        ]
        self.run = subprocess.Popen([server, *map(str, words)])
        self.trust = ssl.create_default_context(cafile=work / "one.crt")
        self.trust.check_hostname = False
        until = time.time() + 20
        while True:
            try:
                socket.create_connection(("127.0.0.1", self.port), 5).close()
                return
            except OSError:
                assert self.run.poll() is None and time.time() < until, "no start"
                time.sleep(0.02)

    def raw(self):
        line = socket.create_connection(("127.0.0.1", self.port), 60)
        line.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
        return line

    def line(self):
        return self.trust.wrap_socket(self.raw())

    def open(self):
        line = socket.create_connection(("127.0.0.1", self.plain), 60)
        return line

    def close(self):
        self.run.terminate()
        assert self.run.wait(20) in (0, -signal.SIGTERM)


def asker(line):
    replies = Replies(line)

    def ask(*args):
        line.sendall(
            encode([x if isinstance(x, bytes) else str(x).encode() for x in args])
        )
        return replies.read()

    return ask


def refused(server, work, *words):
    words = ["--tls-port", unused(), "--port", unused(), *words]
    run = subprocess.run([server, *map(str, words)], capture_output=True, timeout=20)
    assert run.returncode != 0
    return run.stderr.decode()


def starts(server, work):
    good = ["--tls-cert-file", work / "one.crt", "--tls-key-file", work / "one.key"]
    assert "tls-auth-clients no" in refused(server, work, *good)
    quiet = ["--tls-auth-clients", "no"]
    assert "needs tls-cert-file" in refused(server, work, *quiet, *good[:2])
    for cert, key, text in (
        ("two.crt", "one.key", "for another key"),
        ("one.crt", "one.crt", "no Ed25519 key"),
        ("one.crt", "three.key", "no Ed25519 key"),
        ("one.key", "one.key", "has no certificate"),
        ("nothing", "one.key", "cannot read the tls-cert-file"),
        ("one.crt", "nothing", "cannot read the tls-key-file"),
    ):
        words = ["--tls-cert-file", work / cert, "--tls-key-file", work / key]
        assert text in refused(server, work, *quiet, *words), text


def sizes(host):
    ask = asker(host.line())
    for n in (
        0,
        1,
        100,
        8191,
        8192,
        16384,
        16385,
        40000,
        65000,
        65536,
        100000,
        5000000,
    ):
        value = random.Random(n).randbytes(n)
        assert ask("SET", "k", value) == b"+OK", n
        assert ask("GET", "k") == (b"$", value), n
        assert ask("GET", "k") == (b"$", value), n
    assert ask("CONFIG", "GET", "tls-port")[1][1] == str(host.port).encode()


class Both:
    def __init__(self, host):
        self.line, self.parts, self.rest = host.raw(), [], b""
        self.inside, self.outside = ssl.MemoryBIO(), ssl.MemoryBIO()
        self.view = host.trust.wrap_bio(self.inside, self.outside)
        self.turn(self.view.do_handshake)

    def move(self):
        while not self.rest and self.parts:
            self.view.write(self.parts.pop(0))
            self.rest += self.outside.read()
        self.rest += self.outside.read()
        wish = [self.line] if self.rest else []
        come, go, _ = select.select([self.line], wish, [], 60)
        assert come or go, "nothing moves"
        if go:
            self.line.setblocking(False)
            self.rest = self.rest[self.line.send(self.rest) :]
            self.line.setblocking(True)
        if come:
            more = self.line.recv(65536)
            assert more, "closed"
            self.inside.write(more)

    def turn(self, call, *args):
        while True:
            try:
                return call(*args)
            except ssl.SSLWantReadError:
                self.move()

    def recv(self, size):
        return self.turn(self.view.read, size)

    def sendall(self, text):
        self.parts.append(text)


def pieces(host, seed):
    rng = random.Random(seed)
    line, plain = Both(host), host.open()
    replies, other = Replies(line), Replies(plain)
    for _ in range(60):
        batch = []
        for _ in range(rng.choice([1, 5, 200, 2000])):
            key = b"p%d" % rng.randrange(20)
            batch.append(
                rng.choice(
                    [
                        [b"SET", key, b"v" * rng.choice([1, 30, 3000])],
                        [b"GET", key],
                        [b"APPEND", key, b"x"],
                        [b"STRLEN", key],
                    ]
                )
            )
        text = b"".join(map(encode, batch))

        at = 0
        while at < len(text):
            n = rng.choice([1, 7, 1000, 16384, 30000, 1 << 20])
            if n < 100 and len(text) > 20000:
                n = 9000
            line.sendall(text[at : at + n])
            at += n
        got = [replies.read() for _ in batch]
        for args, reply in zip(batch, got):
            assert args[0] != b"SET" or reply == b"+OK"
        plain.sendall(b"".join(encode([b"GET", b"p%d" % k]) for k in range(20)))
        line.sendall(b"".join(encode([b"GET", b"p%d" % k]) for k in range(20)))
        assert [replies.read() for _ in range(20)] == [other.read() for _ in range(20)]


def half(host):
    seen = []

    class Tap:
        def __init__(self):
            self.inside, self.outside = ssl.MemoryBIO(), ssl.MemoryBIO()
            self.view = host.trust.wrap_bio(self.inside, self.outside)

    tap = Tap()
    try:
        tap.view.do_handshake()
    except ssl.SSLWantReadError:
        pass
    hello = tap.outside.read()
    for n in (0, 1, 5, 6, 100, len(hello) - 1, len(hello)):
        line = host.raw()
        line.sendall(hello[:n])
        seen.append(line)
    ask = asker(host.line())
    assert ask("PING") == b"+PONG"
    for line in seen[:4]:
        line.close()
    for text in (
        b"PING\r\n",
        encode([b"PING"]),
        b"\x16\x03\x01\xff\xff" + b"x" * 40,
        b"\x17\x03\x03\x00\x20" + b"x" * 32,
    ):
        line = host.raw()
        line.sendall(text)
        got = b""
        while True:
            try:
                more = line.recv(4096)
            except ConnectionResetError:
                break
            if not more:
                break
            got += more
        assert b"PONG" not in got and len(got) < 20
    assert ask("PING") == b"+PONG"
    return seen


def damaged(host, seed):
    rng = random.Random(seed)
    for _ in range(40):
        inside, outside = ssl.MemoryBIO(), ssl.MemoryBIO()
        view, line = host.trust.wrap_bio(inside, outside), host.raw()

        def turn(call):
            while True:
                try:
                    return call()
                except ssl.SSLWantReadError:
                    line.sendall(outside.read())
                    more = line.recv(65536)
                    assert more
                    inside.write(more)

        turn(view.do_handshake)
        view.write(encode([b"SET", b"hurt", b"no"]))
        text = bytearray(outside.read())
        text[-rng.randrange(1, 40)] ^= 1 << rng.randrange(8)
        line.sendall(text)
        while True:
            try:
                if not line.recv(65536):
                    break
            except ConnectionResetError:
                break
    assert asker(host.line())("GET", "hurt") is None


def crowd(host, count):
    lines = []
    for _ in range(count):
        line = host.trust.wrap_socket(host.raw(), do_handshake_on_connect=False)
        lines.append(line)
    for line in lines:
        line.do_handshake()
    for k, line in enumerate(lines):
        line.sendall(
            encode([b"SET", b"c%d" % k, b"%d" % k]) + encode([b"GET", b"c%d" % k])
        )
    for k, line in enumerate(lines):
        replies = Replies(line)
        assert replies.read() == b"+OK" and replies.read() == (b"$", b"%d" % k)
    for line in lines:
        line.close()


def waits(host):
    line, ask = host.line(), asker(host.line())
    line.sendall(encode([b"BLPOP", b"wait", b"0"]))
    while (
        ask("CLIENT", "LIST")[1].count(b"cmd=blpop")
        + ask("INFO", "clients")[1].count(b"blocked_clients:1")
        == 0
    ):
        time.sleep(0.001)
    assert ask("RPUSH", "wait", "x") == b":1"
    assert Replies(line).read() == [(b"$", b"wait"), (b"$", b"x")]
    line.sendall(encode([b"SUBSCRIBE", b"news"]))
    replies = Replies(line)
    replies.read()
    for k in range(3000):
        assert ask("PUBLISH", "news", b"m" * 300) == b":1"
    for k in range(3000):
        assert replies.read()[2] == (b"$", b"m" * 300)


def slow(host):
    line, ask = host.line(), asker(host.line())
    assert ask("SET", "large", b"L" * 3000000) == b"+OK"
    line.sendall(encode([b"GET", b"large"]) * 6)
    time.sleep(0.2)
    began = time.time()
    for _ in range(100):
        assert ask("PING") == b"+PONG"
    assert time.time() - began < 5
    replies = Replies(line)
    for _ in range(6):
        assert replies.read() == (b"$", b"L" * 3000000)


def ends(host):
    line = host.line()
    line.sendall(encode([b"SET", b"last", b"word"]) + encode([b"QUIT"]))
    replies = Replies(line)
    assert replies.read() == b"+OK" and replies.read() == b"+OK"
    assert line.recv(10) == b""
    line = host.line()
    line.sendall(encode([b"SET", b"last", b"two"]))
    try:
        line.unwrap()
    except ssl.SSLError as error:
        assert error.reason == "APPLICATION_DATA_AFTER_CLOSE_NOTIFY"
    line.close()
    ask = asker(host.line())
    until = time.time() + 5
    while ask("GET", "last") != (b"$", b"two"):
        assert time.time() < until


def renewed(host):
    ask = asker(host.line())
    text = [
        *("openssl", "s_client", "-connect", f"127.0.0.1:{host.port}"),
        *("-quiet", "-no_ign_eof", "-tls1_3"),
    ]
    run = subprocess.Popen(
        text, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL
    )
    run.stdin.write(b"SET fresh 1\r\n")
    run.stdin.flush()
    assert run.stdout.readline() == b"+OK\r\n"
    run.stdin.close()
    run.wait(20)
    assert ask("GET", "fresh") == (b"$", b"1")


def cli(host, work):
    told = subprocess.run(["redis-cli", "--tls", "--help"], capture_output=True)
    if b"--cacert" not in told.stdout + told.stderr:
        return print("this redis-cli has no TLS")
    words = ["redis-cli", "--tls", "--cacert", work / "one.crt", "-p", host.port]
    told = subprocess.run([*map(str, words), "SET", "a", "b"], capture_output=True)
    assert told.stdout == b"OK\n", told
    data = b"".join(encode([b"SET", b"pipe%d" % k, b"x" * 50]) for k in range(100000))
    told = subprocess.run([*map(str, words), "--pipe"], input=data, capture_output=True)
    assert b"errors: 0, replies: 100000" in told.stdout, told


def visit(host, work, options):
    for part in (sizes, waits, slow, ends, renewed):
        part(host)
    cli(host, work)
    held = half(host)
    for seed in range(options.rounds):
        pieces(host, seed)
        damaged(host, seed)
    crowd(host, options.crowd)
    for line in held:
        line.close()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("server")
    parser.add_argument("--crowd", type=int, default=1000)
    parser.add_argument("--rounds", type=int, default=3)
    options = parser.parse_args()
    with tempfile.TemporaryDirectory() as folder:
        work = Path(folder)
        pair(work, "one")
        pair(work, "two")
        pair(work, "three", ("rsa", "rsa_keygen_bits:2048"))
        starts(options.server, work)
        for words in ([], ["--appendonly", "yes", "--appendfilename", work / "log"]):
            host = Host(options.server, work, *words)
            try:
                visit(host, work, options)
                host.close()
            finally:
                host.run.kill()
    print("TLS: every part agrees")


if __name__ == "__main__":
    main()
