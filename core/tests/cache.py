import argparse
import random
import shutil
import socket
import subprocess
import sys
import tempfile
import time

KEYS = [b"", b"a", b"b", b"key:1", b"key:22", b"a longer key with spaces", b"\x00\r\n\xff", b"n1", b"n2"]
NUMBERS = [b"0", b"1", b"-1", b"10", b"007", b"-0", b"9223372036854775807", b"-9223372036854775808",
           b"9223372036854775808", b"-9223372036854775809", b"9223372036854775806", b" 1", b"1 ", b"",
           b"abc", b"100000", b"-55", b"99999999999999999999999", b"9223372036854775", b"9223372036854776"]
KINDS = b"PING ECHO SET SET SET GET GET SETNX GETDEL GETSET MGET MSET DEL EXISTS INCR DECR INCRBY DECRBY " \
        b"APPEND STRLEN EXPIRE PEXPIRE TTL PTTL PERSIST TYPE DBSIZE FLUSHDB SELECT SETEX PSETEX UNLINK TOUCH " \
        b"EXPIREAT NOPE FLUSHALL".split()


class Server:
    def __init__(self, command, port):
        self.port = port
        self.process = subprocess.Popen(command, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        for _ in range(1200):
            try:
                self.connect().close()
                return
            except OSError:
                if self.process.poll() is not None:
                    break
                time.sleep(0.05)
        raise RuntimeError(f"the server did not start: {self.process.poll()}")

    def connect(self):
        s = socket.create_connection(("127.0.0.1", self.port), timeout=10)
        s.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
        return s

    def close(self):
        self.process.terminate()
        self.process.wait()


class Replies:
    def __init__(self, sock):
        self.sock, self.data = sock, b""

    def fill(self):
        more = self.sock.recv(1 << 16)
        if not more:
            raise EOFError
        self.data += more

    def line(self):
        while b"\r\n" not in self.data:
            self.fill()
        line, self.data = self.data.split(b"\r\n", 1)
        return line

    def read(self):
        line = self.line()
        kind, rest = line[:1], line[1:]
        if kind == b"$":
            n = int(rest)
            if n < 0:
                return None
            while len(self.data) < n + 2:
                self.fill()
            value, self.data = self.data[:n], self.data[n + 2 :]
            return kind, value
        if kind == b"*":
            return [self.read() for _ in range(int(rest))]
        assert kind in (b"+", b"-", b":"), line
        return line


def encode(args):
    return b"*%d\r\n" % len(args) + b"".join(b"$%d\r\n%s\r\n" % (len(a), a) for a in args)


def case(rng, word):
    return bytes(c ^ 32 if rng.random() < 0.3 and chr(c).isalpha() else c for c in word)


def value(rng):
    kind = rng.randrange(4)
    if kind == 0:
        return rng.choice(NUMBERS)
    if kind == 1:
        return bytes(rng.randrange(256) for _ in range(rng.randrange(20)))
    if kind == 2:
        return b"x" * rng.choice((9, 10, 99, 100, 999, 1000, 5000))
    return b"v%d" % rng.randrange(1000)


def expiry(rng, unit):
    if rng.random() < 0.2:
        found = rng.choice(NUMBERS)
        far = unit == 1 and found.startswith(b"92233720368547758")
        return b"100000000" if far or found in (b"1", b"10", b"100000", b"9223372036854775") else found
    return b"%d" % (rng.randrange(1000, 9000) * (1000 if unit == 1 else 1))


def command(rng):
    verb = rng.choice(KINDS)
    def key():
        return rng.choice(KEYS)
    def many():
        return [key() for _ in range(rng.randrange(1, 5))]
    args = [verb]
    if verb in (b"PING",):
        args += [value(rng)] if rng.random() < 0.5 else []
    elif verb == b"ECHO":
        args += [value(rng)]
    elif verb == b"SET":
        args += [key(), value(rng)]
        for _ in range(rng.choice((0, 0, 0, 1, 1, 2, 3))):
            option = rng.choice((b"NX", b"XX", b"GET", b"KEEPTTL", b"EX", b"PX", b"EXAT", b"PXAT", b"what"))
            args.append(case(rng, option))
            if option in (b"EX", b"PX"):
                args.append(expiry(rng, 1000 if option == b"EX" else 1))
            if option in (b"EXAT", b"PXAT"):
                now = int(time.time()) + rng.choice((-1000, 5000))
                args.append(b"%d" % (now * (1000 if option == b"PXAT" else 1)))
    elif verb in (b"SETNX", b"GETSET", b"APPEND"):
        args += [key(), value(rng)]
    elif verb in (b"INCRBY", b"DECRBY"):
        args += [key(), rng.choice(NUMBERS)]
    elif verb in (b"SETEX", b"PSETEX"):
        args += [key(), expiry(rng, 1000 if verb == b"SETEX" else 1), value(rng)]
    elif verb in (b"EXPIRE", b"PEXPIRE", b"EXPIREAT"):
        when = expiry(rng, 1 if verb == b"PEXPIRE" else 1000)
        if verb == b"EXPIREAT" and rng.random() < 0.8:
            when = b"%d" % (int(time.time()) + rng.choice((-1000, 5000)))
        args += [key(), when]
        for _ in range(rng.choice((0, 0, 0, 1, 2))):
            args.append(case(rng, rng.choice((b"NX", b"XX", b"GT", b"LT", b"zz"))))
    elif verb in (b"MGET", b"DEL", b"EXISTS", b"UNLINK", b"TOUCH"):
        args += many()
    elif verb == b"MSET":
        args += [x for _ in range(rng.randrange(1, 4)) for x in (key(), value(rng))]
    elif verb == b"SELECT":
        args += [rng.choice((b"0", b"0", b"99", b"x"))]
    elif verb == b"NOPE":
        args += [value(rng).replace(b"\0", b"") for _ in range(rng.randrange(4))]
    elif verb in (b"DBSIZE", b"FLUSHDB", b"FLUSHALL"):
        pass
    else:
        args += [key()]
    if rng.random() < 0.04:
        args = args + [b"extra"] if rng.random() < 0.5 else args[: rng.randrange(1, len(args) + 1)]
    return [case(rng, args[0])] + args[1:]


def inline(rng):
    return rng.choice((
        b"PING\r\n", b"\r\n", b"  set  a   12 \r\n", b"get a\n", b'set b "two words"\r\n', b"get b\r\n",
        b"echo 'x y'\r\n", b"nope a b\r\n", b"*0\r\n", b"*-1\r\n", b'nope "a b" c\r\n', b"incr n1\r\n"))


def close(a, b, args):
    if a == b:
        return True
    verb = args[0].upper() if args else b""
    if verb == b"DBSIZE":
        return int(a[1:]) <= int(b[1:])
    if verb in (b"TTL", b"PTTL") and len(a) > 15 and len(b) > 15:
        return True
    if verb in (b"TTL", b"PTTL") and a[:1] == b[:1] == b":" and int(a[1:]) > 0 < int(b[1:]):
        return abs(int(a[1:]) - int(b[1:])) <= (1 if verb == b"TTL" else 1500)
    return False


def same_streams(ours, theirs, options):
    rng = random.Random(options.seed)
    socks = [ours.connect(), theirs.connect()]
    streams = [Replies(s) for s in socks]
    for s, r in zip(socks, streams):
        s.sendall(encode([b"FLUSHALL"]))
        r.read()
    count, until = 0, time.time() + options.seconds
    while time.time() < until:
        batch = [([b"MGET"], encode([b"MGET", *KEYS])), ([b"EXISTS"], encode([b"DBSIZE"]))]
        for _ in range(rng.choice((1, 3, 20, 100))):
            if rng.random() < 0.05:
                batch.append((None, inline(rng)))
            else:
                args = command(rng)
                batch.append((args, encode(args)))
        data = b"".join(raw for _, raw in batch)
        socks[1].sendall(data)
        if rng.random() < 0.5:
            socks[0].sendall(data)
        else:
            at = 0
            while at < len(data):
                n = rng.choice((1, 2, 7, 50, 3000))
                socks[0].sendall(data[at : at + n])
                at += n
        for args, raw in batch:
            if raw in (b"\r\n", b"*0\r\n", b"*-1\r\n"):
                continue
            a, b = streams[0].read(), streams[1].read()
            if not close(a, b, args):
                if options.loose:
                    print(args or raw, a, b)
                    continue
                raise AssertionError(f"{args or raw}: {a!r} instead of {b!r} (seed {options.seed}, after {count})")
            count += 1
    for s in socks:
        s.close()
    return count


def same_faults(ours, theirs):
    faults = [b"*x\r\n", b"*1\r\n+PING\r\n", b"*1\r\n$x\r\n", b"*1\r\n$-1\r\n", b"*2\r\n$4\r\nPING\r\n:1\r\n",
              b"*01\r\n", b"*99999999999\r\n", b"*1\r\n$999999999999\r\n", b"*1\r\n$01\r\n", b"*\r\n",
              b"*1\r\n$\r\n", b"*1\r\n$600000000\r\n", b'set a "x\r\n', b"*-\r\n", b"*2\r\n\r\n"]
    for fault in faults:
        found = []
        for server in (ours, theirs):
            s = server.connect()
            s.sendall(encode([b"PING"]) + fault + encode([b"PING"]))
            data = b""
            while True:
                try:
                    more = s.recv(4096)
                except ConnectionResetError:
                    break
                if not more:
                    break
                data += more
            s.close()
            found.append(data)
        if found[0] != found[1]:
            raise AssertionError(f"{fault!r}: {found[0]!r} instead of {found[1]!r}")
    return len(faults)


def expiry_times(server):
    s = server.connect()
    r = Replies(s)

    def ask(*args):
        s.sendall(encode(args))
        return r.read()

    ask(b"FLUSHALL")
    for i in range(1000):
        ask(b"SET", b"e%d" % i, b"v", b"PX", b"%d" % (200 + i % 100))
    ask(b"SET", b"stay", b"v")
    assert ask(b"GET", b"e0") == (b"$", b"v")
    assert ask(b"DBSIZE") == b":1001"
    time.sleep(0.8)
    assert ask(b"DBSIZE") == b":1", "the sweep left expired keys"
    assert ask(b"GET", b"e0") is None
    s.close()


def large(server, reference):
    for size in (70000, 1 << 20, 5 << 20):
        found = []
        for one in (server, reference):
            s = one.connect()
            r = Replies(s)
            body = random.Random(size).randbytes(size)
            s.sendall(encode([b"SET", b"big", body]) + encode([b"MGET", b"big", b"big", b"big"]) + encode([b"DEL", b"big"]))
            found.append([r.read() for _ in range(3)])
            s.close()
        assert found[0] == found[1], size


def unused():
    with socket.create_server(("127.0.0.1", 0)) as free:
        return free.getsockname()[1]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("server")
    parser.add_argument("--seconds", type=float, default=10)
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--port", type=int, default=0)
    parser.add_argument("--loose", action="store_true")
    options = parser.parse_args()
    redis = shutil.which("redis-server")
    if not redis:
        sys.exit("redis-server is not installed")
    options.port = options.port or unused()
    with tempfile.TemporaryDirectory() as work:
        ours = Server([options.server, "--port", str(options.port)], options.port)
        try:
            port = unused()
            settings = ["--port", str(port), "--bind", "127.0.0.1", "--save", "", "--dir", work]
            theirs = Server([redis, *settings, "--enable-debug-command", "no"], port)
            try:
                faults = same_faults(ours, theirs)
                expiry_times(ours)
                large(ours, theirs)
                count = same_streams(ours, theirs, options)
            finally:
                theirs.close()
        finally:
            ours.close()
    print(f"{count} replies and {faults} faults agree")


if __name__ == "__main__":
    main()
