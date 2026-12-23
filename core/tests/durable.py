import os
import random
import signal
import socket
import subprocess
import sys
import tempfile
import threading
import time
from pathlib import Path

RUNNING = []
KEYS = 40
CLIENTS = 8
DEPTH = 24


def packed(*words):
    head = b"*%d\r\n" % len(words)
    return head + b"".join(b"$%d\r\n%s\r\n" % (len(w), w) for w in words)


def start(*command):
    run = subprocess.Popen(command)
    RUNNING[:] = [run]
    return run


def connect(port, tries=3000):
    for _ in range(tries):
        try:
            s = socket.create_connection(("127.0.0.1", port), timeout=20)
            s.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
            return s
        except OSError:
            if RUNNING[0].poll() is not None:
                break
            time.sleep(0.02)
    raise SystemExit(f"the server does not answer: {RUNNING[0].poll()}")


def value(i):
    return b"%d:" % i + b"v" * (i * 7919 % 3000)


class Client(threading.Thread):
    def __init__(self, port, name, start):
        super().__init__()
        self.port, self.name_, self.acked, self.sent = port, name, start, start

    def run(self):
        try:
            s = connect(self.port, 3)
            while True:
                first = self.sent + 1
                calls = [self.call(i) for i in range(first, first + DEPTH)]
                self.sent += DEPTH
                s.sendall(b"".join(calls))
                have = b""
                while have.count(b"\r\n") < DEPTH:
                    part = s.recv(65536)
                    if not part:
                        return
                    have += part
                    good = have.count(b"\r\n")
                    self.acked = first - 1 + good
                if b"-" in have:
                    raise SystemExit("error reply")
        except OSError:
            return

    def key(self, i):
        return b"%d.%d" % (self.name_, i % KEYS)

    def call(self, i):
        if i % 11 == 0:
            return packed(b"DEL", self.key(i))
        return packed(b"SET", self.key(i), value(i))


def expected(count, slot):
    last = count - (count - slot) % KEYS
    return None if last <= 0 or last % 11 == 0 else value(last)


def read_all(port, name):
    while True:
        try:
            return read_once(port, name)
        except ConnectionResetError:
            if RUNNING[0].poll() is not None:
                raise


def read_once(port, name):
    s = connect(port)
    s.sendall(b"".join(packed(b"GET", b"%d.%d" % (name, k)) for k in range(KEYS)))
    f = s.makefile("rb")
    out = []
    for _ in range(KEYS):
        n = int(f.readline()[1:])
        out.append(None if n < 0 else f.read(n + 2)[:-2])
    s.close()
    return out


def answer(f):
    line = f.readline()
    if not line:
        raise SystemExit("the server closed the connection")
    kind, rest = line[:1], line[1:-2]
    if kind == b"$":
        return None if rest == b"-1" else f.read(int(rest) + 2)[:-2]
    if kind == b"*":
        return [answer(f) for _ in range(int(rest))]
    return line[:-2]


def ask(s, f, *words):
    s.sendall(packed(*words))
    return answer(f)


def request(rng, names):
    key, other, third = (rng.choice(names) for _ in range(3))
    number = b"%d" % rng.randrange(-50, 50)
    text = bytes(rng.randrange(256) for _ in range(rng.randrange(40)))
    far = b"%d" % rng.randrange(1000, 5000)
    unix = b"%d" % (int(time.time()) + rng.randrange(1000, 5000))
    return rng.choice(
        (
            (b"SET", key, text),
            (b"SET", key, number),
            (b"SET", key, text, b"EX", far),
            (b"SET", key, text, b"PXAT", b"1"),
            (b"SET", key, text, b"KEEPTTL"),
            (b"SET", key, text, b"NX"),
            (b"SET", key, text, b"XX", b"GET"),
            (b"SETNX", key, text),
            (b"SETEX", key, far, text),
            (b"PSETEX", key, far + b"000", text),
            (b"GETDEL", key),
            (b"GETSET", key, text),
            (b"MSET", key, text, other, number, third, b"", key, number),
            (b"INCR", key),
            (b"DECR", key),
            (b"INCRBY", key, number),
            (b"DECRBY", key, number),
            (b"APPEND", key, text),
            (b"APPEND", key, b""),
            (b"DEL", key),
            (b"DEL", key, other, third, key),
            (b"UNLINK", key, other),
            (b"EXPIRE", key, far),
            (b"EXPIRE", key, b"-1"),
            (b"PEXPIRE", key, far + b"000", b"NX"),
            (b"EXPIREAT", key, unix),
            (b"PERSIST", key),
            (b"GET", key),
            (b"MGET", key, other),
            (b"FLUSHALL",) if rng.random() < 0.1 else (b"EXISTS", key),
        )
    )


def everything(s, f, names):
    out = {}
    for name in names:
        value, left = ask(s, f, b"GET", name), int(ask(s, f, b"PTTL", name)[1:])
        out[name] = value, time.time() * 1000 + left if left >= 0 else left
    return out, ask(s, f, b"DBSIZE")


def same(a, b):
    if a[1] != b[1]:
        return False
    for name, (value, end) in a[0].items():
        found, other = b[0][name]
        if value != found or (end < 0 or other < 0) and end != other:
            return False
        if end >= 0 and abs(end - other) > 50:
            return False
    return True


def extremes(s, f):
    big = b"x" * 900000
    if ask(s, f, b"MSET", *(b"a", b"y") * 3000, b"a", big) != b"+OK":
        raise SystemExit("a large MSET failed")
    ask(s, f, b"DEL", *(b"",) * 200000)


def commands(server, port, rounds):
    rng = random.Random(11)
    names = [b"", b"a", b"b", b"key:1", b"a longer key", b"\x00\r\n\xff", b"n1", b"n2"]
    with tempfile.TemporaryDirectory() as d:
        command = [server, "--port", str(port), "--log", Path(d) / "log"]
        before = None
        for _ in range(rounds + 1):
            run = start(*command, "--memory", "64")
            s = connect(port)
            f = s.makefile("rb")
            state = everything(s, f, names)
            if before and not same(before, state):
                raise SystemExit(f"the state changed: {before} {state}")
            for _ in range(rng.randrange(1, 60)):
                ask(s, f, *request(rng, names))
            if _ % 10 == 0:
                extremes(s, f)
            before = everything(s, f, names)
            run.send_signal(signal.SIGKILL)
            run.wait()
            s.close()
    print(f"{rounds} kills with all commands, the state stayed the same")


class Watch(threading.Thread):
    def __init__(self, pid):
        super().__init__(daemon=True)
        self.command = ["pgrep", "-P", str(pid)]
        self.child, self.done = None, False

    def run(self):
        while not self.done and self.child is None:
            found = subprocess.run(self.command, capture_output=True).stdout.split()
            if found:
                os.kill(int(found[0]), signal.SIGSTOP)
                self.child = int(found[0])


def orphans(server, port):
    body = random.Random(3).randbytes(65536)
    with tempfile.TemporaryDirectory() as d:
        command = [server, "--port", str(port), "--log", Path(d) / "log"]
        run = start(*command, "--memory", "512", "--rewrite", "64")
        s = connect(port)
        f = s.makefile("rb")
        watch = Watch(run.pid)
        watch.start()
        for i in range(0, 6000, 10):
            s.sendall(
                b"".join(packed(b"SET", b"%d" % k, body) for k in range(i, i + 10))
            )
            for _ in range(10):
                answer(f)
            if watch.child is not None:
                break
        watch.done = True
        watch.join()
        if watch.child is None:
            raise SystemExit("the log was never rewritten")
        run.send_signal(signal.SIGKILL)
        run.wait()
        try:
            socket.create_connection(("127.0.0.1", port), timeout=5).close()
        except ConnectionRefusedError:
            print("a server killed during a rewrite refuses connections")
        else:
            raise SystemExit("a killed server still accepts connections")
        finally:
            os.kill(watch.child, signal.SIGKILL)
        s.close()


def main():
    server, rounds = sys.argv[1], int(sys.argv[2])
    with socket.create_server(("127.0.0.1", 0)) as free:
        port = free.getsockname()[1]
    commands(server, port, rounds)
    if "blocking" not in sys.argv[3:]:
        orphans(server, port)
    rng = random.Random(5)
    with tempfile.TemporaryDirectory() as d:
        log = Path(d) / "log"
        counts = [0] * CLIENTS
        beyond = swaps = total = 0
        kept = 1
        spans = [(0, 0)] * CLIENTS
        for _ in range(rounds + 1):
            command = [server, "--port", str(port), "--log", log]
            run = start(*command, "--memory", "64", "--rewrite", "1")
            clients = [Client(port, i, counts[i]) for i in range(CLIENTS)]
            states = [read_all(port, i) for i in range(CLIENTS)]
            for i, (low, high) in enumerate(spans):
                fits = [
                    n
                    for n in range(low, high + 1)
                    if [expected(n, k) for k in range(KEYS)] == states[i]
                ]
                if not fits:
                    raise SystemExit(f"client {i}: no prefix fits {low}..{high}")
                beyond += fits[-1] - low
                counts[i] = clients[i].acked = clients[i].sent = fits[-1]
            generation = int.from_bytes(log.read_bytes()[8:16], "little")
            swaps += generation - kept
            kept = generation
            for c in clients:
                c.start()
            time.sleep(rng.uniform(0.05, 0.6))
            run.send_signal(signal.SIGKILL)
            run.wait()
            for c in clients:
                c.join()
            spans = [(c.acked, c.sent) for c in clients]
            total += sum(c.acked - n for c, n in zip(clients, counts))
        print(
            f"{rounds} kills, {total} replies, {beyond} commands kept beyond "
            f"the last reply, {swaps} log swaps"
        )


try:
    main()
except OSError:
    print("the server ended with", [run.poll() for run in RUNNING], file=sys.stderr)
    raise
finally:
    for run in RUNNING:
        run.kill()
        run.wait()
