import random
import socket
import struct
import subprocess
import sys
import tempfile
import time
from pathlib import Path

LIMITS = (
    "hash-max-listpack-entries",
    "hash-max-listpack-value",
    "set-max-listpack-entries",
    "set-max-listpack-value",
    "set-max-intset-entries",
    "zset-max-listpack-entries",
    "zset-max-listpack-value",
)


class Redis:
    def __init__(self, folder, *more):
        self.file = None
        for _ in range(5):
            if self.start(folder, more):
                return
        raise SystemExit("redis-server does not start")

    def start(self, folder, more):
        probe = socket.socket()
        probe.bind(("127.0.0.1", 0))
        port = probe.getsockname()[1]
        probe.close()
        command = ["redis-server", "--port", str(port), "--dir", folder, "--save", ""]
        command += ["--enable-debug-command", "local", "--loglevel", "warning", *more]
        self.run = subprocess.Popen(command, stdout=subprocess.DEVNULL)
        while self.run.poll() is None:
            try:
                self.file = socket.create_connection(("127.0.0.1", port)).makefile("rwb")
            except OSError:
                time.sleep(0.02)
                continue
            while isinstance(self("PING"), Exception):
                time.sleep(0.02)
            if self("CONFIG", "GET", "dir")[1] == str(Path(folder).resolve()).encode():
                return True
            self.close()
        return False

    def read(self):
        line = self.file.readline()
        kind, rest = line[:1], line[1:-2]
        if kind == b"-":
            return RuntimeError(rest.decode())
        if kind == b":":
            return int(rest)
        if kind == b"$":
            return None if rest == b"-1" else self.file.read(int(rest) + 2)[:-2]
        if kind == b"*":
            return [self.read() for _ in range(int(rest))]
        return rest

    def raw(self, data, count):
        self.file.write(data)
        self.file.flush()
        return [self.read() for _ in range(count)]

    def __call__(self, *words):
        return self.raw(request(*words), 1)[0]

    def close(self):
        self.run.kill()
        self.run.wait()


def request(*words):
    words = [w if isinstance(w, bytes) else str(w).encode() for w in words]
    out = b"*%d\r\n" % len(words)
    return out + b"".join(b"$%d\r\n%s\r\n" % (len(w), w) for w in words)


def text(rng):
    pick = rng.randrange(12)
    if pick < 4:
        edge = rng.choice((0, 1, 63, 64, 127, 128, 4095, 4096, 32767, 32768, 8388607))
        edge = rng.choice((edge, edge, 8388608, 2**31 - 1, 2**31, 2**63 - 1, 2**63))
        return b"%d" % rng.choice((edge, -edge, rng.randrange(10**6)))
    if pick < 6:
        return bytes(rng.choices(b"abc", k=rng.choice((3, 40, 300, 5000))))
    if pick < 7:
        return b"" if rng.random() < 0.3 else b"-" + rng.randbytes(2)
    size = rng.choice((1, 8, 30, 62, 63, 64, 65, 126, 127, 128, 300, 4100, 20000))
    return rng.randbytes(rng.randrange(1, size + 1))


def score(rng, signed):
    pick = rng.randrange(6)
    if pick == 0:
        return rng.choice(("inf", "-inf", "0", "1e300", "-5e-324", "1e23"))
    if pick < 3:
        return repr(struct.unpack("<d", rng.randbytes(8))[0]).replace("nan", "7")
    near = round(rng.uniform(-9, 9), 3)
    return rng.choice((rng.randrange(-1000, 1000), near or "-0" if signed else near + 0.0))


def fill(redis, rng, count, kinds=range(7), signed=True):
    later = int(time.time() * 1000) + 3600_000
    calls = []
    for i in range(count):
        key = rng.choice((b"%d" % i, b"key:%d" % i, b"k" * 70 + b"%d" % i))
        size = rng.choice((1, 3, 20, 200, 700))
        kind = rng.choice(kinds)
        if kind == 0:
            calls.append(request("SET", key, text(rng)))
        elif kind == 1:
            calls.append(request("RPUSH", key, *(text(rng) for _ in range(size))))
        elif kind == 2:
            calls.append(request("SADD", key, *(text(rng) for _ in range(size))))
        elif kind == 3:
            wide = rng.choice((100, 60000, 2**40))
            members = (rng.randrange(-wide, wide) for _ in range(size))
            calls.append(request("SADD", key, *members))
        elif kind == 4:
            pairs = [x for _ in range(size) for x in (score(rng, signed), text(rng))]
            calls.append(request("ZADD", key, *pairs))
        else:
            fields = [text(rng) for _ in range(size)]
            calls.append(request("HSET", key, *(x for f in fields for x in (f, text(rng)))))
            for f in fields:
                if kind == 6 and rng.random() < 0.4:
                    late = later + rng.randrange(10**9)
                    calls.append(request("HPEXPIREAT", key, late, "FIELDS", 1, f))
        if rng.random() < 0.3:
            calls.append(request("PEXPIREAT", key, later + rng.randrange(10**9)))
    for i in range(0, len(calls), 50):
        for answer in redis.raw(b"".join(calls[i : i + 50]), len(calls[i : i + 50])):
            if isinstance(answer, Exception):
                raise SystemExit(f"filling failed: {answer}")


def entries(data):
    if data[:8] != b"PELLOG2\n":
        raise SystemExit("not a log")
    at = 32
    while at < len(data):
        size = struct.unpack_from("<Q", data, at)[0]
        here, end = at + 24, at + 24 + size
        while here < end:
            kind, k, v, number = struct.unpack_from("<BIIQ", data, here)
            middle = here + 17 + k
            yield kind, data[here + 17 : middle], data[middle : middle + v], number
            here = middle + v
        at += (size + 7) // 8 * 8 + 32


def replay(redis, data):
    calls = []
    for kind, key, value, number in entries(data):
        if kind == 1:
            calls.append(request("SET", key, value))
        if kind in (1, 3) and number:
            calls.append(request("PEXPIREAT", key, number))
        if kind == 5:
            calls.append(value)
        if kind not in (1, 3, 5):
            raise SystemExit(f"an entry of kind {kind}")
    for i in range(0, len(calls), 50):
        for answer in redis.raw(b"".join(calls[i : i + 50]), len(calls[i : i + 50])):
            if isinstance(answer, Exception):
                raise SystemExit(f"an entry was refused: {answer}")


def state(redis):
    keys = sorted(redis("KEYS", "*"))
    out = {}
    for key in keys:
        kind = redis("TYPE", key)
        times = None
        if kind == b"hash":
            fields = sorted(redis("HKEYS", key))
            found = redis("HPEXPIRETIME", key, "FIELDS", len(fields), *fields)
            times = dict(zip(fields, found, strict=True))
        digest = redis("DEBUG", "DIGEST-VALUE", key)[0]
        out[key] = (kind, digest, redis("PEXPIRETIME", key), times)
    return out


def compare(a, b, what):
    left, right = state(a), state(b)
    if left != right:
        wrong = [k for k in left.keys() | right.keys() if left.get(k) != right.get(k)]
        for k in wrong[:3]:
            print(k[:90], str(left.get(k))[:200], str(right.get(k))[:200])
        raise SystemExit(f"{what}: {len(wrong)} of {len(left)} keys differ")
    return len(left)


def damage(command, folder, rng):
    whole = (folder / "dump.rdb").read_bytes()
    file, out = folder / "damaged", folder / "damaged.log"
    for i in range(40):
        data = bytearray(whole)
        for _ in range(rng.choice((1, 1, 5))):
            data[rng.randrange(len(data) - 8)] = rng.randrange(256)
        if i % 4 == 0:
            data = data[: rng.randrange(len(data))]
        elif i % 4 != 1:
            data[-8:] = bytes(8)
        file.write_bytes(data)
        out.unlink(missing_ok=True)
        run = subprocess.run([*command, file, out], capture_output=True, timeout=300)
        good = data == whole or data[-8:] == bytes(8)
        if run.returncode not in ((0, 2) if good else (2,)):
            raise SystemExit(f"a damaged file gave status {run.returncode}")
        if (run.returncode == 0) != out.exists():
            raise SystemExit("a refused file left a log")


def reading(command, seed):
    rng = random.Random(seed)
    with tempfile.TemporaryDirectory() as folder:
        folder = Path(folder)
        more = []
        for name in LIMITS:
            if rng.random() < 0.5:
                more += ["--" + name, str(rng.choice((1, 4, 64, 5000)))]
        if rng.random() < 0.3:
            more += ["--rdbcompression", "no"]
        if rng.random() < 0.3:
            more += ["--list-max-listpack-size", str(rng.choice((1, 5, -1, -5)))]
        first, second = Redis(folder, *more), Redis(folder)
        try:
            fill(first, rng, 150)
            first("SAVE")
            out = folder / "log"
            subprocess.run([*command, folder / "dump.rdb", out], check=True)
            replay(second, out.read_bytes())
            damage(command, folder, rng)
            return compare(first, second, f"seed {seed}, options {more}")
        finally:
            first.close()
            second.close()


def writing(read, write, seed):
    rng = random.Random(seed)
    with tempfile.TemporaryDirectory() as folder:
        folder = Path(folder)
        first, second = Redis(folder), None
        try:
            fill(first, rng, 300, (0, 0, 1, 2, 3, 4, 5, 6), signed=False)
            if rng.random() < 0.3:
                first("SET", "large", rng.randbytes(3 << 20))
            first("SAVE")
            (folder / "again").mkdir()
            back = folder / "again/dump.rdb"
            subprocess.run([read, folder / "dump.rdb", folder / "log"], check=True)
            subprocess.run([write, folder / "log", back], check=True)
            second = Redis(folder / "again")
            return compare(first, second, f"seed {seed}, written")
        finally:
            first.close()
            if second:
                second.close()


def main():
    read, write, rounds = sys.argv[1], sys.argv[2], int(sys.argv[3])
    first = int(sys.argv[4]) if len(sys.argv) > 4 else 1
    seeds = range(first, first + rounds)
    keys = sum(reading([read], seed) for seed in seeds)
    print(f"{rounds} RDB files from redis-server read, {keys} keys equal")
    keys = sum(writing(read, write, seed) for seed in seeds)
    print(f"{rounds} RDB files loaded by redis-server, {keys} keys equal")


if __name__ == "__main__":
    main()
