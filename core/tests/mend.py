import argparse
import os
import random
import signal
import socket
import struct
import subprocess
import sys
import tempfile
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from cache import Replies, encode

MAGIC = STEP = None


def constants():
    global MAGIC, STEP
    text = (Path(__file__).resolve().parents[1] / "examples/log.pel").read_text()
    MAGIC, STEP = (int(text.split(f"const {name}: usize = ")[1].split(";")[0]) for name in ("LOG_MAGIC", "LOG_STEP"))


def blend(data, h):
    for (word,) in struct.iter_unpack("<Q", data):
        h = (h ^ word) * STEP % (1 << 64)
        h ^= h >> 32
    return h


def head(base=32):
    data = struct.pack("<QQQ", MAGIC, 1, base)
    return data + struct.pack("<Q", blend(data, 0)), blend(data[:16], 0)


def entry(*args):
    if args[0] == b"DEL":
        return struct.pack("<BIIQ", 2, len(args[1]), 0, 0) + args[1]
    if args[0] == b"SET":
        return struct.pack("<BIIQ", 1, len(args[1]), len(args[2]), 0) + args[1] + args[2]
    data = encode(args)
    return struct.pack("<BIIQ", 5, 0, len(data), 0) + data


def written(frames):
    data, prev = head()
    places = []
    for seq, entries in enumerate(frames):
        body = b"".join(entries)
        places.append([len(data) + 24 + sum(map(len, entries[:i])) for i in range(len(entries))])
        frame = struct.pack("<QQQ", len(body), seq, 1000) + body + bytes(-len(body) % 8)
        prev = blend(frame, prev)
        data += frame + struct.pack("<Q", prev)
    return data, places


class Case:
    def __init__(self, server, folder, data):
        self.server, self.log = server, folder / "log"
        self.log.write_bytes(data)
        with socket.socket() as s:
            s.bind(("127.0.0.1", 0))
            self.port = s.getsockname()[1]

    def command(self, *more):
        return [self.server, "--port", str(self.port), "--appendonly", "yes", "--appendfilename", self.log, *more]

    def run(self, *more):
        got = subprocess.run(self.command(*more), capture_output=True, timeout=60)
        return got.returncode, got.stderr.decode()

    def ask(self, *requests):
        process = subprocess.Popen(self.command(), stderr=subprocess.PIPE)
        try:
            for _ in range(200):
                try:
                    s = socket.create_connection(("127.0.0.1", self.port), 5)
                    break
                except OSError:
                    assert process.poll() is None, process.stderr.read()
                    time.sleep(0.05)
            replies = Replies(s)
            found = []
            for args in requests:
                s.sendall(encode(args))
                found.append(replies.read())
            s.close()
        finally:
            process.send_signal(signal.SIGKILL)
            process.wait()
        return found, process.stderr.read().decode()

    def files(self):
        return {p.name: p.read_bytes() for p in self.log.parent.iterdir()}


def text(value):
    return (b"$", value)


GONE = [b"XGROUP", b"CREATECONSUMER", b"x y", b"g", b"d"]


def refused(server, folder):
    frames = [[entry(b"SET", b"keep", b"1")],
              [entry(b"XGROUP", b"CREATE", b"x y", b"g", b"0", b"MKSTREAM"), entry(b"DEL", b"x y"), entry(*GONE), entry(b"SET", b"beside", b"2")],
              [entry(b"SADD", b"s", b"m"), entry(b"SADD", b"x y", b"m")], [entry(b"SET", b"after", b"3")]]
    data, places = written(frames)
    case = Case(server, folder, data)
    line = f"serve: log: byte {places[1][2]}: xgroup createconsumer x\\x20y: -".lower()
    for more, status in (((), 2), (("--log-check", "yes"), 1)):
        before = os.stat(case.log).st_mtime_ns
        code, said = case.run(*more)
        assert code == status and said.lower().startswith(line), (code, said)
        assert case.files() == {"log": data} and os.stat(case.log).st_mtime_ns == before
    assert "8 entries, 1 refused, 1 later with the same first key" in said, said
    keys = [[b"GET", b"keep"], [b"GET", b"beside"], [b"GET", b"after"], [b"SCARD", b"s"], [b"SCARD", b"x y"]]
    for way, want in (("skip", [text(b"1"), text(b"2"), text(b"3"), b":1", b":1"]), ("cut", [text(b"1"), None, None, b":0", b":0"])):
        case.log.write_bytes(data)
        code, said = case.run("--log-repair", way)
        number = 1 + (way == "cut")
        assert code == 0 and f"log.before-{number}" in said, (code, said)
        assert case.files()[f"log.before-{number}"] == data
        assert case.run("--log-check", "yes")[0] == 0
        assert case.ask(*keys) == (want, ""), way
    assert len(case.files()) == 3


def elsewhere(server, folder):
    for kind in (0x11, 0x15, 0x21):
        other = entry(b"SET", b"other", b"2") if kind % 16 == 1 else entry(b"SADD", b"other", b"2")
        data, _ = written([[entry(b"SET", b"keep", b"1")], [bytes([kind]) + other[1:], entry(b"SET", b"after", b"3")]])
        case = Case(server, folder, data)
        for more in ((), ("--log-check", "yes"), ("--log-repair", "skip"), ("--log-repair", "cut")):
            code, said = case.run(*more)
            assert code != 0 and case.files() == {"log": data}, (kind, more, code, said)


def crowded(server, folder):
    data, _ = written([[entry(b"SET", b"keep", b"1")], [entry(b"SET", b"wide", b"x" * 3000)]])
    case = Case(server, folder, data)
    line = "serve: the log needs more memory than maxmemory, load it with more\n"
    for more in (("--log-check", "yes"), ("--log-repair", "skip"), ("--log-repair", "cut")):
        code, said = case.run("--maxmemory", "65536", *more)
        assert code == 0 and said.startswith(line) and "2 entries, 0 refused" in said, (more, code, said)
        if more[0] == "--log-check":
            assert case.files() == {"log": data}
    assert case.ask([b"STRLEN", b"wide"], [b"GET", b"keep"]) == ([b":3000", text(b"1")], "")


def broken(server, folder, rng):
    frames = [[entry(b"SET", b"k%d" % i, b"v" * rng.randrange(40)) for _ in range(1 + i % 3)] for i in range(40)]
    data, places = written(frames)
    starts = [p[0] - 24 for p in places] + [len(data)]
    case, kept = Case(server, folder, data), 0
    for _ in range(12):
        bad = rng.randrange(1, 40)
        change, at = bytearray(data), rng.randrange(starts[bad], starts[bad + 1])
        change[at] ^= 1 << rng.randrange(8)
        end = len(data)
        if rng.random() < 0.3:
            end, change = starts[bad] + 20, data[: starts[bad] + 20]
        case.log.write_bytes(change)
        before = case.files()
        good = bad + 1 + (at >= starts[bad + 1] - 8)
        whole = sum(len(f) for f in frames[good:]) if end == len(data) else 0
        line = f"serve: log: byte {starts[bad]}: the last {end - starts[bad]} bytes do not follow"
        line += f", with {whole} whole commands" if whole else ""
        code, said = case.run("--log-check", "yes")
        assert code == 1 and said.startswith(line + "\n"), (code, said, line)
        assert case.files() == before
        found, said = case.ask([b"DBSIZE"])
        kept += 1
        assert found == [b":%d" % bad] and said == f"{line}; moved to {case.log}.cut-{kept}\n", (found, said)
        assert case.files()[f"log.cut-{kept}"] == bytes(change[starts[bad] :])
        assert case.log.read_bytes()[: starts[bad]] == bytes(change[: starts[bad]])
        assert case.ask([b"DBSIZE"]) == ([b":%d" % bad], "")


def alone(server, folder):
    data, _ = written([[entry(b"SET", b"keep", b"1")]])
    case = Case(server, folder, data)
    for more in (("--log-check", "yes"), ("--log-repair", "skip"), ("--log-repair", "cut")):
        code, said = case.run("--appendonly", "no", *more)
        assert code == 2 and "need --appendonly yes" in said, (code, said)
    folder.chmod(0o500)
    try:
        case.log.write_bytes(data[:-5])
        code, said = case.run()
        assert code == 2 and case.files() == {"log": data[:-5]}, (code, said)
    finally:
        folder.chmod(0o700)
    data, places = written([[entry(b"SET", b"k%d" % i, b"v")] for i in range(20)])
    start, stop = places[5][0] - 24, places[15][0] - 24
    change = bytearray(head(stop)[0] + data[32:])
    change[start + 30] ^= 1
    case.log.write_bytes(change)
    code, said = case.run()
    assert code == 2 and f"byte {start}: the last {len(data) - start} bytes do not follow, with 14 whole" in said, said
    assert case.files() == {"log": bytes(change)}
    code, said = case.run("--log-repair", "skip")
    assert code == 0 and case.ask([b"DBSIZE"]) == ([b":5"], ""), (code, said)


def made_up(server, folder):
    frames = [[entry(b"SET", b"a", b"1")], [entry(b"SET", b"b", b"2")]]
    data, places = written(frames)
    start = places[1][0] - 24
    size = 6 << 20
    fake = b"".join(struct.pack("<QQ", size - at - 64, 1000 + at) for at in range(0, size - 2048, 16)) + bytes(2048)
    case = Case(server, folder, data[:start] + b"\0" * 32 + fake)
    before = time.monotonic()
    found, said = case.ask([b"DBSIZE"])
    assert found == [b":1"] and "with at least 0 whole commands" in said and time.monotonic() - before < 10, said


def main():
    options = argparse.ArgumentParser()
    options.add_argument("server")
    options.add_argument("--seed", type=int, default=1)
    options = options.parse_args()
    constants()
    for test in (refused, elsewhere, crowded, alone, made_up, lambda *a: broken(*a, random.Random(options.seed))):
        with tempfile.TemporaryDirectory() as folder:
            test(options.server, Path(folder))
    print("refused entries, too little memory and broken places are told and mended")


if __name__ == "__main__":
    main()
