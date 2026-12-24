import argparse
import random
import sys
import tempfile
import threading
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
import rdb
from cache import Replies, Server, unused


def plain(x):
    if isinstance(x, list):
        return [plain(y) for y in x]
    if isinstance(x, tuple):
        return x[1]
    if isinstance(x, bytes) and x[:1] == b":":
        return int(x[1:])
    if isinstance(x, bytes) and x[:1] == b"-":
        return RuntimeError(x.decode())
    return x[1:] if isinstance(x, bytes) else x


class Side:
    def __init__(self, server, log):
        port = unused()
        self.server = Server([server, "--port", str(port), "--memory", "1024", "--log", log], port)
        self.sock = self.server.connect()
        self.sock.settimeout(120)
        self.replies = Replies(self.sock)

    def raw(self, data, count):
        sender = threading.Thread(target=self.sock.sendall, args=(data,))
        sender.start()
        out = [plain(self.replies.read()) for _ in range(count)]
        sender.join()
        return out

    def __call__(self, *words):
        return self.raw(rdb.request(*words), 1)[0]


def value(ask, key, kind):
    if kind == b"string":
        return ask("GET", key)
    if kind == b"list":
        return ask("LRANGE", key, 0, -1)
    if kind == b"set":
        return sorted(ask("SMEMBERS", key))
    if kind == b"zset":
        return ask("ZRANGE", key, 0, -1, "WITHSCORES")
    if kind == b"stream":
        return rdb.told(ask, key, True), ask("XRANGE", key, "-", "+")
    pairs = ask("HGETALL", key)
    names = sorted(pairs[::2])
    times = ask("HPEXPIRETIME", key, "FIELDS", len(names), *names)
    return sorted(zip(pairs[::2], pairs[1::2], strict=True)), times


def everything(ask):
    out = {}
    for key in ask("KEYS", "*"):
        kind = ask("TYPE", key)
        out[key] = kind, ask("PEXPIRETIME", key), value(ask, key, kind)
    return out


def same(before, after, what):
    wrong = [k for k in before.keys() | after.keys() if before.get(k) != after.get(k)]
    for k in wrong[:3]:
        print(k[:60], str(before.get(k))[:300], str(after.get(k))[:300])
    assert not wrong, f"{what}: {len(wrong)} of {len(before)} keys differ"


def main():
    p = argparse.ArgumentParser()
    p.add_argument("server")
    p.add_argument("--seed", type=int, default=1)
    options = p.parse_args()
    with tempfile.TemporaryDirectory() as folder:
        log = Path(folder) / "log"
        ask = Side(options.server, str(log))
        try:
            rdb.fill(ask, random.Random(options.seed), 200)
            before = everything(ask)
            size = log.stat().st_size
            assert ask("DEBUG", "RELOAD") == b"OK"
            assert log.stat().st_size > size + 10000, "nothing was written again"
            same(before, everything(ask), "after DEBUG RELOAD")
            ask.server.process.kill()
            ask.server.process.wait()
            ask = Side(options.server, str(log))
            same(before, everything(ask), "after a restart")
        finally:
            ask.server.close()
    print(f"{len(before)} keys stay the same after DEBUG RELOAD and a restart")


if __name__ == "__main__":
    main()
