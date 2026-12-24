import argparse
import collections
import contextlib
import os
import random
import resource
import signal
import socket
import subprocess
import sys
import tempfile
import threading
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from storm import Line

SPREAD = 500
FREE = resource.RLIM_INFINITY


def free_port():
    with socket.socket() as found:
        found.bind(("127.0.0.1", 0))
        return found.getsockname()[1]


class Server:
    def __init__(self, exe, work, extra=()):
        self.exe, self.port = exe, free_port()
        self.log, self.said = Path(work) / "cache.log", Path(work) / "said"
        self.extra = extra
        self.start("yes")

    def start(self, logged="yes"):
        command = [
            self.exe,
            "--port",
            self.port,
            "--appendonly",
            logged,
            "--appendfilename",
            self.log,
            *self.extra,
        ]
        self.said.write_bytes(b"")
        with self.said.open("wb") as out:
            self.process = subprocess.Popen(
                [str(x) for x in command], stdout=out, stderr=out, restore_signals=False
            )
        for _ in range(3000):
            with contextlib.suppress(OSError, EOFError):
                line = Line(self)
                if line.ask([b"PING"]) == b"+PONG":
                    return line
            if self.process.poll() is not None:
                raise AssertionError(
                    f"no start: {self.process.returncode} {self.said.read_bytes()!r}"
                )
            time.sleep(0.01)
        raise AssertionError("no answer after the start")

    def connect(self):
        return socket.create_connection(("127.0.0.1", self.port), 20)

    def kill(self):
        self.process.kill()
        self.process.wait()

    def room(self, size):
        resource.prlimit(self.process.pid, resource.RLIMIT_FSIZE, (size, FREE))


class Writer(threading.Thread):
    def __init__(self, server, first):
        super().__init__(daemon=True)
        self.line, self.sent, self.done = Line(server), first, first
        self.stopped, self.refused = False, None
        self.start()

    def run(self):
        with contextlib.suppress(OSError, EOFError):
            while not self.stopped:
                self.sent += 1
                got = self.line.ask([b"RPUSH", b"queue", b"%d" % self.sent])
                if got[:1] != b":":
                    self.refused = got
                    return
                self.done = self.sent

    def stop(self):
        self.stopped = True
        self.join(20)
        assert not self.is_alive(), "a writer waits for ever"
        self.line.close()


class Round:
    def __init__(self, options, rng, work, counts):
        self.rng, self.counts, self.options = rng, counts, options
        self.server = Server(options.server, work)
        self.line = Line(self.server)
        self.version, self.last = 0, 0
        for i in range(options.bulk):
            pairs = [
                x
                for k in range(500)
                for x in (b"bulk:%d:%d" % (i, k), b"%d" % rng.randrange(10**12))
            ]
            assert self.line.ask([b"MSET", *pairs]) == b"+OK"
            fields = [
                x for k in range(100) for x in (b"f%d" % k, b"v" * rng.randrange(60))
            ]
            self.line.ask([b"HSET", b"hash:%d" % i, *fields])
        self.keys = options.bulk * 501 + SPREAD
        self.renew()

    def renew(self):
        self.version += 1
        pairs = [
            x for k in range(SPREAD) for x in (b"spread:%d" % k, b"%d" % self.version)
        ]
        assert self.line.ask([b"MSET", *pairs]) == b"+OK"

    def found(self):
        values = self.line.ask([b"MGET", *[b"spread:%d" % k for k in range(SPREAD)]])
        values = {int(x[1]) if x else 0 for x in values}
        assert len(values) == 1, f"parts of several states: {sorted(values)}"
        queue = [int(x[1]) for x in self.line.ask([b"LRANGE", b"queue", b"0", b"-1"])]
        first = queue[0] if queue else 1
        assert queue == list(range(first, first + len(queue))), (
            f"a hole in the queue: {queue[:5]} .. {queue[-5:]}"
        )
        size = int(self.line.ask([b"DBSIZE"])[1:]) - (1 if queue else 0)
        assert size == self.keys, f"{size} keys instead of {self.keys}"
        return values.pop(), queue[-1] if queue else 0

    def again(self):
        self.line.close()
        self.server.kill()
        self.counts["kills"] += 1
        self.line = self.server.start()
        return self.found()

    def turn(self, way):
        return self.line.ask([b"CONFIG", b"SET", b"appendonly", way])

    def fresh(self):
        self.line.ask([b"DEL", b"queue"])
        self.last = 0

    def kill_on(self):
        self.fresh()
        old = self.version
        assert self.turn(b"no") == b"+OK"
        self.renew()
        writer = Writer(self.server, 0)
        time.sleep(self.rng.random() * 0.02)
        self.line.send([b"CONFIG", b"SET", b"appendonly", b"yes"])
        time.sleep(self.rng.random() ** 2 * self.options.pause)
        self.server.kill()
        self.counts["kills"] += 1
        done = False
        with contextlib.suppress(OSError, EOFError):
            done = self.line.replies.read() == b"+OK"
        writer.stop()
        self.line.close()
        self.line = self.server.start()
        state, last = self.found()
        self.counts[
            "yes, answered"
            if done
            else "yes, new state"
            if state == self.version
            else "yes, old state"
        ] += 1
        if done:
            assert state == self.version, (
                f"state {state} instead of {self.version} after OK"
            )
            assert writer.done <= last <= writer.sent, (
                f"queue to {last}, confirmed {writer.done}"
            )
        else:
            assert state in (old, self.version), (
                f"state {state}, neither {old} nor {self.version}"
            )
            assert state != old or last == 0, f"the old state with a queue to {last}"
        self.version = state

    def kill_off(self):
        self.fresh()
        self.renew()
        writer = Writer(self.server, 0)
        time.sleep(self.rng.random() * 0.02)
        least = writer.done
        self.line.send([b"CONFIG", b"SET", b"appendonly", b"no"])
        time.sleep(self.rng.random() ** 2 * 0.02)
        self.server.kill()
        self.counts["kills"] += 1
        self.counts["no"] += 1
        writer.stop()
        self.line.close()
        self.line = self.server.start()
        state, last = self.found()
        assert state == self.version, f"state {state} instead of {self.version}"
        assert least <= last <= writer.sent, f"queue to {last}, confirmed {least}"

    def full(self, act):
        self.fresh()
        self.renew()
        size = self.server.log.stat().st_size
        writer = Writer(self.server, 0)
        time.sleep(self.rng.random() * 0.01)
        if act:
            assert self.line.ask([b"BGREWRITEAOF"])[:1] == b"+"
            size = self.rng.choice([size, size // 2, 5000])
        self.server.room(size + self.rng.randrange(3000))
        for _ in range(200):
            if self.server.process.poll() is not None or writer.refused:
                break
            time.sleep(0.01)
        alive = False
        with contextlib.suppress(OSError, EOFError):
            alive = self.line.ask([b"PING"]) == b"+PONG"
            self.server.room(FREE)
        if alive:
            self.counts["full, went on"] += 1
            self.server.kill()
            self.counts["kills"] += 1
        else:
            code = self.server.process.wait(20)
            said = self.server.said.read_bytes()
            self.counts[f"full, ended {code} {said.decode().strip()[:80]}"] += 1
            assert code == 2, f"ended with {code} {said!r}"
            texts = (b": the disk is full\n", b": the file is too large\n")
            assert said.endswith(texts), f"ended with {code} {said!r}"
        writer.stop()
        self.line.close()
        self.line = self.server.start()
        state, last = self.found()
        assert state == self.version, f"state {state} instead of {self.version}"
        assert writer.done <= last <= writer.sent, (
            f"queue to {last}, confirmed {writer.done}, sent {writer.sent}"
        )

    def full_on(self):
        self.fresh()
        old = self.version
        assert self.turn(b"no") == b"+OK"
        self.renew()
        self.server.room(self.rng.randrange(20000 * self.options.bulk))
        got = self.turn(b"yes")
        self.counts[f"full, yes: {got.decode()[:90]}"] += 1
        assert got[:4] == b"-ERR", f"yes on a full disk: {got!r}"
        assert self.found() == (self.version, 0)
        self.server.room(FREE)
        if self.rng.random() < 0.5:
            state, _ = self.again()
            assert state == old, f"state {state} instead of {old}"
            self.version = old
            return
        assert self.turn(b"yes") == b"+OK"
        state, _ = self.again()
        assert state == self.version, (
            f"state {state} instead of {self.version} after a second yes"
        )

    def run(self, until):
        acts = [self.kill_on, self.kill_off]
        if hasattr(resource, "prlimit"):
            acts += [self.full_on, lambda: self.full(False), lambda: self.full(True)]
        while time.time() < until:
            self.rng.choice(acts)()
            self.counts["rounds"] += 1


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("server")
    parser.add_argument("--seconds", type=float, default=10)
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--bulk", type=int, default=100)
    parser.add_argument("--pause", type=float, default=0.05)
    parser.add_argument("--work")
    options = parser.parse_args()
    signal.signal(signal.SIGXFSZ, signal.SIG_IGN)
    counts = collections.Counter()
    with tempfile.TemporaryDirectory(dir=options.work) as work:
        one = Round(options, random.Random(options.seed), work, counts)
        try:
            one.run(time.time() + options.seconds)
        except AssertionError:
            print("log:", os.listdir(work), "said:", one.server.said.read_bytes())
            raise
        finally:
            one.server.kill()
            print(options.seed, dict(counts))


if __name__ == "__main__":
    main()
