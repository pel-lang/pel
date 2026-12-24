import argparse
import random
import re
import signal
import sys
import tempfile
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
import cache
from storm import Line, Side

LIMIT = 0.4


def script(count):
    text = b"local n = 0 for i = 1, %d do n = n + 1 end return n" % count
    return [b"EVAL", text, b"0"]


def busy(lines, sent):
    first, second, other, *rest = lines
    begin = time.monotonic()
    first.ask(script(3000000))
    each = 3000000 / (time.monotonic() - begin)
    first.send(script(int(each * LIMIT / 2)))
    time.sleep(LIMIT / 10)
    for i, line in enumerate(rest):
        line.send([b"SET", b"order:%d" % (sent + i), b"x"])
    second.send(script(int(each * LIMIT * 5)))
    time.sleep(LIMIT * 2)
    for line in rest:
        line.send([b"PING"])
    told = other.ask([b"PING"])
    first.replies.read()
    second.replies.read()
    kept = [line.replies.read() for line in rest].count(b"+OK")
    for line in rest:
        line.replies.read()
    return kept, kept == len(rest) and told.startswith(b"-BUSY")


def run(tracer, server, how, rounds, work):
    log, port = Path(work).resolve() / f"{how}.log", cache.unused()
    command = [tracer, how, log, server, "--port", port, "--appendonly", "yes"]
    command += ["--appendfilename", log, "--appendfsync", how]
    command += ["--lua-time-limit", str(int(LIMIT * 1000))]
    side, rng, sent = Side(command, port), random.Random(5), 0
    try:
        lines = [Line(side) for _ in range(8)]
        waited = 0
        for _ in range(6):
            kept, met = busy(lines, sent)
            sent, waited = sent + kept, waited + met
        assert waited, "no reply waited for a script"
        for turn in range(rounds):
            sizes = [rng.choice((0, 1, 1, 2, 30)) for _ in lines]
            for line, n in zip(lines, sizes, strict=True):
                if n:
                    names = range(sent, sent + n)
                    value = b"x" * rng.choice((1, 100, 5000))
                    line.send(*([b"SET", b"order:%d" % i, value] for i in names))
                    sent += n
            for line, n in zip(lines, sizes, strict=True):
                for _ in range(n):
                    assert line.replies.read() == b"+OK"
            if turn % 50 == 49:
                lines[0].ask([b"BGREWRITEAOF"])
        side.process.send_signal(signal.SIGTERM)
        side.process.wait(60)
        text = side.ended()[1].decode()
        found = re.search(r"order: (\d+) entries, (\d+) replies, (\d+) syncs", text)
        assert found, text
        entries, replies, syncs = map(int, found.groups())
        assert entries >= replies == sent, text
        assert how != "always" or syncs >= rounds / 2, text
        print(f"{how}: {text.strip()}, {waited} rounds with a script")
    except (OSError, EOFError, AssertionError) as error:
        side.stop()
        raise SystemExit(f"{how}: {side.ended()[1].decode().strip()} {error}") from None
    finally:
        side.stop()


def main():
    options = argparse.ArgumentParser()
    options.add_argument("tracer")
    options.add_argument("server")
    options.add_argument("--rounds", type=int, default=300)
    options = options.parse_args()
    for how in ("always", "everysec", "no"):
        with tempfile.TemporaryDirectory() as work:
            run(options.tracer, options.server, how, options.rounds, work)


if __name__ == "__main__":
    main()
