import argparse
import random
import sys
import tempfile
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

import cache
import containers
from storm import Line, Side, counts, plain


def moments(ask):
    found, now = {}, time.time() * 1000
    for (name, group, one), _ in counts(ask).items():
        reply = ask([b"XPENDING", name, group, one, one, b"1"])
        found[name, group, one] = now - int(reply[0][2][1:])
        now = time.time() * 1000
    return found


def history(rng):
    name = rng.choice([b"x1", b"x2", b"x3", b"x4"])
    way = rng.choice([[], [], [b"COUNT", b"%d" % rng.choice([1, 2, 5])]])
    first = rng.choice([b"0", b"0", b"1-1", b"5", b"20-0"])
    group, peer = rng.choice([b"g", b"h"]), rng.choice([b"c1", b"c2"])
    return [b"XREADGROUP", b"GROUP", group, peer, *way, b"STREAMS", name, first]


def asked(rng):
    if rng.random() < 0.25:
        return history(rng)
    if rng.random() < 0.35:
        return [*history(rng)[:-1], b">"]
    while True:
        args = containers.request_group(rng) if rng.random() < 0.4 else added(rng)
        words = [x.upper() for x in args]
        if not {b"BLOCK", b"DESTROY", b"DELCONSUMER"} & {*words}:
            return args


def added(rng):
    name = rng.choice([b"x1", b"x2", b"x3", b"x4"])
    if rng.random() < 0.05:
        return [b"XTRIM", name, b"MAXLEN", b"%d" % rng.randrange(5, 60)]
    return [b"XADD", name, b"*", b"field", b"value"]


def equal(before, after, late, what):
    assert before[0] == after[0], (
        what,
        [
            (k, before[0].get(k), after[0].get(k))
            for k in {**before[0], **after[0]}
            if before[0].get(k) != after[0].get(k)
        ][:5],
    )
    for name, moment in before[1].items():
        assert abs(moment - after[1][name]) < late, (what, name, moment, after[1][name])


def run(server, seed, count, work):
    rng = random.Random(seed)
    port, log = cache.unused(), Path(work) / f"{seed}.log"
    side = Side(
        [server, "--port", port, "--appendonly", "yes", "--appendfilename", log], port
    )
    marks = raised = 0
    try:
        line = Line(side)
        for name in (b"x1", b"x2", b"x3", b"x4"):
            for group in (b"g", b"h"):
                line.ask([b"XGROUP", b"CREATE", name, group, b"0", b"MKSTREAM"])
        for turn in range(3):
            for _ in range(count):
                args = asked(rng)
                sure = (
                    args[0] == b"XREADGROUP"
                    and args[-1] != b">"
                    and b"CLAIM" not in args
                )
                old = plain(line.ask([b"INFO", b"persistence"])) if sure else b""
                reply = line.ask(args)
                if sure and isinstance(reply, list):
                    shown = any(
                        x[1] != b"*-1" and x[1] is not None for _, y in reply for x in y
                    )
                    new = plain(line.ask([b"INFO", b"persistence"]))
                    grew = size(new) > size(old)
                    raised += shown
                    if shown:
                        assert grew, ("no entry", args, reply)
            if turn == 1:
                line.ask([b"BGREWRITEAOF"])
            before = counts(line.ask), moments(line.ask)
            marks += len(before[0])
            line.close()
            side.kill()
            side.start()
            line = Line(side)
            equal(before, (counts(line.ask), moments(line.ask)), 500, (seed, turn))
        line.close()
    finally:
        side.kill()
    return marks, raised


def size(text):
    return int(text.split(b"rdb_changes_since_last_save:")[1].split(b"\r")[0])


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("server")
    parser.add_argument("--count", type=int, default=2000)
    parser.add_argument("--seeds", type=int, default=4)
    options = parser.parse_args()
    marks = raised = 0
    with tempfile.TemporaryDirectory() as work:
        for seed in range(options.seeds):
            a, b = run(options.server, seed, options.count, work)
            marks, raised = marks + a, raised + b
    assert marks > 500 and raised > 500, (marks, raised)
    print(
        f"{raised} readings of the own history, {marks} pending messages keep count and time"
    )


if __name__ == "__main__":
    main()
