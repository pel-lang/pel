import argparse
import random
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from cache import Replies, Server, encode, unused


def plain(value):
    return value[1] if isinstance(value, tuple) else value


def told(reply):
    found = []
    for group in reply if isinstance(reply, list) else []:
        parts = dict(zip(map(plain, group[::2]), map(plain, group[1::2])))
        found.append(
            [parts[x] for x in (b"name", b"last-delivered-id", b"entries-read", b"lag")]
        )
    return found


def command(rng, last):
    group, place = rng.choice("gh"), rng.randrange(last + 2)
    kind = rng.random()
    if kind < 0.3:
        return f"XADD x {last + rng.randrange(1, 4)}-0 a b"
    if kind < 0.45:
        return f"XDEL x {place}"
    if kind < 0.5:
        return f"XTRIM x MAXLEN = {rng.randrange(6)}"
    if kind < 0.53:
        return f"XTRIM x MINID = {place}"
    if kind < 0.55:
        return (
            f"XSETID x {last + 1} ENTRIESADDED {rng.randrange(90)} MAXDELETEDID {place}"
        )
    if kind < 0.63:
        read = rng.choice(["", "", f" ENTRIESREAD {rng.randrange(9)}"])
        return f"XGROUP CREATE x {group} {rng.choice([0, place, '$'])}{read}"
    if kind < 0.68:
        read = rng.choice(["", f" ENTRIESREAD {rng.randrange(9)}"])
        return f"XGROUP SETID x {group} {rng.choice([0, place, '$'])}{read}"
    if kind < 0.7:
        return f"XGROUP DESTROY x {group}"
    if kind < 0.71:
        return "DEL x"
    silent = rng.choice(["", " NOACK"])
    return f"XREADGROUP GROUP {group} c COUNT {rng.randrange(1, 5)}{silent} STREAMS x >"


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("server")
    parser.add_argument("--count", type=int, default=20000)
    parser.add_argument("--seed", type=int, default=1)
    options = parser.parse_args()
    rng, sides = random.Random(options.seed), []
    for words in ([options.server], ["redis-server", "--save", ""]):
        port = unused()
        server = Server([*words, "--port", str(port)], port)
        line = server.connect()
        sides.append((server, line, Replies(line)))

    def ask(*args):
        out = []
        for _, line, replies in sides:
            line.sendall(encode([x.encode() for x in args]))
            out.append(replies.read())
        return out

    last, done, checked = 0, [], 0
    for _ in range(options.count):
        words = command(rng, last)
        done.append(words)
        a, b = ask(*words.split())
        assert a == b, (done[-30:], a, b)
        a, b = ask("XINFO", "STREAM", "x")
        if isinstance(b, list):
            last = int(plain(b[7]).split(b"-")[0])
        else:
            last, done = 0, []
        a, b = map(told, ask("XINFO", "GROUPS", "x"))
        assert a == b, (done[-30:], a, b)
        checked += len(b)
    for server, line, _ in sides:
        line.close()
        server.close()
    print(f"{options.count} commands, the counters of {checked} groups agree")


if __name__ == "__main__":
    main()
