import argparse
import random
import signal
import subprocess
import sys
import tempfile
import time
from pathlib import Path


def run(tool, file, *args, text=None):
    done = subprocess.run([tool, file, *args], input=text, capture_output=True, timeout=300)
    return done.returncode, done.stdout


def rows(text):
    return dict(line.split(b"\t", 1) for line in text.splitlines())


def killed(tool, file, rng, rounds):
    want, confirmed = [], 0
    for _ in range(rounds):
        every = rng.choice((1, 1, 3, 200))
        lines = [
            b"k%05d\t%s" % (rng.randrange(3000), rng.randbytes(rng.randrange(400)).hex().encode())
            for _ in range(rng.randrange(1, 4000 if every == 200 else 200))
        ]
        with tempfile.TemporaryFile() as given:
            given.write(b"\n".join(lines) + b"\n")
            given.seek(0)
            child = subprocess.Popen([tool, file, "load", str(every)], stdin=given, stdout=subprocess.PIPE)
            said = [
                child.stdout.readline()
                for _ in range(rng.randrange(len(lines) // every + 1))
            ]
            time.sleep(rng.random() * 0.02)
            child.send_signal(signal.SIGKILL)
            said = b"".join([*said, child.communicate()[0]]).split()
        sure = int(said[-1]) if said else 0
        status, text = run(tool, file, "scan")
        if status != 0 and not Path(file).exists():
            continue
        assert status == 0 and run(tool, file, "check")[0] == 0
        got = rows(text)
        steps = {sure, min(len(lines), sure + every - sure % every)}
        states = [rows(b"\n".join(want + lines[:n])) for n in steps]
        assert got in states, (len(got), sure, [len(s) for s in states])
        want = [k + b"\t" + v for k, v in got.items()]
        confirmed += sure
    return confirmed


def load_prefixes(tool, folder):
    prefix = b"b\told\n\t\nb\tnew\n\x00\t\xff\x00\t\r\n"
    expected = b"\t\n\x00\t\xff\x00\t\r\nb\tnew\n"
    file = folder / "complete"
    assert run(tool, file, "load", text=b"") == (0, b"0\n")
    assert run(tool, file, "load", "2", text=prefix) == (0, b"2\n4\n4\n")
    assert run(tool, file, "load", text=b"c\tlast\n") == (0, b"1\n")
    assert run(tool, file, "scan") == (0, expected + b"c\tlast\n")
    for i, bad in enumerate((b"missing tab\nlater\trow\n", b"cut\tshort", b"x" * 513 + b"\t\n")):
        file = folder / f"invalid-{i}"
        text = prefix + b"b\tpending\n" + bad
        done = subprocess.run([tool, file, "load", "2"], input=text, capture_output=True, timeout=60)
        assert (done.returncode, done.stdout) == (2, b"2\n4\n")
        assert done.stderr == b"key, value or line too long\n"
        assert run(tool, file, "scan") == (0, expected)
        assert run(tool, file, "check") == (0, b"")


def commands(tool, folder, rng):
    file = folder / "store"
    assert run(tool, file, "get", "a")[0] == 2
    assert run(tool, file, "put", "b", "two") == (0, b"")
    assert run(tool, file, "put", "a", "one") == (0, b"")
    assert run(tool, file, "put", "", "x" * 50000) == (0, b"")
    assert run(tool, file, "get", "") == (0, b"x" * 50000 + b"\n")
    assert run(tool, file, "del", "") == (0, b"")
    assert run(tool, file, "scan") == (0, b"a\tone\nb\ttwo\n")
    assert run(tool, file, "back") == (0, b"b\ttwo\na\tone\n")
    assert run(tool, file, "back", "b") == (0, b"a\tone\n")
    assert run(tool, file, "get", "c")[0] == 1 and run(tool, file, "del", "c")[0] == 1
    assert run(tool, file)[0] == 2 and run(tool, file, "take", "a")[0] == 2
    assert run(tool, file, "load", text=b"no tab\n")[0] == 2
    want = {b"%d" % rng.randrange(10**6): b"%d" % k for k in range(20000)}
    text = b"".join(k + b"\t" + v + b"\n" for k, v in want.items())
    assert run(tool, file, "load", "7000", text=text)[0] == 0
    want |= {b"a": b"one", b"b": b"two"}
    order = b"".join(k + b"\t" + want[k] + b"\n" for k in sorted(want))
    assert run(tool, file, "scan") == (0, order) and run(tool, file, "check") == (0, b"")
    wide = bytes(rng.choices(b"abcdefgh", k=300000))
    text = b"b\ttwo\nwide\t" + wide + b"\nmore\t" + wide[::-1] + b"\n"
    assert run(tool, file, "load", "1", text=text) == (0, b"1\n2\n3\n3\n")
    assert run(tool, file, "get", "wide") == (0, wide + b"\n")
    assert run(tool, file, "get", "more") == (0, wide[::-1] + b"\n")
    assert run(tool, file, "del", "wide")[0] == run(tool, file, "del", "more")[0] == 0
    assert run(tool, file, "scan") == (0, order) and run(tool, file, "check") == (0, b"")
    whole = file.read_bytes()
    file.write_bytes(whole[: len(whole) // 2])
    assert run(tool, file, "check")[0] == 2
    file.write_bytes(whole[:1000])
    assert run(tool, file, "scan") == (2, b"")
    file.write_bytes(b"")
    assert run(tool, file, "put", "a", "b")[0] == 2


def main():
    options = argparse.ArgumentParser()
    options.add_argument("tool")
    options.add_argument("--rounds", type=int, default=15)
    options.add_argument("--seed", type=int, default=1)
    options = options.parse_args()
    rng = random.Random(options.seed)
    with tempfile.TemporaryDirectory() as folder:
        folder = Path(folder)
        load_prefixes(options.tool, folder)
        commands(options.tool, folder, rng)
        print(killed(options.tool, folder / "killed", rng, options.rounds), "confirmed")


if __name__ == "__main__":
    sys.exit(main())
