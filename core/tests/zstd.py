import random
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

SIZES = (0, 1, 6, 100, 1023, 5000, 131071, 131072, 131073, 700000)
LARGE = (5000000, 20000000)
LEVELS = ("-1", "-3", "-7", "-12", "-19", "--fast=1", "--fast=20", "-3 --long=24")
SWITCHES = ("--no-check", "--no-content-size", "--no-compress-literals", "--rsyncable")


def texts(rng, size):
    words = [rng.randbytes(rng.randrange(2, 9)) for _ in range(300)]
    yield bytes(size)
    yield rng.randbytes(size)
    yield b"".join(rng.choices(words, k=size // 2 + 1))[:size]
    mixed = bytearray(b"".join(rng.choices(words[:20], k=size // 2 + 1))[:size])
    for _ in range(size // 50):
        mixed[rng.randrange(size)] = rng.randrange(256)
    yield bytes(mixed)


def run(command, data):
    done = subprocess.run(command, input=data, capture_output=True)
    return done.returncode, done.stdout


def pack(zstd, folder, data, options):
    source, made = folder / "source", folder / "made.zst"
    source.write_bytes(data)
    subprocess.run([zstd, "-qf", *options, source, "-o", made], check=True)
    return made


def round_trips(tool, zstd, folder, rng):
    count = 0
    for size in SIZES + LARGE:
        for data in texts(rng, size):
            for _ in range(1 if size in LARGE else 4):
                levels = LEVELS if size < 1000000 else ("-1", "-3", "-3 --long=24")
                options = rng.choice(levels).split()
                options += [s for s in SWITCHES if rng.random() < 0.3]
                made = pack(zstd, folder, data, options)
                into = folder / "out"
                given = ((made.read_bytes(), []), (None, [made]), (None, ["-f", made, into]))
                for text, names in given:
                    status, back = run([tool, *names], text)
                    if into in names:
                        back = into.read_bytes()
                    if status or back != data:
                        sys.exit(f"{size} bytes with {options}: status {status}")
                    count += 1
    return count


def dictionaries(tool, zstd, folder, rng, rounds):
    words = [rng.randbytes(rng.randrange(3, 12)) for _ in range(400)]
    samples = []
    for k in range(400):
        samples.append(folder / f"sample{k}")
        samples[-1].write_bytes(b"".join(rng.choices(words, k=rng.randrange(20, 200))))
    trained, plain = folder / "trained", folder / "plain"
    train = [zstd, "-qf", "--train", *samples, "-o", trained, "--maxdict=20000"]
    subprocess.run(train, check=True, capture_output=True)
    plain.write_bytes(b"".join(words) * 3)
    for k in range(rounds):
        book, other = rng.sample((trained, plain), 2)
        data = b"".join(rng.choices(words, k=rng.choice((3, 100, 4000, 60000))))
        options = ["-D", book, rng.choice(("-1", "-3", "-19", "--fast=3"))]
        first = pack(zstd, folder, data, options).read_bytes()
        both = first + pack(zstd, folder, data[::-1], options).read_bytes()
        if run([tool, "-D", book], both) != (0, data + data[::-1]):
            sys.exit(f"dictionary, round {k}, {options[1:]}")
        if book == trained and run([tool, "-D", other], both) != (1, b""):
            sys.exit(f"wrong dictionary accepted, round {k}")
    for cut in range(9, len(trained.read_bytes()), 997):
        torn = folder / "torn"
        torn.write_bytes(trained.read_bytes()[:cut])
        mine = run([tool, "-D", torn], both)[0]
        if mine not in (0, 1, 2):
            sys.exit(f"dictionary cut at {cut}: status {mine}")
    return rounds


def damaged(tool, zstd, folder, rng, rounds):
    same = 0
    for k in range(rounds):
        data = rng.choice(list(texts(rng, rng.choice((300, 5000, 200000)))))
        whole = bytearray(pack(zstd, folder, data, ["-3"]).read_bytes())
        if rng.random() < 0.5:
            whole = whole[: rng.randrange(1, len(whole))]
        else:
            whole[rng.randrange(len(whole))] ^= 1 << rng.randrange(8)
        mine, other = run([tool], bytes(whole)), run([zstd, "-qdc"], bytes(whole))
        if (mine[0] == 0) != (other[0] == 0) or (mine[0] == 0 and mine[1] != other[1]):
            (folder.parent / "zstd-differs").write_bytes(whole)
            sys.exit(f"damaged input, round {k}: {mine[0]} and {other[0]}")
        same += 1
    return same


def compare(tool, rounds=60, seed=8878):
    zstd = shutil.which("zstd")
    rng = random.Random(seed)
    with tempfile.TemporaryDirectory() as name:
        folder = Path(name)
        parts = [pack(zstd, folder, p, o).read_bytes() for p, o in ((b"a", []), (b"", []), (b"b" * 999, ["-19"]))]
        if run([tool], b"".join(parts)) != (0, b"a" + b"b" * 999):
            sys.exit("several frames")
        count = round_trips(tool, zstd, folder, rng)
        count += dictionaries(tool, zstd, folder, rng, rounds)
        return count, damaged(tool, zstd, folder, rng, 3 * rounds)


if __name__ == "__main__":
    if not shutil.which("zstd"):
        sys.exit("zstd is not installed")
    print(*compare(Path(sys.argv[1]).resolve(), *map(int, sys.argv[2:])), "cases")
