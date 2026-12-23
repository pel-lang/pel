import random
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

SIZES = (0, 1, 5, 12, 13, 64, 65, 1000, 4096, 65535, 65536, 65537, 200000, 1 << 20)
LARGE = ((4 << 20) - 1, 4 << 20, (4 << 20) + 1, (8 << 20) + 5, 20000000)
LEVELS = ("-1", "-3", "-9", "-12", "--fast=9")
BLOCKS = ("-B4", "-B5", "-B6", "-B7", "-B32", "-B1000", "-B65537")
OWN = tuple(f"-{n}" for n in range(1, 13))
BOOKS = (1, 10, 5000, 65535, 65536, 100000)
SWITCHES = ("-BD", "-BX", "--no-frame-crc", "--content-size")


def texts(rng, size):
    words = [rng.randbytes(rng.randrange(2, 9)) for _ in range(300)]
    yield bytes(size)
    yield rng.randbytes(size)
    yield b"".join(rng.choices(words, k=size // 2 + 1))[:size]
    unit = rng.randbytes(rng.randrange(1, 20))
    yield (unit * (size // len(unit) + 1))[:size]
    mixed = bytearray(b"".join(rng.choices(words[:20], k=size // 2 + 1))[:size])
    for _ in range(size // 100):
        mixed[rng.randrange(size)] = rng.randrange(256)
    yield bytes(mixed)


def run(tool, data):
    done = subprocess.run(tool, input=data, capture_output=True)
    return done.returncode, done.stdout


def pack(lz4, folder, data, options):
    source, made = folder / "source", folder / "made.lz4"
    source.write_bytes(data)
    for more in ([], ["-B5"]):
        command = [lz4, "-qf", *options, *more, source, made]
        done = subprocess.run(command, capture_output=True)
        if b"dstMaxSize_tooSmall" not in done.stderr:
            break
    if done.returncode:
        sys.exit(f"lz4 failed on {len(data)} bytes: {done.stderr.decode()}")
    return made


def round_trips(tool, lz4, folder, rng):
    count = 0
    for size in SIZES + LARGE:
        for data in texts(rng, size):
            for _ in range(1 if size in LARGE else 5):
                options = [rng.choice(LEVELS if size not in LARGE else LEVELS[:2])]
                options += [rng.choice(BLOCKS[:4] if size > 100000 else BLOCKS)]
                options += [s for s in SWITCHES if rng.random() < 0.5]
                if not rng.randrange(6):
                    options = ["-l", options[0]]
                made = pack(lz4, folder, data, options)
                for given in ((None, ["-d", made]), (made.read_bytes(), ["-d"])):
                    if run([tool, *given[1]], given[0]) != (0, data):
                        sys.exit(f"{size} bytes with {options}")
                    count += 1
                options = [rng.choice(OWN), rng.choice(BLOCKS[:4])]
                options += [s for s in SWITCHES if rng.random() < 0.5]
                own = folder / "own.lz4"
                status, text = run([tool, "-z", *options], data)
                named = run([tool, "-f", *options, folder / "source", own], None)
                if (status, *named) != (0, 0, b""):
                    sys.exit(f"{size} bytes, status {status} {named[0]} with {options}")
                for given in ((text, ["-d"]), (None, ["-d", own])):
                    for each in ([tool], [lz4, "-qqc"]):
                        if run([*each, *given[1]], given[0]) != (0, data):
                            sys.exit(f"{size} bytes packed with {options}, {each}")
                        count += 1
    return count


def dictionaries(tool, lz4, folder, rng, rounds):
    book, source, made = folder / "book", folder / "source", folder / "made.lz4"
    count = 0
    for _ in range(rounds):
        text = rng.choice(list(texts(rng, rng.choice(BOOKS))))
        parts = []
        for _ in range(rng.randrange(12)):
            at, size = rng.randrange(len(text)), rng.choice((9, 50, 3000, 60000))
            parts += [text[at : at + size], rng.randbytes(rng.randrange(20))]
        data = b"".join(parts) * rng.choice((1, 1, 1, 9))
        book.write_bytes(text)
        source.write_bytes(data)
        options = [rng.choice(BLOCKS[:4]), "-D", book]
        options += [s for s in SWITCHES if rng.random() < 0.5]
        for pack in ([tool, rng.choice(OWN)], [lz4, "-qq", rng.choice(LEVELS)]):
            done = subprocess.run([*pack, "-f", *options, source, made])
            for each in ([tool], [lz4, "-qqc"]):
                back = run([*each, "-d", "-D", book, made], None)
                if done.returncode or back != (0, data):
                    sys.exit(f"dictionary: {len(data)} bytes, {pack}, {options}, {each}")
                count += 1
        both = made.read_bytes() * 2
        if run([tool, "-d", "-D", book], both) != (0, data * 2):
            sys.exit(f"dictionary: two frames with {options}")
    return count


def damaged(tool, lz4, folder, rng, rounds):
    refused = agreed = 0
    kept = {"only here": 0, "only the library": 0}
    for _ in range(rounds):
        data = rng.choice(list(texts(rng, rng.choice(SIZES[:10]))))
        options = [rng.choice(LEVELS), rng.choice(BLOCKS)]
        options += [s for s in SWITCHES if rng.random() < 0.5]
        whole = bytearray(pack(lz4, folder, data, options).read_bytes())
        if rng.randrange(3):
            at = rng.randrange(min(len(whole), rng.choice((20, len(whole)))))
            whole[at] ^= 1 << rng.randrange(8)
        else:
            del whole[rng.randrange(len(whole)) :]
        mine, other = run([tool, "-d"], bytes(whole)), run([lz4, "-qqdc"], bytes(whole))
        if mine[0] == 0 and other[0] == 0:
            if mine[1] != other[1]:
                sys.exit(f"other text with {options}: {whole[:100].hex()}")
            agreed += 1
        elif mine[0] == 1 and other[0] != 0:
            refused += 1
        elif mine[0] == 0:
            kept["only here"] += 1
        elif mine[0] == 1:
            kept["only the library"] += 1
        else:
            sys.exit(f"status {mine[0]} with {options}")
    return refused, agreed, kept


def compare(tool, seed=1, rounds=400):
    lz4 = shutil.which("lz4")
    rng = random.Random(seed)
    with tempfile.TemporaryDirectory() as folder:
        folder = Path(folder)
        parts = [rng.randbytes(9), bytes(70000), b"abc" * 9]
        files = [pack(lz4, folder, p, o).read_bytes() for p, o in zip(parts, (["-BD"], [], ["-B4"]))]
        files.insert(1, bytes.fromhex("5a2a4d1803000000616263"))
        if run([tool, "-d"], b"".join(files)) != (0, b"".join(parts)):
            sys.exit("several frames")
        count = round_trips(tool, lz4, folder, rng)
        count += dictionaries(tool, lz4, folder, rng, 60)
        return count, damaged(tool, lz4, folder, rng, rounds)


if __name__ == "__main__":
    if not shutil.which("lz4"):
        sys.exit("lz4 is not installed")
    print(compare(*sys.argv[1:2], *map(int, sys.argv[2:])))
