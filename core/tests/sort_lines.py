import os
from pathlib import Path
import random
import resource
import subprocess
import sys
import tempfile


SEED = 719433
USAGE = b"usage: sort_lines [-u] [--] FILE\n"
INPUT = b"sort_lines: cannot open, size, read or close input\n"
OUTPUT = b"sort_lines: cannot write output\n"
MEMORY = b"sort_lines: cannot allocate or release memory\n"


def reference(text, unique):
    rows = text.split(b"\n")
    if not rows[-1]:
        rows.pop()
    if unique:
        rows = set(rows)
    return b"\n".join(sorted(rows)) + (b"\n" if rows else b"")


def compare(tool, path, text, *args):
    path.write_bytes(text)
    for mode in ([], ["-u"]):
        expected = reference(text, bool(mode))
        result = subprocess.run(
            [tool, *mode, *args, path.name], cwd=path.parent, capture_output=True, timeout=30
        )
        if result.returncode or result.stderr:
            raise AssertionError((SEED, mode, len(text), result.returncode, result.stderr))
        if result.stdout != expected:
            at = next(
                (i for i, (a, b) in enumerate(zip(result.stdout, expected)) if a != b),
                min(len(result.stdout), len(expected)),
            )
            raise AssertionError(
                (SEED, mode, len(text), at, result.stdout[at : at + 48], expected[at : at + 48])
            )
    assert path.read_bytes() == text


def examples(tool, root):
    path = root / "line data"
    for text in (
        b"", b"\n", b"\n\n\n", b"single", b"single\n", b"z\nA\na\nA",
        b"\0\n\n\0\n\0\0\n\0\r\n\xff\n\x80\r\n\r\n",
        b"abc\nabc\0\nabc\r\nabc\nab\nabc\0",
        b"\n".join(bytes([i]) for i in reversed(range(256)) if i != 10),
        b"\n".join(b"x" * n for n in (2048, 1, 2047, 2049, 2048, 0, 4096, 4095, 4097)),
    ):
        compare(tool, path, text)
    compare(tool, root / "-u", b"c\nb\nb", "--")
    prefix = b"prefix" * 180000
    compare(tool, path, b"\n".join(prefix + part for part in (b"\xff", b"", b"\0", b"", b"a")))
    compare(tool, path, b"zzz\n" + b"M" * ((17 << 20) + 13) + b"\nfirst\nz\nzzz")
    compare(tool, path, b"\n" * 65537)
    numbered = [f"{i:06d}".encode() for i in range(16385)]
    compare(tool, path, b"\n".join(numbered))
    compare(tool, path, b"\n".join(reversed(numbered)) + b"\n")


def survey(tool, root):
    rng = random.Random(SEED)
    path = root / "random"
    repeated = [rng.randbytes(i).replace(b"\n", b"\x00") for i in range(128)]
    cases = count = 0
    for k in (1, 2, 3, 4, 7, 10, 16):
        for n in (2**k - 1, 2**k, 2**k + 1):
            lines = [
                rng.choice(repeated) if rng.randrange(3) == 0
                else rng.randbytes(rng.randrange(1, 78)).replace(b"\n", b"\xff")
                for _ in range(n)
            ]
            text = b"\n".join(lines)
            if not lines[-1] or rng.getrandbits(1):
                text += b"\n"
            compare(tool, path, text)
            count += n
            cases += 1
    assert count >= 190000 and cases >= 20
    print(f"sort_lines seed {SEED}, {count} random records in {cases} files, both modes")


def limit_memory():
    hard = resource.getrlimit(resource.RLIMIT_AS)[1]
    limit = 1 << 39 if hard == resource.RLIM_INFINITY else min(hard, 1 << 39)
    resource.setrlimit(resource.RLIMIT_AS, (limit, limit))


def errors(tool, root):
    def reject(args, code, message, **options):
        result = subprocess.run(
            [tool, *args], cwd=root, capture_output=True, timeout=10, **options
        )
        assert (result.returncode, result.stdout, result.stderr) == (code, b"", message), (
            args, result.returncode, result.stdout[:32], result.stderr,
        )

    for args in ([], ["-u"], ["--"], ["-u", "--"], ["-x"], ["-u", "-u"], ["a", "b"], [""]):
        reject(args, 2, USAGE)
    reject(["missing"], 1, INPUT)
    reject([root], 1, INPUT)
    fifo = root / "fifo"
    os.mkfifo(fifo)
    open_pipe = os.open(fifo, os.O_RDWR | os.O_NONBLOCK)
    try:
        reject([fifo], 1, INPUT)
    finally:
        os.close(open_pipe)
    path = root / "output"
    with open(os.devnull, "rb") as sink:
        for data in (b"b\na", b"x" * 8192):
            path.write_bytes(data)
            result = subprocess.run(
                [tool, path], stdout=sink, stderr=subprocess.PIPE, timeout=10
            )
            assert (result.returncode, result.stderr) == (1, OUTPUT)
    sparse = root / "too-large"
    with sparse.open("wb") as f:
        f.truncate(1 << 40)
    reject([sparse], 1, MEMORY, preexec_fn=limit_memory)


if __name__ == "__main__":
    exe = Path(sys.argv[1]).resolve()
    with tempfile.TemporaryDirectory() as folder:
        work = Path(folder)
        examples(exe, work)
        survey(exe, work)
        errors(exe, work)
