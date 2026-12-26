import collections
import os
import random
import select
import subprocess
import sys


tool = sys.argv[1]
tiny = ("5", "72", "32")
normal = ("4103", "2097152", "1048576")
usage = b"usage: tally [MAX_KEYS MAX_BYTES MAX_LINE]\n"
failure = b"tally: cannot allocate or release memory\n"


def model(data):
    counts = collections.Counter()
    out = bytearray()
    lines = data.split(b"\n")
    if not lines[-1]:
        lines.pop()
    for key in lines:
        counts[key] += 1
        out.extend(str(counts[key]).encode() + b"\t" + key + b"\n")
    return bytes(out)


def check(args, data, error=b"", prefix=b""):
    done = subprocess.run([tool, *args], input=data, capture_output=True, timeout=15)
    code = 2 if error == usage else int(bool(error))
    assert (done.returncode, done.stderr) == (code, error), (data[:60], done.returncode, done.stderr)
    want = model(prefix if error else data)
    if done.stdout != want:
        raise AssertionError((data[:60], len(done.stdout), len(want), done.stdout[-80:], want[-80:]))


def streaming():
    with subprocess.Popen(
        [tool], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, bufsize=0
    ) as process:
        for piece, want in (
            (b"one\ntw", b"1\tone\n"),
            (b"o\none\n\0", b"1\ttwo\n2\tone\n"),
            (b"z\n\none", b"1\t\0z\n1\t\n"),
        ):
            process.stdin.write(piece)
            while want:
                assert select.select([process.stdout], [], [], 5)[0], piece
                got = process.stdout.read(len(want))
                assert got and want.startswith(got), (piece, got, want)
                want = want[len(got) :]
        out, errors = process.communicate(timeout=5)
        assert (process.returncode, out, errors) == (0, b"3\tone\n", b"")


def oversized():
    with subprocess.Popen(
        [tool, *tiny], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, bufsize=0
    ) as process:
        try:
            process.stdin.write(b"x" * 33)
            assert process.wait(timeout=5) == 1
            assert process.stdout.read() == b""
            assert process.stderr.read() == b"tally: line too long\n"
        finally:
            if process.poll() is None:
                process.kill()


def faults():
    reader, writer = os.pipe()
    try:
        done = subprocess.run([tool], stdin=writer, capture_output=True, timeout=5)
        assert (done.returncode, done.stdout, done.stderr) == (1, b"", b"tally: cannot read\n")
        done = subprocess.run([tool], input=b"ab\n", stdout=reader, stderr=subprocess.PIPE, timeout=5)
        assert (done.returncode, done.stderr) == (1, b"tally: cannot write\n")
    finally:
        os.close(reader)
        os.close(writer)


for data in (
    b"",
    b"\n",
    b"\n\n\n",
    b"one\ntwo\none",
    b"\xff\n\0\n\xff\n\0\xff\n\0",
    b"a\r\na\na\r\n\ta\n",
    b"x" * 32 + b"\n" + b"x" * 32,
    b"x\n" * 1001,
):
    check((), data)
    check(tiny, data)
streaming()
oversized()
faults()
for invalid in (
    ("extra",), ("5", "72"), (*tiny, "1"), ("0", "8", "1"), ("-2", "8", "1"),
    ("1", "7", "1"), ("1", "8", "0"), ("4294967296", "8", "1"), ("1", "8", str(1 << 64)),
):
    check(invalid, b"not consumed", usage)
check(("1", "8", "1"), b"\n\nx\n", b"tally: no more slots\n", b"\n\n")
check(("1", "8", str(1 << 63)), b"x\n", failure)
check(("1", str(1 << 63), "32"), b"x\n", failure)
check(("1", "10", "2"), b"ab\nab\n")
check(tiny, b"ok\n" + b"x" * 33 + b"\n", b"tally: line too long\n", b"ok\n")
check(tiny, b"x" * 33, b"tally: line too long\n")
full = b"a\nb\nc\nd\ne\na\n"
check(tiny, full + b"f", b"tally: no more slots\n", full)
packed = b"".join(bytes([i]) * 10 + b"\n" for i in range(4)) * 2
check(tiny, packed + b"\n", b"tally: no room for keys\n", packed)
for n in (4095, 4096, 4097, 1 << 20):
    key = b"z" * (n - 1) + b"y"
    check(normal, key + b"\n\n" + key + b"\n" + key)
rng = random.Random(1319)
keys = [rng.randbytes(96).replace(b"\n", b"\0") for _ in range(4103)]
assert len(set(keys)) == 4103
lines = keys + rng.choices(keys, k=5000) + keys[::-1]
text = b"\n".join(lines) + b"\n"
assert len(text) > 1 << 20
check(normal, text)
check((), text + b"new\n")
check(normal, text + b"new\n", b"tally: no more slots\n", text)
print(f"{len(lines)} lines compared against running counts", flush=True)
