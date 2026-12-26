import os
import random
import subprocess
import sys


tool, tiny = sys.argv[1:]
rng = random.Random(905)


def model(data, count):
    parts = data.split(b"\n")
    lines = [part + b"\n" for part in parts[:-1]]
    if parts[-1]:
        lines.append(parts[-1])
    return b"".join(lines[-count:]) if count else b""


def run(exe, data, count=None, error=b""):
    args = [] if count is None else ["-n", str(count)]
    p = subprocess.run([exe, *args], input=data, capture_output=True, timeout=10)
    want = b"" if error else model(data, 10 if count is None else int(count))
    assert (p.returncode, p.stderr) == (int(bool(error)), error), (
        count,
        len(data),
        p.returncode,
        p.stderr,
    )
    if p.stdout != want:
        at = next(
            (i for i, (a, b) in enumerate(zip(p.stdout, want)) if a != b),
            min(len(p.stdout), len(want)),
        )
        raise AssertionError((count, len(data), at, p.stdout[at : at + 60], want[at : at + 60]))


def faults():
    read_end, write_end = os.pipe()
    try:
        for n in ("0", "1"):
            p = subprocess.run([tool, "-n", n], stdin=write_end, capture_output=True, timeout=5)
            assert (p.returncode, p.stdout, p.stderr) == (1, b"", b"tail: cannot read\n"), p
        p = subprocess.run(
            [tool], input=b"a\nb", stdout=read_end, stderr=subprocess.PIPE, timeout=5
        )
        assert (p.returncode, p.stderr) == (1, b"tail: cannot write\n"), p
    finally:
        os.close(read_end)
        os.close(write_end)


def binary(n):
    return rng.randbytes(n).replace(b"\n", b"\0")


for args in (
    ["1"],
    ["-n"],
    ["-n", ""],
    ["-n", "-1"],
    ["-n", "1x"],
    ["-n", "18446744073709551616"],
    ["-n", "1", "file"],
    ["-c", "3"],
):
    p = subprocess.run([tool, *args], input=b"data", capture_output=True, timeout=5)
    assert (p.returncode, p.stdout, p.stderr) == (2, b"", b"usage: tail [-n count]\n"), p
faults()
for data in (
    b"",
    b"\n",
    b"\n\n\n",
    b"\r\n\0\n\xff\n\r",
    b"a\nb\na\n",
    b"1\n2\n3",
    b"\x00\x80" * 20,
):
    for count in (0, 1, "002", 3, None):
        run(tiny, data, count)
run(tiny, b"a" * 64, 1)
run(tiny, b"b" * 63 + b"\n", 1)
run(tiny, b"c" * 65, 1, b"tail: line too long\n")
run(tiny, b"d" * 64 + b"\n", 1, b"tail: line too long\n")
run(tiny, b"ab\n" + b"x" * 62, 2, b"tail: no room for retained lines\n")
run(tiny, b"a\n" + b"x" * 62, 2)
run(tiny, b"\n".join([b"x" * 9, b"y" * 30, b"z" * 16, b"w" * 13]) + b"\n", 3)
run(tiny, b"x" * 8000, 0)
run(tiny, b"xx\n" * 10000)
run(tiny, b"a\n", 11, b"tail: too many lines requested\n")
run(tiny, b"x", (1 << 64) - 1, b"tail: too many lines requested\n")

for n in (4095, 4096, 4097, 1 << 20):
    key = binary(n)
    run(tool, b"prefix\n" + key, 1)
    run(tool, key[1:] + b"\n" + key, 2)
run(tool, b"\n".join(str(i).encode() for i in range(2048)), 1024)

lines = 0
for _ in range(24):
    count = rng.randrange(1, 6)
    samples = [binary(rng.randrange(64 // count)) for _ in range(400)]
    data = b"\n".join(samples) + rng.choice([b"\n", b""])
    run(tiny, data, count)
    lines += len(samples)
for count in (1, 2, 7, 50, 200):
    samples = [binary(rng.randrange(1600)) for _ in range(3200)]
    data = b"\n".join(samples)
    assert len(data) > 2**21
    run(tool, data, count)
    lines += len(samples)
assert lines >= 25000
print(f"{lines} randomized lines compared with the model", flush=True)
