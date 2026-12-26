import fcntl
from pathlib import Path
import random
import struct
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import mend


def note(text):
    return mend.entry(b"SET", text, b"")


def frame(body, seq, prev, time=0, pad=0):
    plain = struct.pack("<QQQ", len(body), seq, time) + body + bytes([pad]) * (-len(body) % 8)
    link = mend.blend(plain, prev)
    return plain + struct.pack("<Q", link), link


def archive(groups):
    head, prev = mend.head()
    data = bytearray(head)
    for i, group in enumerate(groups):
        encoded, prev = frame(b"".join(map(note, group)), i, prev)
        data.extend(encoded)
    return bytes(data)


def lines(values):
    return b"".join(v + b"\n" for v in values)


def summary(groups, data):
    count = sum(map(len, groups))
    return f"notes\t{count}\nframes\t{len(groups)}\nbytes\t{len(data)}\n".encode()


def run(tool, *args, data=b"", status=0, output=b"", error=b""):
    p = subprocess.run([tool, *map(str, args)], input=data, capture_output=True, timeout=15)
    assert (p.returncode, p.stderr) == (status, error), (args, p.returncode, p.stderr, error)
    if p.stdout != output:
        pos = next((i for i, (a, b) in enumerate(zip(p.stdout, output)) if a != b), min(len(p.stdout), len(output)))
        raise AssertionError((args, pos, p.stdout[pos:pos + 32], output[pos:pos + 32]))
    return p.stdout


def inspect(tool, path, *args, **expected):
    def snapshot():
        st = path.stat()
        return st.st_ino, st.st_mode, st.st_mtime_ns, path.read_bytes(), set(path.parent.iterdir())

    before = snapshot()
    answer = run(tool, path, *args, **expected)
    assert snapshot() == before
    return answer


def damaged(tool, path, data, offset):
    path.write_bytes(data)
    error = f"read_log: invalid or incomplete log at byte {offset}\n".encode()
    inspect(tool, path, 1, 1, status=3, error=error)


def restarts(root, reader, writer):
    path = root / "closed notes"
    groups = []
    for added in ([], [b"red", b"", b"\xff\x00\r"], [b"blue"], [b"red", b"four", b"five"]):
        prior = [v for group in groups for v in group]
        listed = b"".join(str(i).encode() + b" " + v + b"\n" for i, v in enumerate(prior, 1))
        ack = lines(str(len(prior) + i).encode() for i in range(1, len(added) + 1))
        run(writer, path, data=lines(added), output=listed + ack)
        if added:
            groups.append(added)
        data = archive(groups)
        assert path.read_bytes() == data
        inspect(reader, path, output=summary(groups, data))
    records = [v for group in groups for v in group]
    path.chmod(0o400)
    with path.open("rb") as source:
        fcntl.flock(source, fcntl.LOCK_EX | fcntl.LOCK_NB)
        for a in range(1, len(records) + 1):
            for b in range(a, len(records) + 1):
                inspect(reader, path, a, b, output=lines(records[a - 1:b]))
        extract = inspect(reader, path, "002", 4, output=lines(records[1:4]))
    path.chmod(0o600)
    clone = root / "new"
    run(writer, clone, data=extract, output=b"1\n2\n3\n")
    inspect(reader, clone, 1, 3, output=extract)
    kept = archive(groups[:-1])
    damaged(reader, path, data[:-1], len(kept))
    run(writer, path, data=b"next", output=b"1 red\n2 \n3 \xff\0\r\n4 blue\n5\n")
    assert path.read_bytes() == archive(groups[:-1] + [[b"next"]])
    inspect(reader, path, 4, 5, output=b"blue\nnext\n")


def faults(path, reader):
    groups = [[b"a"], [b"", b"z"]]
    data = archive(groups)
    starts = [len(archive(groups[:i])) for i in range(3)]
    for i in range(len(data)):
        at = max([0] + [s for s in starts if s <= i])
        if i in starts:
            path.write_bytes(data[:i])
            kept = groups[:starts.index(i)]
            inspect(reader, path, output=summary(kept, data[:i]))
            n = sum(map(len, kept))
            inspect(reader, path, 1, 3, status=4, error=f"read_log: range exceeds note count {n}\n".encode())
        else:
            damaged(reader, path, data[:i], at)
        changed = bytearray(data)
        changed[i] ^= 1 << (i % 8)
        damaged(reader, path, changed, at)
    prefix = data[:starts[1]]
    prev = int.from_bytes(prefix[-8:], "little")
    for body in (
        b"", b"x" * 16, note(b"x")[:-1], note(b"ok") + b"x", note(b"a\nb"),
        note(b"ok") + mend.entry(b"DEL", b"k"), mend.entry(b"SET", b"k", b"v"),
        struct.pack("<BIIQ", 1, 0, 0, 1), struct.pack("<BIIQ", 1, 2**32 - 1, 0, 0),
    ):
        damaged(reader, path, prefix + frame(body, 1, prev)[0], len(prefix))
    for tail in (
        frame(note(b"a"), 2, prev)[0], frame(note(b"a"), 1, prev ^ 1)[0],
        frame(note(b"a"), 1, prev, time=1)[0], frame(note(b"a"), 1, prev, pad=1)[0],
        b"\xff" * 33, b"\x00", data[32:],
    ):
        damaged(reader, path, prefix + tail, len(prefix))
    for gen in (1, 2):
        raw = struct.pack("<8sQQ", b"PELLOG1\n", gen, 32)
        legacy = raw + struct.pack("<Q", mend.blend(raw, 0)) + frame(note(b"x"), 0, mend.blend(raw[:16], 0))[0]
        if gen == 1:
            path.write_bytes(legacy)
            inspect(reader, path, 1, 1, output=b"x\n")
        else:
            damaged(reader, path, legacy, 0)
    for base in (0, 16, len(data), len(data) + 1):
        damaged(reader, path, mend.head(base)[0] + data[32:], 0)
    print(f"{len(data)} cuts and {len(data)} single-byte changes checked")
    assert len(data) >= 150


def large(path, reader, tiny):
    rng = random.Random(9081)
    groups = []
    for _ in range(4096):
        n = rng.randrange(1, 5)
        groups.append([rng.randbytes(rng.randrange(96 // n - 16)).replace(b"\n", b"\0") for _ in range(n)])
    values = [v for group in groups for v in group]
    data = archive(groups)
    path.write_bytes(data)
    for tool in (reader, tiny):
        inspect(tool, path, output=summary(groups, data))
        inspect(tool, path, 1, len(values), output=lines(values))
        for _ in range(12):
            a, b = sorted(rng.sample(range(1, len(values) + 1), 2))
            inspect(tool, path, a, b, output=lines(values[a - 1:b]))
    print(f"{len(values)} random notes in {len(groups)} frames, {len(data)} bytes")
    assert len(data) > 1 << 18 and len(values) >= 9000
    wide = b"Q" * (1 << 23)
    path.write_bytes(archive([[wide], [b"end"]]))
    inspect(reader, path, 1, 2, output=wide + b"\nend\n")


def limits(root, tiny):
    path = root / "limits"
    for args in ((), ("",), (path, 1), (path, "", 2), (path, 0, 1), (path, 2, 1),
                 (path, "-1", 2), (path, 1, "3x"), (path, 1, 2**64), (path, 1, 2, 3)):
        run(tiny, *args, status=2, error=b"usage: read_log FILE [FIRST LAST]\n")
    run(tiny, path, status=1, error=b"read_log: I/O error\n")
    assert not path.exists()
    prefix = [[b"x" * 79]]
    path.write_bytes(archive(prefix))
    inspect(tiny, path, 1, 1, output=lines(prefix[0]))
    inspect(tiny, path, 1, 2**64 - 1, status=4, error=b"read_log: range exceeds note count 1\n")
    data = archive(prefix + [[b"x" * 80]])
    path.write_bytes(data)
    inspect(tiny, path, 1, 1, status=5, error=b"read_log: frame exceeds room at byte 160\n")
    damaged(tiny, path, data[:-1], 160)
    inspect(tiny, path, status=3, error=b"read_log: invalid or incomplete log at byte 160\n")


if __name__ == "__main__":
    reader, tiny, writer = sys.argv[1:]
    mend.constants()
    with tempfile.TemporaryDirectory() as work:
        root = Path(work)
        restarts(root, reader, writer)
        limits(root, tiny)
        faults(root / "faults", tiny)
        large(root / "big", reader, tiny)
