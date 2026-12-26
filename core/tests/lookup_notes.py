import os
from pathlib import Path
import random
import select
import struct
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from read_log import archive, frame, inspect, lines, mend, note, run


def replies(notes, keys):
    current = {}
    for row in notes:
        key, tab, value = row.partition(b"\t")
        if tab:
            current[key] = value
        else:
            current.pop(key, None)
    return lines(b"+" + current[k] if k in current else b"-" for k in keys)


def restarts(tool, writer, path):
    notes = []
    keys = [b"a", b"b", b"", b"bad\tkey", b"gone", b"\0\xff\r", b"a"]
    extra = [b"id/%d" % i for i in range(40)]
    for added in (
        [],
        [b"a\told", b"b\t", b"\tinitial", b"\0\xff\r\t\0\t\r\x80"],
        [b"a\tnew\tfield", b"b", b"gone", b""],
        [b"a", b"a", b"b\t-", b"\t", b"a\t+"],
        [k + b"\tfirst" for k in extra],
        extra[::2] + [k + b"\tsecond" for k in extra[::4]],
    ):
        listing = lines(b"%d " % i + row for i, row in enumerate(notes, 1))
        ack = lines(str(i).encode() for i in range(len(notes) + 1, len(notes) + len(added) + 1))
        payload = lines(added)
        if added and added[-1]:
            payload = payload[:-1]
        run(writer, path, data=payload, output=listing + ack)
        notes.extend(added)
        inspect(tool, path, data=lines(keys)[:-1], output=replies(notes, keys))
    keys.extend(extra)
    path.chmod(0o400)
    inspect(tool, path, data=lines(keys), output=replies(notes, keys))
    inspect(tool, path)


def survey(tool, path):
    rng = random.Random(10397)
    keys = [rng.randbytes(25).replace(b"\n", b"\0").replace(b"\t", b"\xff") for _ in range(4097)]
    assert len(set(keys)) == len(keys)
    notes = [k + b"\tfirst" for k in keys]
    notes.extend(keys[::2])
    notes.extend(k + b"\tsecond" for k in keys[::4])
    for _ in range(5000):
        key = rng.choice(keys)
        value = rng.randbytes(rng.randrange(80)).replace(b"\n", b"\t")
        notes.append(key if rng.randrange(4) == 0 else key + b"\t" + value)
    groups = [notes[i : i + 27] for i in range(0, len(notes), 27)]
    requests = keys[::-1] + [b"missing", b""] + rng.choices(keys, k=2000)
    path.write_bytes(archive(groups))
    inspect(tool, path, data=lines(requests), output=replies(notes, requests))
    assert len(notes) > 12000 and len(requests) > 6000
    print(f"lookup matched {len(requests)} requests after {len(notes)} changes in {len(groups)} frames")


def invalid(tool, path):
    prefix = archive([[b"a\tfirst"]])
    link = int.from_bytes(prefix[-8:], "little")
    last = note(b"a\tlast")
    tail = frame(last, 1, link)[0]
    broken = [prefix + tail[:i] for i in range(1, len(tail))]
    broken += [b"", prefix[:31], mend.head(16)[0], prefix + tail + b"x", prefix + b"\xff" * 32]
    path.write_bytes(prefix)
    inspect(tool, path, data=b"a\n", output=b"+first\n")
    for generation in (1, 2):
        raw = struct.pack("<8sQQ", b"PELLOG1\n", generation, 32)
        head = raw + struct.pack("<Q", mend.blend(raw, 0))
        legacy = head + frame(last, 0, mend.blend(raw[:16], 0))[0]
        if generation == 1:
            path.write_bytes(legacy)
            inspect(tool, path, data=b"a\n", output=b"+last\n")
        else:
            broken.append(legacy)
    for i in (0, 8, 24, 32, 40, len(prefix) - 1, len(prefix) + 24, len(prefix + tail) - 1):
        changed = bytearray(prefix + tail)
        changed[i] ^= 1
        broken.append(changed)
    for body in (
        b"", last[:-1], last + b"x", note(b"a\tbad\nvalue"), mend.entry(b"DEL", b"a"),
        mend.entry(b"SET", b"k", b"v"), struct.pack("<BIIQ", 1, 0, 0, 1),
        struct.pack("<BIIQ", 1, 2**32 - 1, 0, 0),
    ):
        broken.append(prefix + frame(body, 1, link)[0])
    broken += [
        prefix + frame(last, 2, link)[0], prefix + frame(last, 1, link ^ 1)[0],
        prefix + frame(last, 1, link, time=2)[0], prefix + frame(last, 1, link, pad=2)[0],
    ]
    for data in broken:
        path.write_bytes(data)
        inspect(tool, path, data=b"a\n", status=3, error=b"lookup: invalid or incomplete notes archive\n")
    assert len(broken) >= 80
    print(f"lookup rejected {len(broken)} archives without replies")


def streaming(tool, path):
    path.write_bytes(archive([[b"\tempty", b"a\tb", b"\0x\tvalue"]]))
    with subprocess.Popen(
        [tool, path], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, bufsize=0
    ) as child:
        try:
            for chunk, expected in ((b"a\n\0", b"+b\n"), (b"x\n\nno", b"+value\n+empty\n")):
                child.stdin.write(chunk)
                while expected:
                    assert select.select([child.stdout], [], [], 5)[0]
                    got = child.stdout.read(len(expected))
                    assert got and expected.startswith(got)
                    expected = expected[len(got):]
            out, err = child.communicate(timeout=5)
            assert (child.returncode, out, err) == (0, b"-\n", b"")
        finally:
            if child.poll() is None:
                child.kill()
    reader, writer = os.pipe()
    try:
        p = subprocess.run([tool, path], stdin=writer, capture_output=True, timeout=5)
        assert (p.returncode, p.stdout, p.stderr) == (1, b"", b"lookup: cannot read keys\n")
        p = subprocess.run([tool, path], input=b"a\n", stdout=reader, stderr=subprocess.PIPE, timeout=5)
        assert (p.returncode, p.stderr) == (1, b"lookup: cannot write reply\n")
    finally:
        os.close(reader)
        os.close(writer)


def limits(tool, path):
    for args in ([], [""], [path, "extra"]):
        run(tool, *args, status=2, error=b"usage: lookup FILE\n")
    run(tool, path, status=1, error=b"lookup: cannot read archive\n")
    assert not path.exists()
    with path.open("wb") as file:
        file.truncate((1 << 28) + 1)
    run(tool, path, status=4, error=b"lookup: archive exceeds 256 MiB\n")
    key = b"q" * (1 << 20)
    value = b"\xff" + key
    path.write_bytes(archive([[key + b"\t" + value]]))
    inspect(tool, path, data=key + b"\n" + key, output=(b"+" + value + b"\n") * 2)
    error = b"lookup: key exceeds 1 MiB\n"
    inspect(tool, path, data=b"other\n" + key + b"x\n", status=4, output=b"-\n", error=error)
    path.write_bytes(archive([[b"other\tok"], [key + b"x\t"]]))
    inspect(tool, path, data=b"other\n", status=4, error=error)


if __name__ == "__main__":
    tool, writer = sys.argv[1:]
    mend.constants()
    with tempfile.TemporaryDirectory() as folder:
        root = Path(folder)
        restarts(tool, writer, root / "closed notes")
        survey(tool, root / "survey")
        invalid(tool, root / "invalid")
        streaming(tool, root / "stream")
        limits(tool, root / "limits")
