import fcntl
from pathlib import Path
import random
import resource
import signal
import struct
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from btree_archive import archive, check, run, xxh32
from timed_store import MARKER, MAX, NOW, encoded, session, snapshot


def export(tool, path, cutoff, code=0):
    before = path.stat()
    original = path.read_bytes()
    data = run(tool, path, str(cutoff), code=code)
    after = path.stat()
    assert (before.st_ino, before.st_mtime_ns) == (after.st_ino, after.st_mtime_ns)
    assert original == path.read_bytes()
    return data


def short_write(tool, tree, path, expected):
    def limit():
        signal.signal(signal.SIGXFSZ, signal.SIG_IGN)
        resource.setrlimit(resource.RLIMIT_FSIZE, (8192, 8192))

    before = path.read_bytes()
    with tempfile.TemporaryFile() as output:
        result = subprocess.run([tool, path, str(NOW)], stdout=output, stderr=subprocess.PIPE, preexec_fn=limit, timeout=30)
        assert result.returncode == 1 and result.stderr == b"live_archive: cannot write archive\n"
        output.seek(0)
        partial = output.read()
    assert partial == expected[:8192]
    assert path.read_bytes() == before
    failed = path.parent / "partial"
    run(tree, failed, "restore", data=partial, code=2)
    check(tree, failed, archive([]))


def compact(tool, tree, timed, root):
    source, fresh = root / "closed store", root / "restored"
    rng = random.Random(3196)
    keys = [b"", b"\x00\xff\r\n", b"\xff" * 511] + [rng.randbytes(39) for _ in range(320)]
    steps = [(b"P", k, rng.randbytes(9371), (0, NOW - 1, NOW, NOW + 1, MAX)[i % 5]) for i, k in enumerate(keys)]
    state = session(timed, source, {}, [*steps, (b"C",)])
    state = session(timed, source, state, [
        (b"P", b"", b"", 0), (b"E", keys[1], 0, MAX), (b"D", keys[5]), (b"C",), (b"D", keys[6]),
    ])
    source.chmod(0o400)
    live = {k: (v, d) for k, (v, d) in state.items() if d == 0 or d > NOW}
    expected = snapshot(live)
    assert source.stat().st_size > 5 * 128 * 4096 and len(expected) > 128 * 4096
    data = export(tool, source, NOW)
    assert data == expected
    short_write(tool, tree, source, expected)
    run(tree, fresh, "restore", data=data)
    check(tree, fresh, expected)
    assert fresh.stat().st_size < source.stat().st_size
    reads = [(b"G", k, 0) for k in keys] + [(b"N", n) for n in (0, NOW, NOW + 1, MAX)]
    state = session(timed, fresh, live, [*reads, (b"P", keys[2], b"new", 0), (b"C",)])
    assert export(tool, fresh, "000") == snapshot(state)
    print(f"live archive matched {len(data)} bytes, {len(live)} retained keys and {len(keys)} reads after restore")


def limits(tool, tree, timed, root):
    source = root / "limit"
    state = {b"\xff" * 511: (bytes(range(256)) * 1024, MAX)}
    raw = snapshot(state)
    run(tree, source, "restore", data=raw)
    assert export(tool, source, MAX - 1) == raw
    data = export(tool, source, MAX)
    assert data == snapshot({})
    fresh = root / "marker"
    run(tree, fresh, "restore", data=data)
    assert export(tool, fresh, 0) == data
    session(timed, fresh, {}, [(b"N", 0), (b"P", b"", b"", 0), (b"C",), (b"G", b"", MAX)])
    with source.open("rb") as locked:
        fcntl.flock(locked, fcntl.LOCK_EX | fcntl.LOCK_NB)
        export(tool, source, 0, 1)
    image = bytearray(source.read_bytes())
    for start in (0, 4096):
        struct.pack_into("<Q", image, start + 56, 262684 * 8)
        image[start + 136:start + 140] = xxh32(image[start:start + 136])
    source.write_bytes(image)
    export(tool, source, 0, 4)


def refused(tool, tree, root):
    missing = root / "missing"
    bad = [(), (missing,), ("", "0"), (missing, "0", "1")]
    bad.extend((missing, v) for v in ("", "-1", "2x", str(MAX + 1)))
    for args in bad:
        result = subprocess.run([tool, *args], capture_output=True, timeout=10)
        assert result.returncode == 2 and not result.stdout and result.stderr.startswith(b"usage:")
    run(tool, missing, "0", code=1)
    assert not missing.exists()
    first = (b"\x01a", encoded(bytes(262144), 0))
    second = (b"\x01b", encoded(bytes(1024), 0))
    cases = [
        ([], 3), ([(b"k", b"foreign")], 3), ([(b"", b"PelTimedStore-v2")], 3),
        ([MARKER, (b"\x02", encoded(b"", 0))], 3),
        ([MARKER, (b"\x01", b"")], 3), ([MARKER, (b"\x01", bytes(16))], 3),
        ([MARKER, first, second, (b"\x01z", encoded(b"x", NOW)[:-1])], 3),
        ([MARKER, (b"\x01", encoded(bytes(262145), NOW))], 4),
    ]
    for i, (rows, code) in enumerate(cases):
        path = root / f"bad-{i}"
        run(tree, path, "restore", data=archive(rows))
        export(tool, path, NOW, code)
    path = root / "damaged"
    run(tree, path, "restore", data=archive([MARKER, first]))
    image = path.read_bytes()
    for data in (b"", b"foreign", b"!" + image[1:], image[:4096] + b"!" + image[4097:], image[:-1]):
        path.write_bytes(data)
        export(tool, path, NOW, 3)


if __name__ == "__main__":
    tool, tree, timed = sys.argv[1:]
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        compact(tool, tree, timed, root)
        limits(tool, tree, timed, root)
        refused(tool, tree, root)
