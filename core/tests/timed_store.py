import errno
import fcntl
from pathlib import Path
import random
import select
import struct
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from btree_archive import archive, check, run

MARKER = (b"", b"PelTimedStore-v1")
DAMAGED, SMALL, LARGE = 1000, 1002, 1006
NOW = 1812345678901
MAX = (1 << 64) - 1


def request(op, key=b"", value=b"", now=0, deadline=0):
    return struct.pack("<cIIQQ", op, len(key), len(value), now, deadline) + key + value


def execute(tool, path, data=b"", expected=b"", error=0):
    result = subprocess.run([tool, path], input=data, capture_output=True, timeout=30)
    want = struct.pack("<Q", error) if error else b""
    assert (result.returncode, result.stderr) == (int(bool(error)), want), (path, error, result.returncode, result.stderr)
    if result.stdout != expected:
        got = result.stdout
        at = next((i for i, (a, b) in enumerate(zip(got, expected)) if a != b), min(len(got), len(expected)))
        raise AssertionError((path, at, got[at:at + 32], expected[at:at + 32]))


def encoded(value, deadline):
    return struct.pack("<4sIQ", b"PTV1", len(value), deadline) + value


def snapshot(state):
    rows = [(b"\x01" + k, encoded(v, d)) for k, (v, d) in sorted(state.items())]
    return archive([MARKER, *rows])


def sweep_room(scratch=131072, position=512, keys=16 * 514):
    return struct.pack("<III", scratch, position, keys)


def sweep_page(state, after, now, count, scratch):
    rows = [k for k in sorted(state) if after is None or k > after][:count]
    expired = [k for k in rows if 0 < state[k][1] <= now]
    removed = [k for k in expired if len(state[k][0]) + 16 <= scratch]
    position = b"\x01" + rows[-1] if len(rows) == count else b""
    report = struct.pack("<HHHH", len(position), len(rows), len(removed), len(expired) - len(removed))
    keys = b"".join(struct.pack("<H", len(k) + 1) + b"\x01" + k for k in removed)
    for key in removed:
        del state[key]
    return report + position + keys


def session(tool, path, saved, steps):
    current = saved.copy()
    sent, expected = bytearray(), bytearray()
    for op, *args in steps:
        key = value = b""
        now = deadline = 0
        if op == b"P":
            key, value, deadline = args
            current[key] = (value, deadline)
        elif op == b"D":
            key, = args
            current.pop(key, None)
        elif op in (b"G", b"E"):
            key, now = args[:2]
            v, d = current.get(key, (None, 0))
            live = v is not None and (d == 0 or now < d)
            if op == b"E":
                deadline = args[2]
                if live:
                    current[key] = (v, deadline)
            elif live:
                expected.extend(struct.pack("<QQ", len(v) + 1, d) + v)
            else:
                expected.extend(bytes(16))
        elif op == b"S":
            after, now, deadline, room = args
            key = b"" if after is None else b"\x01" + after
            value = sweep_room(room, keys=deadline * 514)
            expected.extend(sweep_page(current, after, now, deadline, room))
        elif op == b"N":
            now, = args
            expected.extend(struct.pack("<Q", sum(d == 0 or now < d for _, d in current.values())))
        elif op == b"C":
            saved = current.copy()
        elif op == b"U":
            current = saved.copy()
        else:
            assert op == b"V"
        sent.extend(request(op, key, value, now, deadline))
    execute(tool, path, sent, expected)
    return saved


def boundaries(tool, tree, path):
    empty, binary, wide = b"", b"\x00\r\n\xff", b"K" * 511
    saved = session(tool, path, {}, [
        (b"N", 0), (b"D", empty), (b"P", empty, b"", 0), (b"P", binary, bytes(range(256)), NOW),
        (b"P", wide, b"v" * 131056, MAX), (b"N", NOW - 1), (b"N", NOW), (b"N", MAX),
        (b"G", empty, MAX), (b"G", binary, NOW - 1), (b"G", binary, NOW), (b"G", binary, NOW + 1),
        (b"G", wide, MAX - 1), (b"G", wide, MAX), (b"E", binary, NOW, 0), (b"C",), (b"V",),
        (b"E", wide, NOW, 0), (b"D", empty), (b"N", MAX), (b"U",), (b"N", MAX),
    ])
    check(tree, path, snapshot(saved))
    saved = session(tool, path, saved, [
        (b"G", wide, MAX), (b"E", wide, NOW, 0), (b"G", wide, MAX),
        (b"E", empty, NOW, NOW + 1), (b"G", empty, NOW + 1), (b"N", NOW),
        (b"P", binary, b"back", 0), (b"C",), (b"D", wide), (b"P", binary, b"lost", 0),
    ])
    session(tool, path, saved, [(b"G", key, MAX) for key in (empty, wide, binary)] + [(b"N", MAX), (b"V",)])
    check(tree, path, snapshot(saved))
    for op in (b"P", b"D", b"G"):
        execute(tool, path, request(op, b"k" * 512), error=LARGE)
    execute(tool, path, request(b"P", b"k", b"x" * 131057), error=SMALL)
    with path.open("rb") as locked:
        fcntl.flock(locked, fcntl.LOCK_EX | fcntl.LOCK_NB)
        execute(tool, path, error=errno.EWOULDBLOCK)
    check(tree, path, snapshot(saved))


def survey(tool, tree, path):
    rng = random.Random(871)
    keys = [rng.randbytes(37) for _ in range(320)]
    steps = [(b"P", k, rng.randbytes(9371), NOW + i) for i, k in enumerate(keys)]
    steps += [(b"N", NOW + 13), (b"C",), (b"V",)]
    saved = session(tool, path, {}, steps)
    assert path.stat().st_size > 5 * 128 * 4096
    applied = len(steps)
    for _ in range(4):
        steps = []
        for i in range(300):
            k = rng.choice(keys)
            now = NOW + i
            deadline = rng.choice((0, now, now + 1, now + 1000))
            op = rng.choice(b"PPDDEEGGG")
            if op == ord("P"):
                steps.append((b"P", k, rng.randbytes(rng.choice((0, 13, 998, 999, 4027, 8300))), deadline))
            elif op == ord("E"):
                steps.append((b"E", k, now, deadline))
            elif op == ord("D"):
                steps.append((b"D", k))
            else:
                steps.append((b"G", k, now))
            if i % 47 == 0:
                steps.extend([(b"N", now), (rng.choice((b"C", b"U")),), (b"N", now)])
        steps += [(b"C",), (b"V",)]
        saved = session(tool, path, saved, steps)
        applied += len(steps)
    session(tool, path, saved, [(b"G", k, NOW + 300) for k in keys] + [(b"N", NOW + 300), (b"V",)])
    check(tree, path, snapshot(saved))
    assert applied >= 1600
    print(f"timed store matched {applied} steps and {len(keys)} final reads with 128 cache frames")


def interrupted(tool, tree, path):
    start = request(b"P", b"keep", b"committed", deadline=NOW) + request(b"C")
    changes = request(b"D", b"keep") + b"".join(request(b"P", bytes([i]), b"x" * 10240) for i in range(80))
    with subprocess.Popen([tool, path], stdin=subprocess.PIPE, stdout=subprocess.PIPE) as child:
        try:
            child.stdin.write(start + changes + request(b"N"))
            child.stdin.flush()
            assert select.select([child.stdout], [], [], 10)[0]
            assert child.stdout.read(8) == struct.pack("<Q", 80)
        finally:
            child.kill()
            child.wait(timeout=5)
    saved = {b"keep": (b"committed", NOW)}
    session(tool, path, saved, [(b"N", 0), (b"G", b"keep", NOW - 1), (b"N", NOW), (b"V",)])
    check(tree, path, snapshot(saved))


def tagged(tool, tree, path):
    data = b"\0\xff\x00"
    keys = [bytes([k]) for k in (0, 1, 255)]
    execute(tool, path, b"".join(request(b"T", key, data, key[0], NOW) for key in keys) + request(b"C"))
    reads = b"".join(request(b"K", k, now=NOW - 1) + request(b"K", k, now=NOW) for k in keys)
    execute(tool, path, reads, b"".join(struct.pack("<QQ", k[0], 0) for k in keys))
    execute(tool, path, request(b"T", b"x", data, 256), error=LARGE)
    execute(tool, path, b"".join(request(b"E", k, now=NOW - 1) for k in keys) + request(b"C"))
    values = [encoded(data, 0), *(b"PTK" + k + encoded(data, 0)[4:] for k in keys[1:])]
    check(tree, path, archive([MARKER, *((b"\x01" + k, v) for k, v in zip(keys, values))]))


def sweep(tool, tree, path):
    wide = b"\xff" * 511
    saved = session(tool, path, {}, [
        (b"S", None, NOW, 1, 16), (b"P", b"", b"", NOW), (b"P", b"\0", b"x", NOW),
        (b"P", b"\0\xff", b"a" * 131056, NOW), (b"P", b"next", b"keep", NOW + 1),
        (b"P", b"persistent", b"stay", 0), (b"P", wide, b"k", MAX), (b"C",),
        (b"S", None, NOW - 1, 1, 16), (b"S", None, NOW, 1, 16), (b"S", b"", NOW, 2, 17),
        (b"N", 0), (b"U",), (b"N", 0), (b"V",),
    ])
    check(tree, path, snapshot(saved))
    for after, count, limits, code in (
        (b"", 0, sweep_room(), LARGE), (b"", 17, sweep_room(), LARGE), (b"", MAX, sweep_room(), LARGE),
        (b"\0", 1, sweep_room(), LARGE), (b"\x01" * 513, 1, sweep_room(), LARGE),
        (b"", 1, sweep_room(15), SMALL), (b"", 1, sweep_room(position=511), SMALL),
        (b"", 1, sweep_room(keys=513), SMALL), (b"", 16, sweep_room(keys=16 * 514 - 1), SMALL),
    ):
        execute(tool, path, request(b"S", after, limits, NOW, count), error=code)
    check(tree, path, snapshot(saved))
    saved = session(tool, path, saved, [
        (b"S", None, NOW, 16, 17), (b"C",), (b"V",), (b"G", b"", NOW - 1), (b"G", b"\0", 0),
        (b"S", b"\0", NOW, 1, 131071), (b"S", b"\0", NOW, 1, 131072), (b"C",), (b"V",),
        (b"P", b"pending", b"too late", NOW), (b"E", b"next", NOW, 0),
        (b"S", b"\0\xff", MAX, 4, 128), (b"S", wide, MAX, 16, 16), (b"C",), (b"V",),
    ])
    assert saved == {b"next": (b"keep", 0), b"persistent": (b"stay", 0)}
    check(tree, path, snapshot(saved))
    print("timed sweep matched size boundaries, pending edits, undo and nine refusals")


def format_errors(tool, tree, root):
    foreign = root / "foreign"
    run(tree, foreign, "restore", data=archive([(b"", b"PelTimedStore-v2"), (b"k", b"original")]))
    image = foreign.read_bytes()
    for data in (image, b"!" + image[1:], b"", b"not a tree"):
        foreign.write_bytes(data)
        before = foreign.stat()
        execute(tool, foreign, request(b"P", b"k", b"bad") + request(b"C"), error=DAMAGED)
        assert foreign.read_bytes() == data and foreign.stat().st_mtime_ns == before.st_mtime_ns
    for i, rows in enumerate(([], [(b"k", b"v")])):
        path = root / f"unmarked-{i}"
        run(tree, path, "restore", data=archive(rows))
        before = path.read_bytes()
        execute(tool, path, error=DAMAGED)
        assert path.read_bytes() == before
    reserved = root / "fresh.new"
    reserved.write_bytes(image)
    execute(tool, root / "fresh", error=DAMAGED)
    assert reserved.read_bytes() == image and not (root / "fresh").exists()
    for i, (value, code) in enumerate((
        (b"", DAMAGED), (bytes(16), DAMAGED), (encoded(b"x", 0)[:-1], DAMAGED),
        (encoded(b"z" * 131057, NOW), SMALL), (b"PTK\x00" + bytes(12), DAMAGED),
    )):
        path = root / f"bad-{i}"
        run(tree, path, "restore", data=archive([MARKER, (b"\x01k", value)]))
        execute(tool, path, request(b"G", b"k"), error=code)
        execute(tool, path, request(b"N"), error=code)


if __name__ == "__main__":
    tool, tree = sys.argv[1:]
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        boundaries(tool, tree, root / "deadlines")
        survey(tool, tree, root / "survey")
        interrupted(tool, tree, root / "interrupted")
        tagged(tool, tree, root / "typed")
        sweep(tool, tree, root / "sweep")
        format_errors(tool, tree, root)
