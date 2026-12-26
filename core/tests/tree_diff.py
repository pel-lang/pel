import argparse
import fcntl
from pathlib import Path
import random
import signal
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from btree_archive import archive, check, command, invalid_orders, run, xxh32


MULTI = command(b"MULTI")
EXEC = command(b"EXEC")
CAPACITY = 1 << 19


def snapshot(tree, path, model):
    data = archive(sorted(model.items()))
    run(tree, path, "restore", data=data)
    return data


def changes(before, after):
    for key in sorted(before.keys() | after.keys()):
        if key not in after:
            yield command(b"DEL", key)
        elif before.get(key) != after[key]:
            yield command(b"SET", key, after[key])


def compare(diff, *args, fail=False):
    result = subprocess.run([diff, *args], capture_output=True, timeout=30)
    assert result.returncode == (2 if fail else 0), (args, result.returncode, result.stderr)
    assert bool(result.stderr) == fail, (args, result.stderr)
    return result.stdout


def pipe(diff, tree, old, new, clone, fail=False):
    with subprocess.Popen([diff, old, new], stdout=subprocess.PIPE, stderr=subprocess.PIPE) as producer:
        applied = subprocess.run(
            [tree, clone, "batch"], stdin=producer.stdout, capture_output=True, timeout=30
        )
        producer.stdout.close()
        assert producer.wait(10) == (2 if fail else 0), producer.stderr.read()
        assert bool(producer.stderr.read()) == fail
        assert applied.returncode == (2 if fail else 0), applied.stderr
        assert not applied.stdout and bool(applied.stderr) == fail


def round_trip(root, diff, tree, before, after, large):
    root.mkdir()
    old, new, clone = root / "old", root / "new file", root / "clone"
    original = snapshot(tree, old, before)
    target = snapshot(tree, new, after)
    if before == after:
        run(tree, new, "put", "scratch", "gone")
        run(tree, new, "del", "scratch")
    contents = old.read_bytes(), new.read_bytes()
    commands = list(changes(before, after))
    expected = MULTI + b"".join(commands) + EXEC
    actual = compare(diff, old, new)
    if actual != expected:
        end = min(len(actual), len(expected))
        at = next((i for i in range(end) if actual[i] != expected[i]), end)
        raise AssertionError((root.name, at, expected[at:at + 64], actual[at:at + 64]))
    run(tree, clone, "restore", data=run(tree, old, "dump"))
    if large:
        assert min(map(len, contents)) > 1 << 20 and len(expected) > 1 << 20
        with subprocess.Popen([diff, old, new], stdout=subprocess.PIPE, stderr=subprocess.PIPE) as child:
            prefix = child.stdout.read(65536)
            child.stdout.close()
            assert child.wait(10) in (-signal.SIGPIPE, 2)
            assert prefix == expected[:65536]
        for partial in (prefix, actual[:-len(EXEC)], actual[:-1]):
            run(tree, clone, "batch", data=partial, code=2)
            check(tree, clone, original)
        pipe(diff, tree, old, new, clone)
    else:
        run(tree, clone, "batch", data=actual)
    check(tree, clone, target)
    assert compare(diff, clone, new) == MULTI + EXEC
    assert (old.read_bytes(), new.read_bytes()) == contents
    return len(commands)


def mixed():
    rng = random.Random(937122)
    before, after = {}, {}
    sizes = (0, 5, 127, 498, 1001, 2033, 4096, 999, 1000, 8193, 15)
    for i in range(2048):
        key = rng.randbytes(i % 31) + i.to_bytes(2, "big")
        value = rng.randbytes(sizes[i % len(sizes)])
        if i % 6 != 0:
            before[key] = value
        if i % 6 != 1:
            after[key] = value
        if i % 6 == 3:
            after[key] = value[:-1] + bytes([value[-1] ^ 1]) if value else b"\0"
        if i % 6 == 4:
            after[key] = b"repeated"
    for size in (32767, 32768, 65537, CAPACITY - 3):
        key = size.to_bytes(3, "big")
        value = rng.randbytes(size)
        before[key] = value
        after[key] = value[:-1] + bytes([value[-1] ^ 1])
    return before, after


def refusals(root, diff, tree):
    old, new = root / "old", root / "new"
    snapshot(tree, old, {b"first": b"one"})
    snapshot(tree, new, {b"second": b"two"})
    missing, alias = root / "missing", root / "alias"
    alias.hardlink_to(old)
    bad, fallback = root / "bad", root / "fallback"
    bad.write_bytes(b"cut")
    broken = bytearray(new.read_bytes())
    broken[0] ^= 1
    fallback.write_bytes(broken)
    opened = subprocess.run([tree, fallback, "dump"], capture_output=True, timeout=30)
    assert opened.returncode == 0 and b"last commit" in opened.stderr
    attempts = 0
    wrong = [(), (old,), (old, new, new), ("", new), (old, ""), (old, old), (old, alias)]
    for path in (missing, bad, fallback, root):
        wrong.extend(((path, new), (old, path)))
    for args in wrong:
        assert compare(diff, *args, fail=True) == b"", args
        attempts += 1
    assert not missing.exists() and fallback.read_bytes() == broken
    for path in (old, new):
        with path.open("rb") as locked:
            fcntl.flock(locked, fcntl.LOCK_EX | fcntl.LOCK_NB)
            assert compare(diff, old, new, fail=True) == b""
            attempts += 1
    with old.open("rb") as unwritable:
        refused = subprocess.run([diff, old, new], stdout=unwritable, stderr=subprocess.PIPE, timeout=30)
        assert refused.returncode == 2 and refused.stderr
        attempts += 1
    return attempts


def inconsistent(root, diff, tree):
    original, wrong = root / "pair", root / "inconsistent"
    snapshot(tree, original, {b"a": b"1", b"b": b"2"})
    attempts = 0
    for count in (0, 1, 3, 2**64 - 1):
        data = bytearray(original.read_bytes())
        for offset in (0, 4096):
            data[offset + 64:offset + 72] = count.to_bytes(8, "little")
            data[offset + 136:offset + 140] = xxh32(data[offset:offset + 136])
        wrong.write_bytes(data)
        assert not compare(diff, original, wrong, fail=True).endswith(EXEC)
        attempts += 1
    for damaged in invalid_orders(original.read_bytes()):
        wrong.write_bytes(damaged)
        run(tree, wrong, "dump", code=2)
        assert not compare(diff, original, wrong, fail=True).endswith(EXEC)
        attempts += 1
    return attempts


def aborted(root, diff, tree):
    old = root / "base"
    before = {b"a": b"a" * 64000, b"m": b"remove"}
    saved = snapshot(tree, old, before)
    attempts = 0
    for name, size in (("oversize", CAPACITY), ("corrupt", 12017)):
        new = root / name
        after = {b"a": b"b" * 64000, b"z": b"\xc7" * size}
        target = snapshot(tree, new, after)
        if name == "corrupt":
            data = bytearray(new.read_bytes())
            data[data.index(b"\xc7" * 256)] ^= 1
            new.write_bytes(data)
        for first, second, base, wanted in ((old, new, saved, after), (new, old, target, before)):
            clone = root / f"unchanged-{attempts}"
            run(tree, clone, "restore", data=base)
            prefix = compare(diff, first, second, fail=True)
            assert prefix.startswith(MULTI + command(b"SET", b"a", wanted[b"a"]))
            assert not prefix.endswith(EXEC)
            pipe(diff, tree, first, second, clone, fail=True)
            check(tree, clone, base)
            attempts += 1
    return attempts


def main(root, diff, tree):
    keys = {
        b"": b"",
        b"\0": b"\t\r\n",
        b"\0\0": b"same",
        b"z": b"same",
        b"z\xff": MULTI + EXEC,
        b"\xff" * 512: bytes(range(256)) * 4,
    }
    cases = [({}, {}), ({}, keys), (keys, {}), (keys, keys), mixed()]
    commands = 0
    for i, (before, after) in enumerate(cases):
        commands += round_trip(root / str(i), diff, tree, before, after, i == len(cases) - 1)
    rejected = refusals(root, diff, tree) + inconsistent(root, diff, tree)
    interrupted = aborted(root, diff, tree)
    assert len(cases) >= 5 and commands >= 1300 and rejected >= 24 and interrupted >= 4
    print(f"{len(cases)} tree pairs, {commands} changes, {rejected} errors, {interrupted} aborted streams")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("tree_diff", type=Path)
    parser.add_argument("btree", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        main(Path(directory), args.tree_diff.resolve(), args.btree.resolve())
