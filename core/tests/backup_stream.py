import argparse
import os
from pathlib import Path
import random
import re
import select
import signal
import subprocess
import sys
import tempfile
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
from btree_archive import archive, check, run


def recipe(root, action, source, output, fail=False):
    before = set(root.rglob("*"))
    command = ["/bin/bash", "backup.sh", action, source, output.relative_to(root)]
    done = subprocess.run(command, cwd=root, capture_output=True, timeout=30)
    if fail:
        assert done.returncode > 0 and done.stderr, (command, done)
    else:
        assert done.returncode == 0 and not done.stderr, (command, done)
        assert output.is_file() and output.stat().st_mode & 0o077 == 0
        before.add(output)
    assert set(root.rglob("*")) == before, (command, list(root.rglob("*")))


def pipeline(root, command, statuses, data=b""):
    script = command + '\nprintf "%s\\n" "${PIPESTATUS[@]}"'
    done = subprocess.run(
        ["/bin/bash", "-c", script], cwd=root, input=data, capture_output=True, timeout=30
    )
    assert done.returncode == 0 and tuple(map(int, done.stdout.split())) == statuses, done
    assert bool(done.stderr) == any(statuses), done


def flipped(data, at):
    changed = bytearray(data)
    changed[at] ^= 1
    return bytes(changed)


def damaged(root, frame, second, data):
    tree = root / "btree"
    db, source = root / "partial", root / "damaged.lz4"
    short = subprocess.run(
        [root / "lz4", "-z"], input=data[:-1], capture_output=True, check=True, timeout=30
    ).stdout
    cases = (
        (flipped(frame, 6), 1, 0),
        (frame[:second + 11], 1, 65536),
        (flipped(frame, second + 4), 1, 65536),
        (frame[:-1], 1, len(data)),
        (flipped(frame, -1), 1, len(data)),
        (short, 0, len(data) - 1),
    )
    attempts = 0
    for bad, code, count in cases:
        decoded = subprocess.run([root / "lz4", "-d"], input=bad, capture_output=True, timeout=30)
        assert decoded.returncode == code and decoded.stdout == data[:count], (code, count)
        complete = count == len(data)
        run(tree, db, "restore", data=archive([]))
        pipeline(root, "./lz4 -d | ./btree partial restore", (code, 0 if complete else 2), bad)
        check(tree, db, data if complete else archive([]))
        db.unlink()
        source.write_bytes(bad)
        recipe(root, "restore", source, root / "rejected.db", fail=True)
        attempts += 1
    return attempts


def send_fragments(reader, writer, decoder, frame, second):
    ends = [1, 3, 4, 6, 7, 8, 11, *range(1024, second, 2048), second, second + 1]
    at = 0
    for end in ends:
        writer.write(frame[at:end])
        writer.flush()
        until = time.monotonic() + 5
        while select.select([reader], [], [], 0)[0]:
            assert decoder.poll() is None and time.monotonic() < until, (at, end)
            time.sleep(0.001)
        at = end
    return at, len(ends)


def fragmented(root, frame, second, data, interrupt):
    db = root / ("interrupted" if interrupt else "fragmented")
    tree = root / "btree"
    run(tree, db, "restore", data=archive([]))
    read, write = os.pipe()
    with (
        os.fdopen(read, "rb") as reader,
        os.fdopen(write, "wb") as writer,
        subprocess.Popen([root / "lz4", "-d"], stdin=reader, stdout=subprocess.PIPE) as decoder,
        subprocess.Popen([tree, db, "restore"], stdin=decoder.stdout, stderr=subprocess.PIPE) as restore,
    ):
        decoder.stdout.close()
        try:
            at, pieces = send_fragments(reader, writer, decoder, frame, second)
            reader.close()
            if interrupt:
                decoder.terminate()
                assert decoder.wait(10) == -signal.SIGTERM
            else:
                writer.write(frame[at:])
        finally:
            writer.close()
        if not interrupt:
            assert decoder.wait(10) == 0
        assert restore.wait(10) == (2 if interrupt else 0), restore.stderr.read()
        assert bool(restore.stderr.read()) == interrupt
    check(tree, db, archive([]) if interrupt else data)
    return pieces


def late_failures(root, source, backup):
    for name, condition, fault, action, given in (
        ("lz4", '"$1" = -d', "exit 1", "save", source),
        ("btree", '"$2" = dump', "exit 2", "restore", backup),
        ("btree", '"$2" = dump', "echo warning >&2", "restore", backup),
        ("btree", '"$2" = dump', "printf x", "restore", backup),
    ):
        tool, original = root / name, root / "original"
        tool.rename(original)
        tool.write_text(
            '#!/bin/sh\n./original "$@" || exit $?\n'
            f'if [ {condition} ]; then {fault}; fi\n'
        )
        tool.chmod(0o700)
        recipe(root, action, given, root / "rejected", fail=True)
        original.replace(tool)


def main(root):
    doc = Path(__file__).resolve().parents[2] / "docs/programs/backup.md"
    (script,) = re.findall(r"^```bash\n(.*?)^```$", doc.read_text(), re.M | re.S)
    (root / "backup.sh").write_text(script)
    tree = root / "btree"
    rng = random.Random(328)
    rows = [(b"", b"\x00\t\n\xff")]
    rows += [(bytes([k, 0, 255]), rng.randbytes(4097)) for k in range(64)]
    rows.append((b"\xff" * 512, bytes(range(256)) * 1024))
    data = archive(rows)
    source = root / "source"
    run(tree, source, "restore", data=data)
    check(tree, source, data)
    pipeline(
        root,
        "./btree source dump | ./lz4 -z -B4 -BX | ./lz4 -d | ./btree copy restore",
        (0, 0, 0, 0),
    )
    check(tree, root / "copy", data)
    folder = root / "new files"
    folder.mkdir()
    backup, restored = folder / "backup.lz4", folder / "copy.db"
    recipe(root, "save", source, backup)
    recipe(root, "restore", backup, restored)
    check(tree, restored, data)
    frame = backup.read_bytes()
    assert frame[:6] == bytes.fromhex("04224d187440")
    assert 2 * 65536 < len(frame) < len(data)
    second = 7 + 4 + (int.from_bytes(frame[7:11], "little") & 0x7fffffff) + 4
    pieces = fragmented(root, frame, second, data, False)
    interrupted = fragmented(root, frame, second, data, True)
    attempts = damaged(root, frame, second, data)
    pipeline(root, "./btree missing dump | ./lz4 -z > empty.lz4", (2, 0))
    recipe(root, "save", root / "missing", folder / "unused", fail=True)
    protected = folder / "existing"
    protected.write_bytes(b"keep")
    recipe(root, "save", source, protected, fail=True)
    recipe(root, "restore", backup, protected, fail=True)
    assert protected.read_bytes() == b"keep"
    late_failures(root, source, backup)
    assert len(rows) >= 66 and min(pieces, interrupted) >= 32 and attempts >= 6
    print(f"{len(rows)} binary entries, {pieces} fragments, 1 interruption, {attempts} rejected backups")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("btree", type=Path)
    parser.add_argument("lz4", type=Path)
    parser.add_argument("cmp", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        (root / "btree").symlink_to(args.btree.resolve())
        (root / "lz4").symlink_to(args.lz4.resolve())
        (root / "cmp").symlink_to(args.cmp.resolve())
        main(root)
