import json
import os
from pathlib import Path
import random
import select
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from btree_archive import archive, check, command, run
from json_lines import LIMIT, check as encoded


MULTI = command(b"MULTI")
EXEC = command(b"EXEC")
ID = '["id"]'
SEED = 27456


def entries(data, path):
    parts = json.loads(path)
    lines = data.split(b"\n")
    for i, row in enumerate(lines):
        if i + 1 < len(lines):
            row = row.removesuffix(b"\r")
        elif not row:
            break
        key = json.loads(row)
        for part in parts:
            key = key[part]
        yield key.encode(), row


def frames(pairs):
    return b"".join(command(b"SET", key, row) for key, row in pairs)


def pipeline(tool, store, file, path, data, failure=b""):
    with subprocess.Popen(
        [store, file, "batch"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE
    ) as sink:
        source = subprocess.run(
            [tool, path], input=data, stdout=sink.stdin, stderr=subprocess.PIPE, timeout=30
        )
        out, err = sink.communicate(timeout=30)
        assert (source.returncode, source.stderr) == (int(bool(failure)), failure)
        assert (sink.returncode, out, err) == (
            (2, b"", b"invalid transaction batch\n") if failure else (0, b"", b"")
        )


def ingest(tool, store, file, model, path, data):
    pairs = list(entries(data, path))
    encoded(tool, [path], data, MULTI + frames(pairs) + EXEC)
    pipeline(tool, store, file, path, data)
    model.update(pairs)
    check(store, file, archive(sorted(model.items())))


def import_rows(tool, store, file):
    model = {b"untouched": b"old\0value", b"replace": b"old"}
    run(store, file, "restore", data=archive(sorted(model.items())))
    ingest(tool, store, file, model, ID, b"")
    ingest(tool, store, file, model, "[]", b'""\n"hello"\r\n"\\ud83d\\ude00"')
    rows = [
        br'  {"id":"replace","n":18446744073709551615987654321}  ',
        br'{"id":"old","\u0069d":"\u0000\t\r\n*1\r\n$4\r\nEXEC\r\n","n":1e-400}',
        br'{"id":"\u0068ello","n":-0.0000E+00}',
        br'{"id":"\n","quote":"\""}',
        br'{"id":"hello","n":null}' + b"\t",
        b'{"id":"' + br"\ud83d\ude00" * 128 + b'"}',
    ]
    ingest(tool, store, file, model, ID, b"\r\n".join(rows) + b"\r\n")
    assert run(store, file, "get", "hello") == rows[4] + b"\n"
    prefix = b'{"id":"' + b"k" * 512 + b'","value":"'
    huge = prefix + b"x" * (LIMIT - len(prefix) - 2) + b'"}'
    ingest(tool, store, file, model, ID, b'{"id":"first"}\n' + huge + b'\n{"id":"last"}\r')


def survey(tool, store, file):
    rng = random.Random(SEED)
    path = r'["items",1,"\u0069d"]'
    keys = ["", "\n", "\0", "😀", "é", "e\u0301", "雪", "a.b", "\\", '"']
    keys += [f"key{i}\r\n{rng.choice(keys)}" for i in range(240)]
    rows = []
    for i in range(1024):
        item = {"id": rng.choice(keys), "seq": i, "v": rng.getrandbits(240)}
        row = {"items": [{"ignored": [1, {"id": "wrong"}]}, item]}
        row["pad"] = "x" * rng.choice([1, 3, 100, 1024, 4032])
        rows.append(json.dumps(row, ensure_ascii=i % 2 == 0).encode())
    data = b"".join(row + rng.choice([b"\n", b"\r\n"]) for row in rows)
    model = {}
    ingest(tool, store, file, model, path, data)
    assert len(data) > LIMIT and len(rows) >= 1000 and 190 <= len(model) <= 250
    print(f"JSON batch seed {SEED}, {len(rows)} writes, {len(model)} distinct keys")


def refused(tool, store, file):
    base = archive([(b"prior", b"unchanged")])
    run(store, file, "restore", data=base)
    begin = b'{"id":"prior","x":1}\n{"id":"new"}\n'
    partial = MULTI + frames(entries(begin, ID))
    failures = [
        (b'{"id":"valid","x":', b"invalid JSON"),
        (b'{"id":"valid","x":1e400}', b"number out of range"),
        (br'{"id":"\ud800"}', b"invalid JSON"),
        (b"\n", b"invalid JSON"),
        (b'{"key":"no"}', b"key path is missing"),
        (b'{"id":"bad","id":null}', b"key must be a string"),
        (b'{"id":123}', b"key must be a string"),
        (b'{"id":true}', b"key must be a string"),
        (b'{"id":[]}', b"key must be a string"),
        (b'{"id":{}}', b"key must be a string"),
        (b'{"id":"' + b"a" * 513 + b'"}', b"key exceeds 512 bytes"),
        (b'{"id":"' + br"\ud83d\ude00" * 129 + b'"}', b"key exceeds 512 bytes"),
        (b" " * (LIMIT + 1), b"line exceeds 1048576 bytes"),
    ]
    for row, reason in failures:
        error = b"json_batch: line 3: " + reason + b"\n"
        encoded(tool, [ID], begin + row, partial, 1, error)
        pipeline(tool, store, file, ID, begin + row, error)
        check(store, file, base)
    for args in ([], [ID, ID]):
        encoded(tool, args, begin, b"", 2, b"""usage: json_batch '["key",0]'\n""")
    encoded(
        tool, ["[false]"], begin, b"", 2,
        b"json_batch: expected a JSON array of keys or unsigned indices\n",
    )
    assert len(failures) >= 12
    print(f"{len(failures)} rejected final records, prior tree checked after each one")


def receive(pipe, expected):
    received = bytearray()
    while len(received) < len(expected):
        if not select.select([pipe], [], [], 5)[0]:
            raise AssertionError(f"no frame before EOF, received {received!r}")
        chunk = pipe.read(len(expected) - len(received))
        if not chunk:
            raise AssertionError(f"truncated frame {received!r}")
        received.extend(chunk)
    assert received == expected, (received, expected)
    return received


def start(tool):
    return subprocess.Popen(
        [tool, ID], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
        bufsize=0, restore_signals=False,
    )


def fragmented(tool, store, file):
    pieces = [
        b'{"id":"a"}\n{"id":"\xf0',
        b'\x9f\x98\x80"}\r\n{"id":"\\u',
        b'0000"}\n{"id":"b"}\r',
        b'\n{"id":"a","v":',
    ]
    final = b"42}"
    pairs = list(entries(b"".join(pieces) + final, ID))
    with start(tool) as child:
        sent = receive(child.stdout, MULTI)
        for piece, pair in zip(pieces, pairs[:-1], strict=True):
            count = child.stdin.write(piece)
            assert count == len(piece)
            sent += receive(child.stdout, frames([pair]))
        out, err = child.communicate(final, timeout=10)
        assert (child.returncode, out, err) == (0, frames(pairs[-1:]) + EXEC, b"")
    run(store, file, "batch", data=sent + out)
    check(store, file, archive(sorted(dict(pairs).items())))


def failed_io(tool, store, file):
    first = b'{"id":"replace"}\n'
    base = archive([(b"replace", b"old")])
    run(store, file, "restore", data=base)
    read, write = os.pipe()
    with os.fdopen(read, "rb") as source, os.fdopen(write, "wb") as sink:
        os.set_blocking(read, False)
        sink.write(first + b'{"id":"partial')
        sink.flush()
        failed = subprocess.run([tool, ID], stdin=source, capture_output=True, timeout=10)
        assert (failed.returncode, failed.stdout, failed.stderr) == (
            3, MULTI + frames(entries(first, ID)), b"json_batch: line 2: read failed\n"
        )
        run(store, file, "batch", data=failed.stdout, code=2)
        check(store, file, base)
    for tail in (b'{"id":"new"}\n', b""):
        with start(tool) as child:
            written = child.stdin.write(first)
            assert written == len(first)
            sent = receive(child.stdout, MULTI + frames(entries(first, ID)))
            child.stdout.close()
            if tail:
                child.stdin.write(tail)
            child.stdin.close()
            code = child.wait(timeout=10)
            message = child.stderr.read()
            context = b": line 2" if tail else b""
            assert (code, message) == (3, b"json_batch" + context + b": write failed\n")
        run(store, file, "batch", data=sent, code=2)
        check(store, file, base)


if __name__ == "__main__":
    tool, store = sys.argv[1:]
    with tempfile.TemporaryDirectory() as folder:
        root = Path(folder)
        import_rows(tool, store, root / "import")
        survey(tool, store, root / "survey")
        refused(tool, store, root / "refused")
        fragmented(tool, store, root / "fragmented")
        failed_io(tool, store, root / "failures")
