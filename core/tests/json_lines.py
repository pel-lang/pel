import json
import os
import random
import select
import subprocess
import sys


LIMIT = 1 << 20
SEED = 739415
KEYS = ["", "items", "0", "a.b", "\0", "\n", 'a"b', "\\", "é", "e\u0301", "雪", "😀"]


def check(tool, args, text, output, status=0, errors=b""):
    run = subprocess.run([tool, *args], input=text, capture_output=True, timeout=10)
    if (run.returncode, run.stderr) != (status, errors):
        raise AssertionError((args, run.returncode, run.stderr, status, errors))
    if run.stdout != output:
        offset = next(
            (i for i, (a, b) in enumerate(zip(run.stdout, output)) if a != b),
            min(len(run.stdout), len(output)),
        )
        raise AssertionError(
            (args, offset, run.stdout[offset : offset + 100], output[offset : offset + 100])
        )


def exact(tool):
    values = [
        b'""',
        br'"\u0000\b\f\r\t\n\"\\\/\uD83d\uDE00"',
        b'"\xf0\x9f\x98\x80"',
        b"18446744073709551615987654321",
        b"-9223372036854775809",
        b"-0",
        b"-0.00000",
        b"1.23456789012345678901234567890E+003",
        b"1e-400",
        b"true",
        b"false",
        b"null",
        b"[]",
        b"{}",
        br'{ "x": [1 , 2, {}, []], "x" : "]}\"\\[" }',
        br'["],", null, {"a": "b}"}, -1.0e+02]',
    ]
    rows = [
        br'{"unused":[{"k":true},[1,2],"[,{}]\""],"x":0,"\u0078" : [ {}, '
        + value
        + b' ,null], "tail":false}'
        for value in values
    ]
    expected = b"".join(value + b"\n" for value in values)
    check(tool, ['["x",1]'], b"\r\n".join(rows), expected)
    check(tool, ["[]"], b" \t" + b"\t\r\n ".join(values) + b"\r\n", expected)
    check(tool, ["[]"], b"", b"")
    check(tool, [r'["\u0000",""]'], br'{"\u0000":{"":7}}', b"7\n")
    check(tool, ['["0"]'], b'{"0":3}\n[4]\nnull\n', b"3\nnull\nnull\n")
    check(tool, ["[-0]"], b'{"0":3}\n[4]\nnull\n', b"null\n4\nnull\n")
    check(tool, ["[18446744073709551615]"], b"[12,13]\n", b"null\n")
    check(tool, ['["a","x"]'], br'{"a":{"x":5},"\u0061":null}', b"null\n")
    check(tool, ['["é"]'], br'{"e\u0301":1,"\u00e9":2}', b"2\n")


def pick(value, path):
    for key in path:
        if isinstance(key, str) and isinstance(value, dict) and key in value:
            value = value[key]
        elif isinstance(key, int) and isinstance(value, list) and key < len(value):
            value = value[key]
        else:
            return False, None
    return True, value


def survey(tool):
    rng = random.Random(SEED)

    def sample(depth):
        if depth and rng.randrange(2):
            if rng.randrange(2):
                return [sample(depth - 1) for _ in range(rng.randrange(5))]
            return {rng.choice(KEYS): sample(depth - 1) for _ in range(rng.randrange(5))}
        return rng.choice([None, False, True, rng.choice(KEYS), rng.getrandbits(250), rng.random()])

    total = hits = 0
    for _ in range(32):
        path = [rng.choice([*KEYS, 0, 1, 2, 3]) for _ in range(rng.randrange(1, 6))]
        arg = json.dumps(path, ensure_ascii=rng.choice([True, False]))
        data = bytearray()
        expected = bytearray()
        for i in range(80):
            value = sample(3)
            if i % 3:
                for key in reversed(path):
                    if isinstance(key, str):
                        value = {"before": sample(1), key: value, "after": sample(1)}
                    else:
                        value = [sample(1) for _ in range(key)] + [value, sample(1)]
            ascii_only = rng.choice([True, False])
            separators = rng.choice([(",", ":"), (", ", ": "), (",\t", " :\t")])

            def encode(item):
                return json.dumps(item, ensure_ascii=ascii_only, separators=separators).encode()

            row = encode(value)
            found, selected = pick(json.loads(row), path)
            data.extend(b" " + row + rng.choice([b"\n", b"\t\r\n"]))
            expected.extend(encode(selected) + b"\n")
            hits += found
            total += 1
        check(tool, [arg], data, expected)
    assert hits >= 1500 and total - hits >= 500
    print(f"JSON Lines seed {SEED}, {total} records, {hits} matches, {total - hits} missing")


def failures(tool):
    usage = b"""usage: json_lines '["key",0]'\n"""
    for args in ([], ["[]", "[]"]):
        check(tool, args, b"1\n", b"", 2, usage)
    bad = b"json_lines: expected a JSON array of keys or unsigned indices\n"
    for path in (
        "", "{}", '"k"', "[false]", "[null]", "[-1]", "[1.0]", "[0e0]", "[[]]",
        "[{}]", "[0,]", "[] []", "[18446744073709551616]", r'["\ud800"]',
    ):
        check(tool, [path], b"1\n", b"", 2, bad)
    prefix = b'{"k":"before"}\n' * 11
    expected = b'"before"\n' * 11
    for row in (
        b"", b"  \r", b"01", b"1 2", b'{"k":7,"x":}', b'{"k":7}!', b'{"k":7,}',
        b'{"k":"\xc0\x80"}', br'{"k":"\ud800"}', b"\xef\xbb\xbf1", b'"\0"', b"[1,]",
    ):
        check(
            tool, ['["k"]'], prefix + row + b'\n{"k":5}\n', expected, 1,
            b"json_lines: line 12: invalid JSON\n",
        )
    check(tool, ["[]"], b"1\n{", b"1\n", 1, b"json_lines: line 2: invalid JSON\n")
    check(
        tool, ['["k"]'], b'{"k":7,"other":1e400}\n', b"", 1,
        b"json_lines: line 1: number out of range\n",
    )
    with open(os.devnull, "wb") as sink, open(os.devnull, "rb") as source:
        done = subprocess.run([tool, "[]"], stdin=sink, capture_output=True, timeout=10)
        assert (done.returncode, done.stdout, done.stderr) == (
            3, b"", b"json_lines: line 1: read failed\n"
        )
        for path in ("[]", '["missing"]'):
            done = subprocess.run(
                [tool, path], input=b"7\n", stdout=source, stderr=subprocess.PIPE, timeout=10
            )
            assert (done.returncode, done.stderr) == (3, b"json_lines: line 1: write failed\n")
        done = subprocess.run([tool], stderr=source, timeout=10)
        assert done.returncode == 3


def boundaries(tool):
    path = '["' + "x" * 16380 + '"]'
    check(tool, [path], b'{"' + b"x" * 16380 + b'":1}', b"1\n")
    check(tool, [path + " "], b"", b"", 2, b"json_lines: path exceeds 16384 bytes\n")
    large = b'"' + b"x" * (LIMIT - 2) + b'"'
    check(tool, ["[]"], b"0\n" + large + b"\n" + large, b"0\n" + large + b"\n" + large + b"\n")
    for tail in (b"", b"\nfalse\n"):
        check(
            tool, ["[]"], b"1\n " + large + tail, b"1\n", 1,
            b"json_lines: line 2: line exceeds 1048576 bytes\n",
        )
    deep = b"[" * 4096 + b"123" + b"]" * 4096
    check(tool, ["[0]"], deep, deep[1:-1] + b"\n")
    check(tool, ["[" + "0," * 4095 + "0]"], deep, b"123\n")


def fragmented(tool):
    steps = [
        (b'{"k":1}\n{"k":"\xf0', b"1\n"),
        (b'\x9f\x98\x80"}\r\n{"k":"\\', b'"\xf0\x9f\x98\x80"\n'),
        (b'u1234"}\n{"k":-1e', br'"\u1234"' + b"\n"),
        (b'+002}\n{"k":[1,2]}\r', b"-1e+002\n"),
        (b'\n{"k":true', b"[1,2]\n"),
    ]
    with subprocess.Popen(
        [tool, '["k"]'], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
        stderr=subprocess.PIPE, bufsize=0,
    ) as child:
        for piece, answer in steps:
            written = child.stdin.write(piece)
            assert written == len(piece)
            if not select.select([child.stdout], [], [], 5)[0]:
                raise AssertionError(f"no answer before EOF for {piece!r}")
            got = child.stdout.read(100)
            assert got == answer, (piece, got, answer)
        out, err = child.communicate(b"}", timeout=10)
        assert (child.returncode, out, err) == (0, b"true\n", b"")


if __name__ == "__main__":
    (exe,) = sys.argv[1:]
    exact(exe)
    failures(exe)
    boundaries(exe)
    fragmented(exe)
    survey(exe)
