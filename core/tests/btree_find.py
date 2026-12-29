import json
import random
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from btree_specs import translate

ROOT = Path(__file__).resolve().parents[2]
PAGE = 4096
RUNNER = """#include "find.h"
#include <stdio.h>

int main(void) {
    uint8_t p[4096], key[1024];
    uint16_t n;
    while (fread(&n, sizeof n, 1, stdin) == 1) {
        if (n > sizeof key || fread(p, 1, sizeof p, stdin) != sizeof p || fread(key, 1, n, stdin) != n)
            return 2;
        struct find_result found = find(p, sizeof p, key, n);
        View page = {p, sizeof p}, query = {key, n};
        U count = s_cells(page);
        U facts[] = {found.first, found.second, s_indexed_for(page, query, count),
                     s_key_rank(page, query, count), s_key_present(page, query, count)};
        if (!s_page_safe(page) || fwrite(facts, sizeof facts, 1, stdout) != 1) return 3;
    }
    return ferror(stdin) || ferror(stdout);
}
"""


def page(keys, skip, *, leaf=True, far=False):
    raw = bytearray(PAGE)
    top = PAGE
    for i, key in enumerate(keys):
        tail = (12 if far else 0) if leaf else 8
        top -= 2 + len(key) + tail
        assert 32 + 8 * len(keys) <= top and skip <= len(key) <= 512
        struct.pack_into("<H", raw, top, tail)
        raw[top + 2 : top + 2 + len(key)] = key
        head = int.from_bytes(key[skip : skip + 4].ljust(4, b"\0"), "big")
        struct.pack_into("<HHI", raw, 32 + 8 * i, len(key) + 32768 * far, top, head)
    struct.pack_into("<BBHHHH", raw, 12, 1, int(not leaf), len(keys), top, 0, skip)
    return raw


def trials(seed):
    rng = random.Random(seed)
    edge = [
        b"",
        b"\0",
        b"\0\0",
        b"\0\0\0",
        b"\0\0\0\0",
        b"\xff",
        b"\xff" * 4,
        b"\xff" * 5,
    ]
    for keys in [
        [],
        [b""],
        edge,
        [bytes([i]) for i in range(256)],
        [i.to_bytes(2, "big") for i in range(338)],
    ]:
        yield keys, 0, edge + keys + [b"\1", b"\xff" * 512], {}
    packed = sorted(
        [b""] + [bytes([n]) for n in range(256)] + [bytes([0, n]) for n in range(103)]
    )
    yield packed, 0, packed + edge, {}
    for n in range(513):
        prefix = rng.randbytes(n)
        suffixes = [b"", b"\0", b"\xff", b"\0" * 4, b"same\0", b"same\x80", b"same\xff"]
        keys = sorted(prefix + suffix for suffix in suffixes if n + len(suffix) <= 512)
        probes = keys + [
            prefix[: max(n - 1, 0)],
            prefix + b"same",
            prefix + b"\xff" * 4,
        ]
        if n:
            for j in (0, min(7, n - 1), n - 1, rng.randrange(n)):
                probes.append(prefix[:j] + bytes([prefix[j] ^ 128]) + prefix[j + 1 :])
        yield keys, n, probes, {"leaf": n % 3 != 0, "far": n % 3 == 2}
    for n in range(1, 100):
        prefix = rng.randbytes(rng.randrange(7))
        keys = sorted(set(prefix + rng.randbytes(rng.randrange(10)) for _ in range(n)))
        probes = keys + [prefix + rng.randbytes(rng.randrange(10)) for _ in range(n)]
        yield keys, len(prefix), probes, {}


def cases(seed):
    for keys, skip, probes, flags in trials(seed):
        raw = page(keys, skip, **flags)
        for key in probes:
            position = sum(k < key for k in keys)
            present = key in keys
            yield raw, key, (position, present, True, position, present)
    raw = page([b"b", b"a"], 0)
    yield raw, b"a", (0, False, False, 0, True)
    raw = page([b"x"], 0)
    struct.pack_into("<I", raw, 36, 0)
    yield raw, b"x", (1, False, False, 0, True)
    raw = page([b"ax", b"by"], 1)
    yield raw, b"by", (2, False, False, 1, True)
    raw = page([b"same", b"same"], 0)
    yield raw, b"same", (1, True, False, 0, True)


def run(exe, seed):
    inputs = bytearray()
    expected = []
    for raw, key, want in cases(seed):
        inputs.extend(struct.pack("<H", len(key)) + raw + key)
        expected.append(want)
    data = subprocess.run([exe], input=inputs, capture_output=True, check=True).stdout
    got = list(struct.iter_unpack("<5Q", data))
    assert len(got) == len(expected)
    for i, (pair, want) in enumerate(zip(got, expected)):
        assert pair == want, (seed, i, pair, want)
    hits = sum(row[1] for row in expected)
    assert hits > 6000 and len(got) - hits > 5000
    print(f"seed {seed}, {len(got)} calls, {hits} hits and {len(got) - hits} misses")


def pel(*args, status=0):
    cmd = [ROOT / "bin/pel", *args]
    done = subprocess.run(cmd, text=True, capture_output=True)
    assert done.returncode == status, (cmd, done.stdout, done.stderr)
    return done.stdout or done.stderr


def exercise(directory):
    source = directory / "btree_page.pel"
    text = (ROOT / "core/examples/btree_page.pel").read_text()
    assert text.count("\nfn find(") == 1
    source.write_text(text.replace("\nfn find(", "\npub fn find("))
    obj, runner, exe = (directory / name for name in ("find.o", "runner.c", "find"))
    pel("build", "--library", source, "find", "-o", obj)
    runner.write_text(translate(ROOT / "core/examples") + RUNNER)
    subprocess.run(
        ["cc", "-O2", "-Wall", "-Wextra", "-Werror", runner, obj, "-o", exe], check=True
    )
    run(exe, 20261229)

    bundle = directory / "find.proof"
    pel("check", source, "find", "--out", bundle)
    verify = ["verify", bundle, source, "find", "--json"]
    result = json.loads(pel(*verify, "--program", exe, "--python"))
    assert result["accepted"] and result["program"]["name"] == "find"
    print(result["receipt"]["Image"])
    changed = bytearray(exe.read_bytes())
    changed[result["program"]["at"]] ^= 1
    altered = directory / "altered"
    altered.write_bytes(changed)
    assert "does not contain the proved code" in pel(
        *verify, "--program", altered, status=1
    )
    claim = source.read_text()
    wrong = directory / "wrong.pel"
    for clause in (")] == key", "result.0 == key_rank", "result.1 == key_present"):
        assert claim.count(clause) == 1
        wrong.write_text(claim.replace(clause, clause.replace("==", "!=")))
        refusal = json.loads(pel("verify", bundle, wrong, "find", "--json", status=1))
        assert not refusal["accepted"]


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        exercise(Path(folder))
