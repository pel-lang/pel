from hashlib import sha256
import json
import os
from pathlib import Path
import platform
import random
import select
import subprocess
import sys
import tempfile
import unittest

CORE = Path(__file__).resolve().parents[1]
PEL = CORE.parent / "bin/pel"
SOURCE = CORE / "examples/wc_bytes.pel"
SIZE = 65536
CALL = """#include "wc.h"
int main(void) {
    static unsigned char room[65536];
    return wc(room, sizeof room);
}
"""


def command(*args, status=0):
    result = subprocess.run([PEL, *args], capture_output=True, timeout=240)
    if result.returncode != status:
        raise AssertionError((args, result.returncode, result.stdout, result.stderr))
    if "--json" in args:
        return json.loads(result.stdout)
    return result


def linux(source, target, size=SIZE, status=0):
    return command("build", source, "wc", "--system", "linux", "--room", f"room={size}", "-o", target, status=status)


def native(source, root):
    target = root / "counter"
    if sys.platform == "linux":
        linux(source, target)
    else:
        command("build", source, "wc", "--library", "-o", root / "wc.o")
        (root / "main.c").write_text(CALL)
        subprocess.run(["cc", "main.c", "wc.o", "-o", target], cwd=root, check=True)
    return target


def samples():
    yield from (b"", b"x", b"\n", b"\0\0\r\n", b"abc\npartial", bytes(range(256)))
    rng = random.Random(3701)
    for size in (9, 10, 99, 100, 999, 1000, SIZE - 1, SIZE, SIZE + 1, 2 * SIZE - 1, 2 * SIZE, 2 * SIZE + 1):
        yield b"\n" * size
        yield rng.randbytes(size)
    for _ in range(40):
        yield rng.randbytes(rng.randrange(3 * SIZE))
    yield b"word\r\n" * 3000000 + b"tail"


class ByteCount(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if platform.machine() not in ("arm64", "aarch64") or sys.platform not in ("darwin", "linux"):
            raise unittest.SkipTest("native ARM64 required")
        work = tempfile.TemporaryDirectory()
        cls.addClassCleanup(work.cleanup)
        cls.tool = native(SOURCE, Path(work.name))

    def test_counts(self):
        for i, data in enumerate(samples()):
            with self.subTest(case=i, size=len(data)):
                done = subprocess.run([self.tool], input=data, capture_output=True, timeout=10)
                self.assertEqual((done.returncode, done.stdout, done.stderr), (0, f"{len(data)}\n".encode(), b""))

    def test_fragmented_input(self):
        chunks = [b"\r", b"\n", b"\0", b"last", b"\xff\n", b"line"]
        with subprocess.Popen([self.tool], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                              stderr=subprocess.PIPE, bufsize=0) as child:
            for piece in chunks:
                self.assertEqual(child.stdin.write(piece), len(piece))
                self.assertFalse(select.select([child.stdout], [], [], 0.01)[0])
            out, err = child.communicate(timeout=5)
            size = sum(map(len, chunks))
            self.assertEqual((child.returncode, out, err), (0, f"{size}\n".encode(), b""))

    def test_descriptor_errors(self):
        with open(os.devnull, "wb") as sink, open(os.devnull, "rb") as source:
            read = subprocess.run([self.tool], stdin=sink, capture_output=True, timeout=5)
            self.assertEqual((read.returncode, read.stdout, read.stderr), (1, b"", b""))
            write = subprocess.run([self.tool], input=b"abc\n", stdout=source, stderr=subprocess.PIPE, timeout=5)
            self.assertEqual((write.returncode, write.stderr), (2, b""))

    def test_counter_near_limit(self):
        limit = 2**64 - 1
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            source = root / "near.pel"
            source.write_text(SOURCE.read_text().replace("let mut bytes = 0;", f"let mut bytes = {limit - 3};"))
            tool = native(source, root)
            for n in range(6):
                done = subprocess.run([tool], input=b"x" * n, capture_output=True, timeout=5)
                expected = (0, f"{limit - 3 + n}\n".encode(), b"") if n <= 3 else (3, b"", b"")
                self.assertEqual((done.returncode, done.stdout, done.stderr), expected)


class ByteCountProcess(unittest.TestCase):
    def test_entry_and_output(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            exe, proof = root / "counter", root / "proof"
            self.assertIn(b"requires", linux(SOURCE, exe, 20, status=2).stderr)
            self.assertFalse(exe.exists())
            linux(SOURCE, exe)
            args = ("wc", "--process", "--program", exe, "--json")
            made = command("check", SOURCE, *args, "--out", proof)
            self.assertTrue(made["accepted"])
            self.assertEqual(made["program_status"], "entry-to-exit-request")
            data = exe.read_bytes()
            received = command("verify", proof, SOURCE, *args, "--python")
            self.assertTrue(received["accepted"])
            receipt = received["receipt"]
            self.assertTrue(receipt["Python"])
            self.assertEqual(receipt["Linked"], sha256(data).hexdigest())
            self.assertEqual(receipt["Room"], SIZE)
            body = (proof / "body.bin").read_bytes()
            start = made["program"]["at"]
            self.assertEqual(body, data[start:start + len(body)])
            stale = root / "changed.pel"
            stale.write_text(SOURCE.read_text().replace("b'\\n'", "b'!'"))
            self.assertFalse(command("verify", proof, stale, *args, status=1)["accepted"])
            linux(SOURCE, exe, 21)
            self.assertEqual(body, exe.read_bytes()[start:start + len(body)])
            self.assertFalse(command("verify", proof, SOURCE, *args, status=1)["accepted"])


if __name__ == "__main__":
    unittest.main()
