import os
from pathlib import Path
import platform
import resource
import signal
import subprocess
import sys
import tempfile
import unittest

CORE = Path(__file__).resolve().parents[1]
PEL = CORE.parent / "bin/pel"
SOURCE = CORE / "examples/squeeze.pel"


def build(directory, system):
    program = directory / f"squeeze-{system}"
    entry = ["--fixed-start"] if system == "linux" else []
    subprocess.run([PEL, "build", SOURCE, "squeeze", "--system", system, *entry,
                    "--room", "room=65536", "-o", program], check=True, timeout=120)
    return program


class Squeeze(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if platform.machine() not in ("arm64", "aarch64") or sys.platform not in ("darwin", "linux"):
            raise unittest.SkipTest("native ARM64 required")
        work = tempfile.TemporaryDirectory()
        cls.addClassCleanup(work.cleanup)
        cls.root = Path(work.name)
        cls.path = cls.root / "input with spaces"
        cls.tool = build(cls.root, "linux")
        if sys.platform == "darwin":
            cls.tool = build(cls.root, "macos")

    def check(self, code, expected, *args):
        p = subprocess.run([self.tool, *args], input=b"unused\n", capture_output=True, timeout=5)
        self.assertEqual((p.returncode, p.stdout, p.stderr), (code, expected, b""))

    def test_empty_and_nonempty_lines(self):
        for data, expected in (
            (b"", b""),
            (b"\n\n\n", b"\n"),
            (b"x\n\ny\n", b"x\n\ny\n"),
            (b"\n\nfirst\n\n\n\nlast", b"\nfirst\n\nlast"),
            (b"a\n \n\t\n\r\n\r\n\n\n\x00\xff\n\n\n", b"a\n \n\t\n\r\n\r\n\n\x00\xff\n\n"),
        ):
            with self.subTest(data=data):
                self.path.write_bytes(data)
                self.check(0, expected, self.path)
                self.assertEqual(self.path.read_bytes(), data)

    def test_runs_cross_read_boundaries(self):
        for n in (65534, 65535, 65536, 65537):
            with self.subTest(n=n):
                first = b"x" * n
                self.path.write_bytes(first + b"\n" * 131075 + b"tail")
                self.check(0, first + b"\n\ntail", self.path)

    def test_short_write_then_error(self):
        def limit_output():
            signal.signal(signal.SIGXFSZ, signal.SIG_IGN)
            resource.setrlimit(resource.RLIMIT_FSIZE, (4093, 4093))

        self.path.write_bytes(b"\n\n\nx" + b"a" * 8192)
        output = self.root / "partial"
        with output.open("wb") as sink:
            p = subprocess.run([self.tool, self.path], stdout=sink, stderr=subprocess.PIPE,
                               preexec_fn=limit_output, timeout=5)
        self.assertEqual((p.returncode, p.stderr), (1, b""))
        self.assertEqual(output.read_bytes(), b"\nx" + b"a" * 4091)

    def test_usage_and_file_errors(self):
        self.path.write_bytes(b"data")
        self.check(2, b"")
        self.check(2, b"", "")
        self.check(2, b"", self.path, self.path)
        self.check(1, b"", self.root / "missing")
        self.check(1, b"", self.root)
        with open(os.devnull, "rb") as source:
            p = subprocess.run([self.tool, self.path], stdout=source, stderr=subprocess.PIPE, timeout=5)
            self.assertEqual((p.returncode, p.stderr), (1, b""))


if __name__ == "__main__":
    unittest.main()
