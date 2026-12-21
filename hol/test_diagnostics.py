from io import BytesIO
import json
import os
from pathlib import Path
import runpy
import signal
import subprocess
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch


HERE = Path(__file__).resolve().parent
build = runpy.run_path(str(HERE / "build.py"))["build"]
library = runpy.run_path(str(HERE / "library.py"))
diagnostics = runpy.run_path(str(HERE / "diagnostics.py"))
FIRST = b"error: trial/main.pel: line 2: the proof fn batch could not be proved\n"
TRACE = b"  TRAIL auto 300 []\n     ON another premise\n" * 1024
LAST = b"  last unresolved goal\n"


class BoundedLog(BytesIO):
    def read(self, size=-1):
        if not 0 < size <= 16384:
            raise AssertionError(f"unbounded diagnostic read {size}")
        return super().read(size)


class Diagnostics(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)

    def supervise(self, text, code=1, report=None):
        args = SimpleNamespace(project=self.root, json=True, timeout=None, memory_mb=None)
        result = {"build_id": "current"}

        def compiler(cmd, stdout, stderr, **kwargs):
            self.assertIs(stdout, stderr)
            stderr.write(text)
            return SimpleNamespace(returncode=code, poll=lambda: code)

        with patch.object(signal, "signal"), patch.object(subprocess, "Popen", compiler), \
                patch.object(subprocess, "run", side_effect=report) as run:
            error = build("pel", args, self.root, result)
            self.assertEqual(run.call_count, int(code == 0))
        return error, result

    def test_build_keeps_the_first_failure_and_tail(self):
        prelude = b"." * (2 * 16384 - 3)
        (kind, detail), _ = self.supervise(prelude + FIRST + TRACE + b"error: subsequent\n" + LAST)
        self.assertEqual(kind, "build")
        self.assertTrue(detail.startswith(FIRST.decode()))
        self.assertTrue(detail.endswith(LAST.decode().strip()))
        self.assertLessEqual(len(detail.encode()), 16384)
        self.assertEqual(detail.count("... output omitted ..."), 1)
        self.assertLessEqual(len(detail.split("... output omitted ...\n")[1].splitlines()), 6)

    def test_failure_kinds_and_labels(self):
        directory = self.root / "build"
        directory.mkdir()
        for identity in ("old", "current"):
            row = dict(status="failed", label="L1", source={"file": "example.pel"}, hash="digest")
            record = dict(schema="pel-link-1", build_id=identity, proved=False, function=identity, labels=[row])
            (directory / f"{identity}.link.json").write_text(json.dumps(record))
        for clue, expected in [(b"", "proof"), (b"cannot lock project build directory", "busy"),
                               (b"contracts differ from", "approval"), (b"proved facts are worse than", "approval"),
                               (b"PEL_APPROVED is set and there is no", "approval"),
                               (b"approved.text does not agree", "approval"),
                               (b"cannot lock project build directory\napproved.text has entries missing", "approval")]:
            with self.subTest(clue=clue):
                text = FIRST.ljust(2 * 16384 - 5, b" ") + clue + TRACE + LAST
                (kind, detail), result = self.supervise(text)
                self.assertEqual(kind, expected)
                self.assertTrue(detail.startswith(FIRST.decode().rstrip()))
                self.assertEqual([g["function"] for g in result["failed_goals"]], ["current"])

    def test_streaming_and_unicode(self):
        excerpt = diagnostics["excerpt"]
        self.assertEqual(excerpt(BoundedLog(b"short\n"))[0], "short")
        self.assertEqual(excerpt(BoundedLog(b"tool"), BoundedLog(b"stopped"))[0], "tool\nstopped")
        self.assertEqual(self.supervise(b"", 13)[0], ("build", "build returned 13"))
        data = FIRST + "증명".encode() * 6000 + LAST
        for limit in (3500, 16384):
            text, _ = excerpt(BoundedLog(data), limit=limit)
            self.assertNotIn("\ufffd", text)
            self.assertTrue(text.startswith(FIRST.decode()) and text.endswith(LAST.decode().strip()))
            self.assertLessEqual(len(text.encode()), limit)
        text, _ = excerpt(BoundedLog(b"error: " + b"\xff" * 2000 + LAST), limit=3500)
        self.assertLessEqual(len(text.encode()), 3500)
        self.assertIn("\ufffd", text)
        self.assertTrue(text.endswith(LAST.decode().strip()))

    def test_library_failure_includes_export_source(self):
        (self.root / "pel.lib.json").write_text('{"name":"example","exports":["sample"]}')
        (self.root / "sample.pel").write_bytes(b"pub fn sample() {\n    broken" + b"x" * 50000 + b"\n}\n")
        args = SimpleNamespace(action="policy", policy=None, jobs=1, timeout=7, fast=False, pel=Path(__file__))

        def fail(cmd, stdout, stderr, timeout, **kwargs):
            self.assertEqual((cmd[1], timeout), ("build", 7))
            stdout.write(TRACE + b"contracts: not under approval\n")
            stderr.write(FIRST + TRACE + LAST)
            return SimpleNamespace(returncode=1)

        with patch.dict(os.environ, clear=True), patch.object(subprocess, "run", fail), \
                patch.object(tempfile, "TemporaryFile", BoundedLog), self.assertRaises(ValueError) as error:
            library["execute"](args, self.root, self.root / "policy", self.root)
        message = str(error.exception)
        self.assertTrue(message.startswith("export example_sample from sample.pel:2\n    broken"))
        self.assertIn(FIRST.decode(), message)
        self.assertTrue(message.endswith(LAST.decode().strip()))
        self.assertNotIn("contracts: not under approval", message)
        self.assertLess(len(message.encode()), 4096)

    def test_source_context_does_not_relabel_a_helper(self):
        source = b"first\n  second\n"
        where = library["source_location"]
        self.assertEqual(where(source, "  line 2: expected a name"), ":2\n    second")
        self.assertEqual(where(source, "error: main.pel: line 1: invalid"), ":1\n    first")
        self.assertEqual(where(source, "error: vocab.peli: line 2: failed\n line 1: auto"), "")
        self.assertEqual(where(source, "error: trial/main.pel: line 3: invalid"), "")

    def test_compact_library_failure_preserves_stdout_hint(self):
        def fail(cmd, stdout, stderr):
            stdout.write(b"  line 2: expected a proved invariant\n")
            stderr.write(b"error: main: no proof")
            return SimpleNamespace(returncode=1)

        with patch.object(subprocess, "run", fail):
            _, detail = diagnostics["capture"](["pel", "build"], limit=3500)
        self.assertEqual(detail, "line 2: expected a proved invariant\nerror: main: no proof")

    def test_receipt_failure_and_large_success(self):
        def fail(cmd, stderr, **kwargs):
            stderr.write(FIRST + TRACE + LAST)
            return SimpleNamespace(returncode=1)

        (kind, detail), _ = self.supervise(b"", 0, fail)
        self.assertEqual(kind, "receipt")
        self.assertTrue(detail.startswith(FIRST.decode()))
        self.assertLessEqual(len(detail.encode()), 16384)
        report = dict(build_id="current", facts="z" * 30000)

        def succeed(cmd, stdout, stderr):
            stdout.write(json.dumps(report).encode())
            stderr.write(TRACE)
            return SimpleNamespace(returncode=0)

        error, result = self.supervise(b"", 0, succeed)
        self.assertIsNone(error)
        self.assertEqual(result["report"], report)


if __name__ == "__main__":
    unittest.main()
