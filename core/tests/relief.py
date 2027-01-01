import hashlib
import json
from pathlib import Path
import struct
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[2]
PEL = ROOT / "bin/pel"
PROJECT = ROOT / "examples/relief"
KEEP = ("--keep-call", "candidate_key")
HEADER = b"kind\trow\tcolumn\televation\tsaddle\trelief\troot\n"


class Relief(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        directory = tempfile.TemporaryDirectory()
        cls.addClassCleanup(directory.cleanup)
        cls.work = Path(directory.name)
        cls.direct = cls.work / "direct"
        cls.objects = cls.work / "objects"
        cls.tools = (cls.work / "default", cls.work / "ordinary", cls.direct)
        builds = ((), ("--without-search",), (*KEEP, "--objects", cls.objects))
        for tool, flags in zip(cls.tools, builds, strict=True):
            subprocess.run([PEL, "build", PROJECT, *flags, "-o", tool],
                           cwd=cls.work, check=True, timeout=60)

    def compare(self, *args, output=b"", error=b""):
        for tool in self.tools:
            for mode in ((), ("--serial",)):
                with self.subTest(tool=tool.name, mode=mode, args=args):
                    run = subprocess.run([tool, *mode, *args], cwd=self.work, capture_output=True, timeout=10)
                    self.assertEqual(run.returncode, int(bool(error)), run.stderr)
                    self.assertEqual(run.stdout, output)
                    self.assertEqual(run.stderr, error)

    def test_sample_and_row_mismatch(self):
        grid = PROJECT / "hills.hgt"
        self.compare("8", "2", "5", grid, output=HEADER +
                     b"pit\t3\t3\t-9\t14\t23\t1\n"
                     b"peak\t5\t1\t14\t-9\t23\t1\n"
                     b"pit\t0\t0\t-7\t3\t10\t0\n"
                     b"peak\t1\t5\t12\t3\t9\t0\n"
                     b"pit\t0\t7\t-3\t4\t7\t0\n")
        self.compare("9", "2", "5", grid, error=b"relief: expected complete rows of signed 16-bit samples\n")

    def test_diagonal_across_missing_cells(self):
        grid = self.work / "two islands.hgt"
        grid.write_bytes(struct.pack(">4h", -4, -32768, -32768, 7))
        self.compare("2", "1", "4", grid, output=HEADER +
                     b"pit\t0\t0\t-4\t7\t11\t1\npeak\t1\t1\t7\t-4\t11\t1\n")
        self.compare("--four", "2", "1", "4", grid, output=HEADER)
        self.compare("--four", "2", "0", "4", grid, output=HEADER +
                     b"peak\t0\t0\t-4\t-4\t0\t1\npit\t0\t0\t-4\t-4\t0\t1\n"
                     b"peak\t1\t1\t7\t7\t0\t1\npit\t1\t1\t7\t7\t0\t1\n")

    def test_signed_extremes_and_ties(self):
        grid = self.work / "ridge.hgt"
        grid.write_bytes(struct.pack(">hh", 32767, -32767) * 2048)
        self.compare("4096", "65534", "3", grid, output=HEADER +
                     b"peak\t0\t0\t32767\t-32767\t65534\t1\n"
                     b"pit\t0\t1\t-32767\t32767\t65534\t1\n"
                     b"peak\t0\t2\t32767\t-32767\t65534\t0\n")

    def test_late_peak_displaces_earlier_one(self):
        grid = self.work / "climb.hgt"
        grid.write_bytes(struct.pack(">5h", 2, -1, 9, -3, 5))
        self.compare("5", "1", "1", grid, output=HEADER + b"peak\t0\t2\t9\t-3\t12\t1\n")

    def test_linked_key(self):
        def pel(*args, status=0):
            run = subprocess.run([PEL, *args, "--json"], cwd=self.work, capture_output=True, timeout=240)
            self.assertEqual(run.returncode, status, (run.stdout[-600:], run.stderr[-600:]))
            return json.loads(run.stdout)

        bundle = self.work / "proof"
        claim = PROJECT / "candidate_key.peli"
        report = pel("check", PROJECT, "candidate_key", *KEEP, "--out", bundle)
        self.assertEqual(report["program_status"], "open")
        self.assertTrue(report["component"]["accepted"])
        self.assertGreater(report["direct_branches"], 0)
        self.assertFalse(report.get("inlined"))

        def replay(program, page, *options, status=0):
            result = pel("verify", bundle, page, "--object", self.objects / "pel.program.o",
                         "--program", program, *options, status=status)
            self.assertEqual(result["accepted"], status == 0)
            if status:
                self.assertNotIn("receipt", result)
            return result

        verified = replay(self.direct, claim, "--python")
        receipt = verified["receipt"]
        self.assertTrue(receipt["Python"])
        self.assertEqual(receipt["Symbol"], "candidate_key")
        self.assertEqual(receipt["Interface"], hashlib.sha256(claim.read_bytes()).hexdigest())
        self.assertEqual(receipt["Linked"], hashlib.sha256(self.direct.read_bytes()).hexdigest())

        wrong = self.work / "reversed.peli"
        wrong.write_text(claim.read_text().replace("33554431 - cell", "cell"))
        self.assertIn("contract", replay(self.direct, wrong, status=1)["reason"])

        changed = self.work / "changed"
        data = bytearray(self.direct.read_bytes())
        data[verified["program"]["at"]] ^= 1
        changed.write_bytes(data)
        self.assertIn("linked bytes differ", replay(changed, claim, status=1)["reason"])


if __name__ == "__main__":
    unittest.main()
