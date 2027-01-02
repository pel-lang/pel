import json
from pathlib import Path
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
PEL = ROOT / "bin/pel"
SOURCE = Path(__file__).resolve().with_suffix(".pel")
SPEC = ROOT / "lib/contracts/remaining_ms.peli"
MODES = (("default", []), ("ordinary", ["--without-search"]))


class Deadlines(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        directory = tempfile.TemporaryDirectory()
        cls.addClassCleanup(directory.cleanup)
        cls.work = Path(directory.name)
        for name, flags in MODES:
            subprocess.run([PEL, "build", SOURCE, *flags, "--objects", name + ".obj",
                            "--obligations", name + ".json", "-o", name],
                           check=True, cwd=cls.work, timeout=90)

    def test_ready_expired_and_reused_peer(self):
        for name, _ in MODES:
            with self.subTest(name=name):
                subprocess.run([self.work / name], check=True, cwd=self.work, timeout=15)
                report = json.loads((self.work / (name + ".json")).read_bytes())
                self.assertEqual(report["status"], "open")
                for call, arg in (("clock_gettime", 1), ("poll", 0)):
                    actual = report["functions"][call]
                    self.assertEqual((actual["kind"], actual["status"], actual["abi"], actual["pointer_args"]),
                                     ("host", "open", "posix", [arg]))

    def test_interruptions_and_clock_failure(self):
        for name, flags in MODES:
            with self.subTest(name=name):
                subprocess.run([PEL, "run", SOURCE.with_name("clock_poll.pel"),
                                "--host", SOURCE.with_name("clock_poll.c"), *flags],
                               check=True, cwd=self.work, timeout=90)

    def test_linked_rounding(self):
        obj = self.work / "default.obj/pel.program.o"
        proof = self.work / "proof"
        subprocess.run([PEL, "check", SPEC, "--object", obj, "--out", proof, "--json"],
                       check=True, capture_output=True, cwd=self.work, timeout=180)

        def verify(contract):
            result = subprocess.run([PEL, "verify", proof, contract, "--object", obj,
                                     "--program", self.work / "default", "--json"],
                                    capture_output=True, cwd=self.work, timeout=180)
            return result.returncode, json.loads(result.stdout)

        status, verified = verify(SPEC)
        self.assertEqual(status, 0, verified)
        self.assertTrue(verified["accepted"])
        self.assertEqual(verified["scope"], "component")
        self.assertEqual(verified["program_status"], "open")
        self.assertTrue(verified["receipt"]["OK"])
        self.assertEqual(verified["receipt"]["Symbol"], "remaining_ms")
        altered = self.work / "altered.peli"
        altered.write_text(SPEC.read_text().replace("1000000", "1000001"))
        status, rejected = verify(altered)
        self.assertNotEqual(status, 0)
        self.assertFalse(rejected["accepted"])
        self.assertIn("contract", rejected["reason"])


if __name__ == "__main__":
    unittest.main()
