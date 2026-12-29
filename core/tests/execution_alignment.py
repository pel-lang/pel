import json
from pathlib import Path
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[2]
PEL = ROOT / "bin/pel"
SOURCE = Path(__file__).with_suffix(".pel").read_text()


class ExecutionAlignment(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.work = Path(temp.name)

    def pel(self, *args, status=0):
        proc = subprocess.run([PEL, *args], cwd=self.work, capture_output=True, timeout=240)
        self.assertEqual(proc.returncode, status, (proc.stdout, proc.stderr))
        if "--json" in args:
            report = json.loads(proc.stdout)
            self.assertEqual(report["accepted"], status == 0)
            return report

    def test_split_updates_and_nested_inline_guards(self):
        src = self.work / "search.pel"
        src.write_text(SOURCE)
        claim = (src, "seek", "flip", "classify", "--execution", "--json")
        made = self.pel("check", *claim, "--out", "proof")["definitions"]
        verify = ("verify", "proof", *claim)
        seen = self.pel(*verify, "--python")["definitions"]
        for a, b in zip(made, seen):
            self.assertTrue(b["receipt"]["Python"])
            for key in ("Input", "Image", "Reference", "Demands"):
                self.assertEqual(a["receipt"][key], b["receipt"][key])

        src.write_text(SOURCE.replace("x > 17", "x > 19").replace("y ^ 7", "y ^ 9"))
        stale = self.pel(*verify, status=1)["definitions"]
        self.assertEqual([r["accepted"] for r in stale], [True, False, False])
        for item in stale[1:]:
            self.assertIn("does not prove this contract", item["reason"])
            self.assertNotIn("receipt", item)

        src.write_text(SOURCE.replace("let mut lo = 0;", "let lost = 9 / n; let mut lo = 0;"))
        stale = self.pel(*verify, status=1)["definitions"]
        self.assertEqual([r["accepted"] for r in stale], [False, True, True])
        self.assertIn("does not prove this contract", stale[0]["reason"])
        unsafe = self.pel("check", src, "seek", "--execution", "--json", status=1)
        self.assertIn("cannot prove division (0 < n)", unsafe["reason"])

    def test_shifted_helper_parameters_still_bind_the_ordinary_object(self):
        src = ROOT / "core/examples/store.pel"
        obj = self.work / "lookup.o"
        self.pel("build", "--library", src, "store_get", "-o", obj)
        claim = (src, "store_get", "--execution", "--object", obj, "--json")
        made = self.pel("check", *claim, "--out", "proof")
        verify = ("verify", "proof", *claim)
        got = self.pel(*verify, "--python")
        self.assertTrue(got["receipt"]["Python"])
        self.assertEqual(made["receipt"]["Image"], got["receipt"]["Image"])
        changed = bytearray(obj.read_bytes())
        changed[got["object"]["at"]] ^= 1
        obj.write_bytes(changed)
        stale = self.pel(*verify, status=1)
        self.assertIn("submitted bytes differ", stale["reason"])
        self.assertNotIn("receipt", stale)


if __name__ == "__main__":
    unittest.main()
