import json
from pathlib import Path
import subprocess
import tempfile
import unittest

PEL = Path(__file__).resolve().parents[2] / "bin/pel"

SOURCE = """fn update(s: &mut [u8], limit: usize) -> usize requires 0 < s.len() {
    s[0] = (s[0] + 1) as u8;
    s[0] = (s[0] + 1) as u8;
    if s[0] < limit { s[0] = 99; }
    return s[0];
}
"""


class ExecutionSharing(unittest.TestCase):
    def run_pel(self, *args, status=0):
        result = subprocess.run([PEL, *args], capture_output=True, timeout=180)
        self.assertEqual(result.returncode, status, (result.stdout, result.stderr))
        return result.stdout

    def test_an_extra_evaluation_rejects_the_same_object(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            src, obj, proof = root / "update.pel", root / "update.o", root / "proof"
            build = ("build", src, "update", "--library", "-o", obj)
            claim = (src, "update", "--execution", "--object", obj, "--json")
            src.write_text(SOURCE)
            self.run_pel(*build)
            original = obj.read_bytes()
            made = json.loads(self.run_pel("check", *claim, "--out", proof))
            checked = json.loads(self.run_pel("verify", proof, *claim, "--python"))
            self.assertTrue(checked["receipt"]["Python"])
            self.assertEqual(made["receipt"]["Image"], checked["receipt"]["Image"])

            src.write_text(SOURCE.replace("if s[0]", "let lost = 9 / s[0]; if s[0]"))
            self.run_pel(*build)
            self.assertEqual(obj.read_bytes(), original)
            stale = json.loads(self.run_pel("verify", proof, *claim, status=1))
            self.assertIn("does not prove this contract", stale["reason"])
            unsafe = json.loads(self.run_pel("check", *claim, status=1))
            self.assertIn("cannot prove division", unsafe["reason"])


if __name__ == "__main__":
    unittest.main()
