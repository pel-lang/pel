import json
from pathlib import Path
import subprocess
import tempfile
import unittest

PEL = Path(__file__).resolve().parents[2] / "bin/pel"

SOURCE = """fn remaining(total: usize, used: usize) -> usize {
    if used > total { return 0; }
    return total - used;
}
"""


class OrdinaryTree(unittest.TestCase):
    def command(self, *args, status=0):
        result = subprocess.run([PEL, *args], capture_output=True, timeout=180)
        self.assertEqual(result.returncode, status, (result.stdout, result.stderr))
        return result.stdout

    def test_checked_branch_on_the_ordinary_object(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            src, obj, proof = root / "remaining.pel", root / "remaining.o", root / "proof"
            build = ("build", src, "remaining", "--library", "-o", obj)
            claim = (src, "remaining", "--execution", "--object", obj, "--json")
            src.write_text(SOURCE)
            self.command(*build)
            original = obj.read_bytes()
            made = json.loads(self.command("check", *claim, "--out", proof))
            checked = json.loads(self.command("verify", proof, *claim, "--python"))
            self.assertTrue(checked["receipt"]["Python"])
            self.assertEqual(made["receipt"]["Image"], checked["receipt"]["Image"])

            src.write_text(SOURCE.replace("if used", "let lost = total + used; if used"))
            self.command(*build)
            self.assertEqual(obj.read_bytes(), original)
            stale = json.loads(self.command("verify", proof, *claim, status=1))
            self.assertIn("does not prove this contract", stale["reason"])
            unsafe = json.loads(self.command("check", *claim, status=1))
            self.assertFalse(unsafe["accepted"])
            self.assertNotIn("ordinary compiled image", unsafe["reason"])

            src.write_text(SOURCE.replace("return 0;", "return 1;"))
            self.command(*build)
            src.write_text(SOURCE)
            other = json.loads(self.command("verify", proof, *claim, status=1))
            self.assertIn("submitted bytes differ", other["reason"])

    def test_in_place_search_observes_the_original_bytes(self):
        original = Path(__file__).resolve().parents[1] / "examples/replace_first.pel"
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            src, obj, proof = root / "update.pel", root / "update.o", root / "proof"
            text = original.read_text()
            src.write_text(text)
            build = ("build", src, "replace_first", "--library", "-o", obj)
            claim = (src, "replace_first", "--execution", "--object", obj, "--json")
            self.command(*build)
            made = json.loads(self.command("check", *claim, "--out", proof))
            got = json.loads(self.command("verify", proof, *claim, "--python"))
            self.assertTrue(got["receipt"]["Python"])
            self.assertEqual(made["receipt"]["Image"], got["receipt"]["Image"])
            for other in (
                text.replace("old(bytes.find(from))", "bytes.find(from)"),
                text.replace("bytes[pos] = to", "bytes[0] = to"),
            ):
                src.write_text(other)
                self.command(*build)
                stale = json.loads(self.command("verify", proof, *claim, status=1))
                self.assertFalse(stale["accepted"])
                refused = json.loads(self.command("check", *claim, status=1))
                self.assertIn("postcondition", refused["reason"])


if __name__ == "__main__":
    unittest.main()
