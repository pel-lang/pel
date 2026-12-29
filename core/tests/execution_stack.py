import json
from pathlib import Path
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]


class ExecutionStack(unittest.TestCase):
    def command(self, *args, status=0):
        result = subprocess.run([ROOT / "bin/pel", *args], capture_output=True, timeout=180)
        self.assertEqual(result.returncode, status, (result.stdout, result.stderr))
        return result.stdout

    def test_checksum_needs_the_entire_table_and_the_selected_frame(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            obj, proof = root / "dump.o", root / "proof"
            src = obj.with_suffix(".stack.pel")
            name = "dump_check"
            self.command("build", ROOT / "core/examples/dump.pel", name,
                         "--library", "--infer-stack", "-o", obj)
            text = src.read_text()
            self.assertIn("stack 128", text)
            claim = (src, name, "--execution", "--object", obj, "--json")
            check = ("verify", proof, *claim)
            made = json.loads(self.command("check", *claim, "--out", proof))
            got = json.loads(self.command(*check, "--python"))
            self.assertTrue(got["receipt"]["Python"])
            self.assertEqual(made["receipt"]["Image"], got["receipt"]["Image"])
            self.assertIn("local_exit", (proof / "reference.thy").read_text())

            src.write_text(text.replace("stack 128", "stack 144"))
            stale = json.loads(self.command(*check, status=1))
            self.assertIn("does not prove this contract", stale["reason"])

            src.write_text(text.replace("while i < 16", "while i < 15"))
            missing = json.loads(self.command("check", src, name, "--execution", "--json", status=1))
            self.assertFalse(missing["accepted"])

            src.write_text(text)
            changed = bytearray(obj.read_bytes())
            start = changed.index((proof / "body.bin").read_bytes())
            changed[start + 1] ^= 1
            obj.write_bytes(changed)
            altered = json.loads(self.command(*check, status=1))
            self.assertIn("submitted bytes differ", altered["reason"])


if __name__ == "__main__":
    unittest.main()
