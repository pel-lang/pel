import json
from pathlib import Path
import subprocess
import tempfile
import unittest

PEL = Path(__file__).resolve().parents[2] / "bin/pel"

SOURCE = """fn eight(x: usize, y: usize) -> (usize, usize, usize, usize, usize, usize, usize, usize)
    ensures result.0 == x
{
    return (x, y, 3, 4, 5, 6, 7, 8);
}
"""


class ExecutionWords(unittest.TestCase):
    def command(self, *args, status=0):
        result = subprocess.run([PEL, *args], capture_output=True, timeout=180)
        self.assertEqual(result.returncode, status, (result.stdout, result.stderr))
        return result.stdout

    def test_last_word_even_when_the_contract_only_mentions_the_first(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            src, obj, proof = root / "eight.pel", root / "eight.o", root / "proof"
            build = ("build", src, "eight", "--library", "-o", obj)
            claim = (src, "eight", "--execution", "--object", obj, "--json")
            verify = ("verify", proof, *claim)
            src.write_text(SOURCE)
            self.command(*build)
            made = json.loads(self.command("check", *claim, "--out", proof))
            got = json.loads(self.command(*verify, "--python"))
            self.assertTrue(got["receipt"]["Python"])
            self.assertEqual(made["receipt"]["Image"], got["receipt"]["Image"])

            src.write_text(SOURCE.replace("7, 8);", "7, 9);"))
            stale = json.loads(self.command(*verify, status=1))
            self.assertIn("does not prove this contract", stale["reason"])

            self.command(*build)
            src.write_text(SOURCE)
            altered = json.loads(self.command(*verify, status=1))
            self.assertIn("submitted bytes differ", altered["reason"])


if __name__ == "__main__":
    unittest.main()
