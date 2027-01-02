from contextlib import redirect_stdout
from hashlib import sha256
import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import component
import pel


PEL = Path(__file__).resolve().parents[2] / "bin/pel"
SOURCE = """pub fn low(n: usize) -> usize ensures result == (n & 15) { return n & 15; }
pub fn high(n: usize) -> usize ensures result == (n >> 4) { return n >> 4; }
pub fn cost(n: usize) -> usize ensures result == n { return n ^ 1; }
fn main() -> error {
    if high(49) != 3 || low(49) != 1 || cost(1) != 0 { return 1; }
    return 0;
}
"""


class Partial(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.main = self.root / "main.pel"
        self.main.write_text(SOURCE)
        self.out = self.root / "saved proofs"
        self.obj = self.out / "component.o"
        self.program = self.out / "program"
        self.options = ["--keep-proved", "--out", self.out]
        for name, term in [("low", "n & 15"), ("high", "n >> 4")]:
            (self.root / f"{name}.peli").write_text(f"fn {name}(n: usize) -> usize stack 0 ensures result == ({term});")

    def invoke(self, *args, status=0):
        result = subprocess.run([PEL, *args], cwd=self.root, capture_output=True, timeout=240)
        self.assertEqual(result.returncode, status, (args, result.stdout[-800:], result.stderr[-800:]))
        return result.stdout

    def replay(self, *pages, status=0):
        readers = ["--python"] if not status else []
        return json.loads(self.invoke("verify", self.out, *pages, "--object", self.obj,
                                      "--program", self.program, "--json", *readers, status=status))

    def test_missing_name_leaves_one_complete_proof(self):
        command = ["check", self.root, "missing", "low", "--out", self.out, "--json"]
        default = json.loads(self.invoke(*command, status=1))
        self.assertNotIn("bundle", default)
        self.assertFalse(self.out.exists())
        result = json.loads(self.invoke(*command, "--keep-proved", status=1))
        self.assertFalse(result["accepted"])
        self.assertEqual(result["program_status"], "open")
        self.assertEqual(result["bundle"], {"path": str(self.out), "symbols": ["low"]})
        missing, low = result["components"]
        self.assertIn("missing", missing["component"]["reason"])
        self.assertFalse((self.out / "symbols").exists())
        (self.out / "contract.peli").unlink()
        checked = self.replay("low.peli")
        receipt = checked["receipt"]
        self.assertTrue(receipt["Python"])
        self.assertEqual(receipt["Image"], low["component"]["receipt"]["Image"])
        self.assertEqual(receipt["Linked"], sha256(self.program.read_bytes()).hexdigest())
        self.assertEqual(checked["object"]["sha256"], sha256(self.obj.read_bytes()).hexdigest())
        self.assertFalse(self.replay("high.peli", status=1)["accepted"])
        changed = bytearray(self.program.read_bytes())
        changed[checked["program"]["at"]] ^= 1
        self.program.write_bytes(changed)
        self.assertFalse(self.replay("low.peli", status=1)["accepted"])

    def test_false_postcondition_between_two_proved_functions(self):
        text = self.invoke("check", self.main, "high", "cost", "low", *self.options, status=1)
        self.assertIn(b"cost: not proved", text)
        self.assertIn(b"proofs for high, low", text)
        symbols = self.out / "symbols"
        self.assertEqual({p.name for p in symbols.iterdir()}, {"high", "low"})
        for name in ("high", "low"):
            (symbols / name / "contract.peli").unlink()
        checked = self.replay("low.peli", "high.peli")
        self.assertTrue(checked["accepted"])
        for row in checked["components"]:
            receipt = row["component"]["receipt"]
            self.assertTrue(receipt["Python"])
            self.assertEqual(receipt["Symbol"], row["symbol"])
            self.assertEqual(receipt["Linked"], sha256(self.program.read_bytes()).hexdigest())
        self.invoke("verify", self.out, "low.peli", "low.peli", "--object", self.obj, "--program", self.program, status=2)
        page = self.root / "low.peli"
        page.write_text(page.read_text().replace("15", "31"))
        self.assertFalse(self.replay("low.peli", "high.peli", status=1)["accepted"])

    def test_no_proofs_no_directory(self):
        response = json.loads(self.invoke("check", self.root, "absent", "gone", *self.options, "--json", status=1))
        self.assertIsNone(response["bundle"])
        self.assertFalse(self.out.exists())
        self.assertTrue(all(row["component"]["reason"] for row in response["components"]))

    def test_complete_selection(self):
        response = json.loads(self.invoke("check", self.root, "low", "high", *self.options, "--exact-result", "--json"))
        self.assertTrue(response["accepted"])
        self.assertEqual(response["program_status"], "open")
        self.assertEqual(response["bundle"]["symbols"], ["low", "high"])
        self.assertTrue(all(row["exact_result"] for row in response["components"]))

    def test_invalid_selections_and_existing_destination(self):
        self.invoke("check", self.main, "low", "high", "--keep-proved", status=2)
        for args in [[], ["low"], ["low", "low"], ["main", "low"],
                     ["io.get[usize]", "io.get[u64]"], ["low", "high", "--watch"],
                     ["low", "high", "--requests"], ["low", "high", "--types"],
                     ["low", "high", "--through", "other"], ["low", "high", "--contract", "low.peli"],
                     ["low", "high", "--component", ""], ["low", "high", "--stack-bytes", "0"]]:
            self.invoke("check", self.main, *args, *self.options, status=2)
        library = self.root / "library.pel"
        library.write_text(SOURCE.split("fn main")[0])
        self.invoke("check", library, "low", "high", *self.options, status=2)
        self.assertFalse(self.out.exists())
        self.out.mkdir()
        self.invoke("check", self.root, "low", "high", *self.options, status=2)
        self.assertEqual(list(self.out.iterdir()), [])
        self.out.rmdir()
        self.out.symlink_to("missing")
        self.invoke("check", self.root, "low", "high", *self.options, status=2)
        self.assertTrue(self.out.is_symlink())

    def test_linked_refusal_and_changed_inputs(self):
        def check():
            argv = ["check", str(self.main), "low", "high", "--keep-proved", "--out", str(self.out), "--json"]
            with redirect_stdout(io.StringIO()) as output:
                status = pel.execute(pel.parser(argv).parse_args(argv))
            return status, json.loads(output.getvalue())

        confirm = component.confirm

        def edit(receipt, program):
            confirm(receipt, program)
            if receipt["Symbol"] == "high":
                self.main.write_text(SOURCE.replace("return n >> 4;", "return n >> 10;"))

        def stale(receipt, program):
            if receipt["Symbol"] == "high":
                receipt = dict(receipt, Linked="0" * 64)
            confirm(receipt, program)

        with patch.object(component, "confirm", edit):
            with self.assertRaisesRegex(pel.Refused, "inputs changed"):
                check()
        self.assertFalse(self.out.exists())
        self.main.write_text(SOURCE)
        with patch.object(component, "confirm", stale):
            status, report = check()
        self.assertEqual(status, 1)
        self.assertEqual(report["bundle"]["symbols"], ["low"])
        self.assertIn("does not match the selected executable", report["components"][1]["component"]["reason"])
        self.assertFalse((self.out / "symbols").exists())
        self.assertTrue((self.out / "contract.peli").read_text().startswith("fn low("))


if __name__ == "__main__":
    unittest.main()
