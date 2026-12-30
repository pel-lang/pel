import json
from pathlib import Path
import subprocess
import tempfile
import unittest

TESTS = Path(__file__).resolve().parent
PEL = TESTS.parents[1] / "bin/pel"
WRITES = """system fn write(file: usize, text: &[u8]) -> (usize, usize) with io
    requires file < 4294967296
    ensures result.0 <= text.len(), result.1 != 0 ==> result.0 == 0
    = linux 64(file, text, text.len());

pub fn pair(text: &[u8]) -> usize with io {
    let (_, first) = write(1, text);
    let (_, second) = write(2, text);
    if first != 0 || second != 0 { return 0; }
    return 0;
}
"""


class ExecutionEvents(unittest.TestCase):
    def command(self, *args, status=0):
        result = subprocess.run([PEL, *args], capture_output=True, timeout=240)
        self.assertEqual(result.returncode, status, (result.stdout, result.stderr))
        if "--json" in args:
            return json.loads(result.stdout)

    def test_same_result_distinct_write_order(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            src, obj, proof = root / "pair.pel", root / "pair.o", root / "proof"
            src.write_text(WRITES)
            build = ("build", src, "pair", "--library", "-o", obj)
            claim = (src, "pair", "--events", "--object", obj, "--json")
            verify = ("verify", proof, *claim)
            self.command(*build)
            made = self.command("check", *claim, "--out", proof)
            got = self.command(*verify, "--python")
            self.assertEqual(got["scope"], "events")
            self.assertTrue(got["receipt"]["Python"])
            self.assertEqual(got["receipt"]["Image"], made["receipt"]["Image"])

            swapped = WRITES.replace("write(1,", "write(3,").replace("write(2,", "write(1,")
            src.write_text(swapped.replace("write(3,", "write(2,"))
            self.assertIn("does not prove this contract", self.command(*verify, status=1)["reason"])

            self.command(*build)
            src.write_text(WRITES)
            self.assertIn("submitted bytes differ", self.command(*verify, status=1)["reason"])

    def test_write_uses_the_bytes_just_read(self):
        with tempfile.TemporaryDirectory() as folder:
            src, proof = Path(folder) / "relay.pel", Path(folder) / "proof"
            original = (TESTS / "relay.pel").read_text()
            src.write_text(original)
            program = Path(folder) / "run"
            self.command("build", src, "run", "--isolate", "relay", "-o", program)
            claim = (src, "relay", "--events", "--entry", "run", "--program", program, "--json")
            made = self.command("check", *claim, "--without", "haste", "--out", proof)
            got = self.command("verify", proof, *claim, "--python")
            self.assertTrue(got["receipt"]["Python"])
            self.assertEqual(got["program_status"], "open")
            self.assertEqual(got["receipt"]["Linked"], made["receipt"]["Linked"])
            for changed in (
                original.replace("room[0..n]", "room[0..0]"),
                original.replace("return (0, error);", "return (0, 0);"),
                original.replace("return (m, sent);", "return (0, sent);"),
            ):
                src.write_text(changed)
                rejected = self.command("verify", proof, *claim, status=1)
                self.assertIn("does not prove this contract", rejected["reason"])

    def test_nested_loops_record_each_partial_transfer(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            src, proof, program = root / "transfer.pel", root / "proof", root / "forward"
            original = (TESTS.parent / "examples/head_bytes.pel").read_text()
            src.write_text(original)
            self.command("build", src, "run", "--system", "linux", "--room", "room=4096",
                         "--isolate", "transfer", "-o", program)
            claim = (src, "transfer", "--events", "--entry", "run", "--program", program, "--json")
            made = self.command("check", *claim, "--out", proof)
            got = self.command("verify", proof, *claim, "--python")
            self.assertTrue(got["receipt"]["Python"])
            self.assertEqual(got["program_status"], "open")
            self.assertEqual(got["receipt"]["Linked"], made["receipt"]["Linked"])
            for changed in (
                original.replace("write(OUTPUT,", "write(2,"),
                original.replace("if k == 0", "if k == 1"),
                original.replace("room[pos..end]", "room[0..end]"),
            ):
                src.write_text(changed)
                rejected = self.command("verify", proof, *claim, status=1)
                self.assertIn("does not prove this contract", rejected["reason"])
            src.write_text(original.replace("if k == 0 { return (pos, 5); }", ""))
            refused = self.command("check", src, "transfer", "--events", "--json", status=1)
            self.assertIn("cannot prove progress", refused["reason"])

    def test_contradictory_replies_are_refused(self):
        with tempfile.TemporaryDirectory() as folder:
            src = Path(folder) / "pair.pel"
            src.write_text(WRITES.replace("result.0 <= text.len()", "result.0 < result.0"))
            got = self.command("check", src, "pair", "--events", "--json", status=1)
            self.assertIn("cannot prove that a call can be answered", got["reason"])


if __name__ == "__main__":
    unittest.main()
