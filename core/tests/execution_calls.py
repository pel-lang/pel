import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

PEL = Path(__file__).resolve().parents[2] / "bin/pel"

WRAP = """fn forward(x: usize) -> usize
    requires x <= 100
    ensures result == x
{ return x; }
fn wrap(x: usize) -> usize
    requires x <= 100
    ensures result == x
{
    let y = forward(x);
    return y;
}
"""

EXCHANGE = """fn put(t: &mut [u8], x: usize) -> (usize, usize)
    requires t.len() > 0, x <= 255
    ensures result.1 == t.len(), t[0] == x
{
    let before = t[0];
    t[0] = x;
    return (before, t.len());
}
fn exchange(s: &mut [u8], x: usize) -> usize stack 96
    requires 2 <= s.len(), x <= 254
{
    let (old, n) = put(s[1..s.len()], x);
    return old ^ n ^ s[1];
}
"""

APP = """use lib;
pub fn app(args: &[u8]) -> usize with io stack 1024 {
    let mut a: [u8; 4];
    a[0] = 3;
    a[1] = 7;
    let out = exchange(a, 19);
    return out;
}
"""


class ExecutionCalls(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name)
        self.src = self.root / "lib.pel"

    def pel(self, *args, status=0):
        result = subprocess.run([PEL, *args], cwd=self.root, capture_output=True, timeout=180)
        self.assertEqual(result.returncode, status, (result.stdout, result.stderr))
        return result.stdout

    def test_reached_postcondition_changes_without_changing_the_object(self):
        obj = self.root / "wrap.o"
        build = ("build", "--library", self.src, "wrap", "-o", obj)
        claim = (self.src, "wrap", "--execution", "--object", obj, "--json")
        self.src.write_text(WRAP)
        self.pel(*build)
        original = obj.read_bytes()
        made = json.loads(self.pel("check", *claim, "--out", "proof"))
        replay = json.loads(self.pel("verify", "proof", *claim, "--python"))
        self.assertTrue(replay["receipt"]["Python"])
        self.assertEqual(made["receipt"]["Image"], replay["receipt"]["Image"])

        self.src.write_text(WRAP.replace("ensures result == x", "ensures result == 0", 1))
        self.pel(*build)
        self.assertEqual(obj.read_bytes(), original)
        stale = json.loads(self.pel("verify", "proof", *claim, status=1))
        self.assertIn("does not prove this contract", stale["reason"])
        fresh = json.loads(self.pel("check", *claim, status=1))
        self.assertIn("cannot prove postcondition", fresh["reason"])

    def test_inlined_call_keeps_the_evaluations_on_each_path(self):
        original = """inline fn prior(fallback: usize, position: usize) -> usize {
    if position == 0 { return fallback; }
    return position - 1;
}
fn previous(position: usize, fallback: usize) -> usize {
    return prior(fallback, position);
}
"""
        self.src.write_text(original)
        obj = self.root / "previous.o"
        build = ("build", "--library", self.src, "previous", "-o", obj)
        self.pel(*build)
        saved = obj.read_bytes()
        claim = (self.src, "previous", "--execution", "--object", obj, "--json")
        made = json.loads(self.pel("check", *claim, "--out", "proof"))
        self.assertTrue(made["accepted"])
        self.assertIn("follow_1 sent", (self.root / "proof/reference.thy").read_text())
        changed = original.replace("return position", "let dropped = position + 1; return position")
        self.src.write_text(changed)
        self.pel(*build)
        self.assertEqual(obj.read_bytes(), saved)
        stale = json.loads(self.pel("verify", "proof", *claim, status=1))
        self.assertIn("does not prove this contract", stale["reason"])
        fresh = json.loads(self.pel("check", *claim, status=1))
        self.assertIn("position + 1", fresh["reason"])

    def test_linked_helper_body_and_arguments(self):
        app = self.root / "app.pel"
        app.write_text(APP)
        program = self.root / "program"
        claim = (self.src, "exchange", "--execution", "--program", program, "--json")

        def prove(text, proof):
            self.src.write_text(text)
            self.pel("build", app, "app", "--isolate", "exchange", "-o", program)
            made = json.loads(self.pel("check", *claim, "--out", proof))
            reply = json.loads(self.pel("verify", proof, *claim, "--python"))
            self.assertTrue(reply["receipt"]["Python"])
            self.assertEqual(reply["program_status"], "open")
            self.assertEqual(reply["receipt"]["Linked"], hashlib.sha256(program.read_bytes()).hexdigest())
            self.assertEqual(made["receipt"]["Image"], reply["receipt"]["Image"])
            return reply

        original = prove(EXCHANGE, "original")
        body = "return (before, t.len());", "return (before ^ 1, t.len());"
        args = "put(s[1..s.len()], x)", "put(s[0..s.len()], x + 1)"
        for change in body, args:
            with self.subTest(change=change):
                self.src.write_text(EXCHANGE.replace(*change))
                stale = json.loads(self.pel("verify", "original", *claim, status=1))
                self.assertIn("does not prove this contract", stale["reason"])

        updated = EXCHANGE.replace(*body).replace(*args)
        changed = prove(updated, "updated")
        self.assertNotEqual(changed["reference"], original["reference"])
        self.assertNotEqual(changed["receipt"]["Image"], original["receipt"]["Image"])
        raw = bytearray(program.read_bytes())
        raw[changed["program"]["at"] + changed["program"]["bytes"] - 8] ^= 1
        program.write_bytes(raw)
        stale = json.loads(self.pel("verify", "updated", *claim, status=1))
        self.assertIn("linked bytes differ", stale["reason"])


if __name__ == "__main__":
    unittest.main()
