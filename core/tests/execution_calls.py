import hashlib
import json
from pathlib import Path
import struct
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


ORDER = """fn first(s: &mut [u8]) -> usize
    requires s.len() >= 2
{
    let prior = s[0];
    s[0] = 3;
    return prior;
}
fn other(s: &mut [u8]) -> usize
    requires s.len() >= 2
{
    let prior = s[1];
    s[1] = 5;
    return prior;
}
fn extra(s: &mut [u8]) -> usize
    requires s.len() >= 2
{
    let prior = s[0];
    s[0] = 7;
    return prior;
}
fn update(s: &mut [u8], which: usize) -> usize
    requires s.len() >= 2
{
    if which == 0 { return first(s); }
    return other(s);
}
pub fn run(args: &[u8]) -> usize with io stack 1024 {
    let mut local: [u8; 2];
    local[0] = 12;
    local[1] = 13;
    let a = update(local, args.len());
    let b = extra(local);
    return a ^ b;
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

    def test_overlapping_retained_spans(self):
        src = PEL.parents[1] / "core/examples/disk_server.pel"
        program = self.root / "server"
        self.pel("build", src, "disk_server", "--system", "linux", "--locate", "scan_position+",
                 "--locate", "copy_scan+", "--locate", "clear_scan", "-o", program)
        claim = (src, "scan_position", "copy_scan", "clear_scan", "--execution", "--entry",
                 "disk_server", "--program", program, "--json")
        checked = json.loads(self.pel("check", *claim, "--out", "proofs"))
        first, second, helper = checked["definitions"]
        data = bytearray(program.read_bytes())
        for report in (first, second, helper):
            self.assertEqual(report["receipt"]["Linked"], hashlib.sha256(data).hexdigest())
        start = first["program"]["at"]
        gap = second["program"]["at"]
        common = helper["program"]["at"]
        self.assertLess(start, gap)
        self.assertLess(gap, common)
        self.assertEqual(common + helper["receipt"]["Bytes"], start + first["receipt"]["Bytes"])
        self.assertLess(start + first["receipt"]["Bytes"], gap + second["receipt"]["Bytes"])
        data[gap] ^= 1
        program.write_bytes(data)
        replay = json.loads(self.pel("verify", "proofs", *claim, status=1))
        first, second, helper = replay["definitions"]
        for report in (first, second):
            self.assertIn("linked bytes differ", report["reason"])
        self.assertTrue(helper["accepted"])

    def test_located_calls_follow_the_executable(self):
        self.src.write_text(ORDER)
        program = self.root / "app"
        build = ("build", self.src, "run", "--system", "linux")
        claim = (self.src, "update", "--execution", "--entry", "run", "--program", program, "--json")

        def make(name, *flags):
            path = self.root / name
            self.pel(*build, *flags, "--obligations", name + ".json", "-o", path)
            site = json.loads((self.root / (name + ".json")).read_text())["payload"]
            at = site["offset"]
            return path.read_bytes()[at:at + site["bytes"]]

        def calls(data):
            words = struct.iter_unpack("<I", data)
            return [(4 * i, 4 * (i + (w & 0x3ffffff))) for i, (w,) in enumerate(words) if w >> 26 == 37]

        plain = make("plain")
        self.assertEqual(plain, make("app", "--locate", "update+"))
        self.pel(*build, "--locate", "update+", "--locate", "update", "-o", "twice", status=2)
        first = json.loads(self.pel("check", *claim, "--out", "original"))
        self.assertEqual(first["program_status"], "open")
        before = (self.root / "original/body.bin").read_bytes()
        at, end = ORDER.index("fn other"), ORDER.index("fn extra")
        self.src.write_text(ORDER[at:end] + ORDER[:at] + ORDER[end:])
        make("changed", "--locate", "update+")
        (self.root / "changed").replace(program)
        self.src.write_text(ORDER)
        moved = json.loads(self.pel("check", *claim, "--out", "moved"))
        reply = json.loads(self.pel("verify", "moved", *claim, "--python"))
        self.assertTrue(reply["receipt"]["Python"])
        self.assertEqual(first["reference"], moved["reference"])
        self.assertEqual(first["demands"], moved["demands"])
        self.assertNotEqual(first["receipt"]["Image"], moved["receipt"]["Image"])
        at = moved["program"]["at"]
        raw = program.read_bytes()
        image = (self.root / "moved/body.bin").read_bytes()
        self.assertEqual(raw[at:at + len(image)], image)
        [(call, dest), (_, other)] = calls(image)
        self.assertEqual([other, dest], [to for _, to in calls(before)])
        self.assertIn("linked bytes differ", json.loads(self.pel("verify", "original", *claim, status=1))["reason"])
        for index in (call, dest, other, 0):
            with self.subTest(index=index):
                changed = bytearray(raw)
                changed[at + index] ^= 1
                program.write_bytes(changed)
                self.assertIn("linked bytes differ", json.loads(self.pel("verify", "moved", *claim, status=1))["reason"])
                self.assertFalse(json.loads(self.pel("check", *claim, status=1))["accepted"])
        program.write_bytes(raw)
        self.src.write_text(ORDER.replace("s[0] = 3;", "s[0] = 4;"))
        stale = json.loads(self.pel("verify", "moved", *claim, status=1))
        self.assertIn("does not prove this contract", stale["reason"])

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
