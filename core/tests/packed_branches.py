import json
from pathlib import Path
import subprocess
import tempfile
import unittest


PEL = Path(__file__).resolve().parents[2] / "bin/pel"
SOURCE = """pub fn record(stream: &[u8], start: usize) -> (usize, error) {
    if stream.len() - start < 3 { fail 57; }
    let base = stream[start + 1: le u16];
    let tail = stream[start + 3: be u32];
    return (base + tail, 0);
}

pub fn merge(a: &[u8], b: &[u8], start: usize) -> (usize, error) {
    if start > a.len() || a.len() - start < 2 { fail 58; }
    return (a[start: be u16] + b[start: le u16], 0);
}

fn main() -> error {
    let data = "abcdefgh";
    if record(data, 1)? != 0x6463 + 0x65666768 { return 1; }
    if merge(data, data, 1)? != 0x6263 + 0x6362 { return 2; }
    match try record(data, 2) {
        ok(value) { return 3; }
        error(code) { if code != 34 { return 4; } }
    }
    match try record(data, 9) {
        ok(value) { return 5; }
        error(code) { if code != 75 { return 6; } }
    }
    match try merge(data, data[..4], 3) {
        ok(value) { return 7; }
        error(code) { if code != 34 { return 8; } }
    }
    return 0;
}
"""


class PackedBranches(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        (self.root / "main.pel").write_text(SOURCE)

    def invoke(self, *command, status=0):
        run = subprocess.run(command, capture_output=True, cwd=self.root, timeout=180)
        self.assertEqual(run.returncode, status, (run.stdout[-700:], run.stderr[-700:]))
        return run.stdout

    def check(self, bundle, *flags):
        names = ("record", "merge")
        result = self.invoke(PEL, "check", self.root, *names, "--keep-call", "record", "--keep-call", "merge",
                             *flags, "--exact-result", "--python", "--json", "--out", bundle)
        rows = json.loads(result)["components"]
        for name, row in zip(names, rows, strict=True):
            self.assertEqual(row["symbol"], name)
            self.assertGreater(row["direct_branches"], 0)
            self.assertFalse(row.get("inlined"))
            self.assertTrue(row["exact_result"])
            self.assertTrue(row["component"]["accepted"])
            self.assertTrue(row["component"]["receipt"]["Python"])
        program = bundle / "program"
        program.chmod(0o700)
        self.invoke(program)
        return [row["declaration"] for row in rows]

    def test_guarded_reads_with_different_byte_orders(self):
        optimized = self.root / "optimized"
        fast = self.check(optimized)
        plain = self.check(self.root / "ordinary", "--without-search")
        self.assertEqual(fast, plain)
        record, merge = fast
        self.assertIn("stream[start + 1: le u16] + stream[start + 3: be u32]", record)
        self.assertIn("a[start: be u16] + b[start: le u16]", merge)
        wrong = self.root / "wrong.peli"
        for law, old, new in (
            (record, "le u16", "be u16"),
            (record, "be u32", "le u32"),
            (record, "result.1 == 75", "result.1 == 57"),
            (merge, "result.1 == 34", "result.1 == 58"),
        ):
            self.assertIn(old, law)
            wrong.write_text(law.replace(old, new))
            report, = json.loads(self.invoke(PEL, "check", wrong, "--code", optimized / "component.o",
                                             "--json", status=1))
            self.assertFalse(report["proved"])
            self.assertIn("postcondition", report["reason"])

    def test_earlier_packed_field_after_another_subtraction(self):
        (self.root / "main.pel").write_text("""struct Ledger { left: u16, pool: u32 }

fn debit(ledger: &mut Ledger, count: usize) -> (usize, error) {
    if ledger.pool < count { return (0, 4); }
    ledger.pool = ledger.pool - count;
    if ledger.left < 5 { return (0, 7); }
    ledger.left = ledger.left - 5;
    return (ledger.left, 0);
}

fn main() -> error {
    let mut a = Ledger { left: 7, pool: 29 };
    if debit(a, 17)? != 2 || a.pool != 12 { return 1; }
    return 0;
}
""")
        self.invoke(PEL, "build", self.root, "--keep-call", "main.debit", "--objects", "objects", "-o", "program")
        self.invoke(self.root / "program")
        law = self.root / "debit.peli"
        text = """fn pel_local_debit(buf: &mut [u8; 8], count: usize) -> (usize, error)
    stack 0
    requires count <= old(buf[4: le u32]), old(buf[0: le u16]) >= 5
    ensures buf[4: le u32] == old(buf[4: le u32]) - count,
        buf[0: le u16] == old(buf[0: le u16]) - 5,
        result.0 == old(buf[0: le u16]) - 5 && result.1 == 0,
        buf[2] == old(buf[2]), buf[3] == old(buf[3]);
"""
        check = (PEL, "check", law, "--object", "objects/pel.program.o", "--json")
        law.write_text(text)
        report, = json.loads(self.invoke(*check))
        self.assertTrue(report["proved"])
        law.write_text(text.replace(" - count", ""))
        report, = json.loads(self.invoke(*check, status=1))
        self.assertFalse(report["proved"])
        self.assertIn("postcondition", report["reason"])


if __name__ == "__main__":
    unittest.main()
