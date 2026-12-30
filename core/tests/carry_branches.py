import json
from pathlib import Path
import struct
import subprocess
import tempfile
import unittest


PEL = Path(__file__).resolve().parents[2] / "bin/pel"
SOURCE = """pub fn padded(bytes: usize) -> (usize, error) {
    return (bytes + 4096, 0);
}

pub fn subtotal(first: usize, second: usize, extra: usize) -> (usize, error) {
    return (first + second + extra, 0);
}

fn main() -> error {
    if padded(0)? != 4096 { return 1; }
    if padded(18446744073709547519)? != 18446744073709551615 { return 2; }
    match try padded(18446744073709547520) {
        ok(value) { return 3; }
        error(code) { if code != 75 { return 4; } }
    }
    if subtotal(5, 12, 2)? != 19 { return 5; }
    match try subtotal(18446744073709551615, 1, 0) {
        ok(value) { return 6; }
        error(code) { if code != 75 { return 7; } }
    }
    match try subtotal(18446744073709551614, 1, 1) {
        ok(value) { return 8; }
        error(code) { if code != 75 { return 9; } }
    }
    return 0;
}
"""


class CarryBranches(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        (self.root / "main.pel").write_text(SOURCE)

    def invoke(self, *command, status=0):
        run = subprocess.run(command, capture_output=True, cwd=self.root, timeout=180)
        self.assertEqual(run.returncode, status, (run.stdout[-700:], run.stderr[-700:]))
        return run.stdout

    def reject(self, law, obj):
        result, = json.loads(self.invoke(PEL, "check", law, "--code", obj, "--json", status=1))
        self.assertFalse(result["proved"])
        self.assertIn("cannot prove postcondition", result["reason"])

    def carry_sites(self, bundle, row, opcode):
        body = (bundle / "symbols" / row["symbol"] / "body.bin").read_bytes()
        words = [word for word, in struct.iter_unpack("<I", body)]
        start = row["component"]["object"]["at"]
        return [start + 4 * i for i in range(1, len(words))
                if words[i - 1] >> 24 == opcode and words[i] & 0xff00001f == 0x54000002]

    def test_checked_immediate_and_chained_sums(self):
        names = ("padded", "subtotal")
        flags = ("--keep-call", "padded", "--keep-call", "subtotal")
        command = (PEL, "check", self.root, *names, *flags, "--exact-result", "--python", "--json")
        optimized = self.root / "optimized"
        ordinary = self.root / "ordinary"
        fast = json.loads(self.invoke(*command, "--out", optimized))["components"]
        plain = json.loads(self.invoke(*command, "--out", ordinary, "--without-search"))["components"]
        for bundle, rows in ((optimized, fast), (ordinary, plain)):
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
        for left, right in zip(fast, plain, strict=True):
            self.assertEqual(left["declaration"], right["declaration"])
        branch, = self.carry_sites(optimized, fast[0], 0xb1)
        self.assertEqual(len(self.carry_sites(optimized, fast[1], 0xab)), 2)
        law = optimized / "symbols/padded/contract.peli"
        obj = optimized / "component.o"
        text = law.read_text()
        for old, new in (("result.1 == 75", "result.1 == 74"),
                         ("result.0 == 0", "result.0 == 1"),
                         ("bytes + 4096", "bytes + 4095")):
            self.assertIn(old, text)
            wrong = self.root / "wrong.peli"
            wrong.write_text(text.replace(old, new))
            self.reject(wrong, obj)
        changed = bytearray(obj.read_bytes())
        changed[branch] ^= 1
        inverted = self.root / "inverted.o"
        inverted.write_bytes(changed)
        self.reject(law, inverted)


if __name__ == "__main__":
    unittest.main()
