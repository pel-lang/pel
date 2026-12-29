import json
from pathlib import Path
import subprocess
import tempfile
import unittest

PEL = Path(__file__).resolve().parents[2] / "bin/pel"

STAMP = """use dump;
pub fn stamp(s: &[u8], d: &mut [u8]) -> usize
    requires d.len() >= 8
{
    let n = dump_check(s);
    d.write_u64_le(0, n);
    return n;
}
"""

SILENT = """fn stage(s: &mut [u8], n: usize) -> usize
    requires s.len() > 0
{
    let mut tmp: [u8; 8];
    if n == 0 { return 0; }
    tmp[1] = 37;
    s[0] = tmp[1];
    return n;
}
fn silent(s: &mut [u8], n: usize) -> usize stack 128
    requires s.len() > 0
{
    let x = stage(s, n);
    return 0;
}
"""


class LocalCalls(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.root = Path(work.name)
        self.src = self.root / "lib.pel"
        self.obj = self.root / "lib.o"
        self.proof = self.root / "proof"

    def pel(self, *args, status=0):
        result = subprocess.run([PEL, *args], cwd=self.root, capture_output=True, timeout=240)
        self.assertEqual(result.returncode, status, (result.stdout, result.stderr))
        return result.stdout

    def query(self, *args, accepted=True):
        result = json.loads(self.pel(*args, "--json", status=0 if accepted else 1))
        self.assertEqual(result["accepted"], accepted)
        return result

    def test_a_real_lookup_table_inside_a_called_function(self):
        self.src.write_text(STAMP)
        self.pel("build", "--library", self.src, "stamp", "--infer-stack", "-o", self.obj)
        self.obj.with_suffix(".stack.pel").unlink()
        args = self.src, "stamp", "--execution", "--infer-stack", "--object", self.obj
        made = self.query("check", *args, "--out", self.proof)
        reference = (self.proof / "reference.thy").read_text()
        self.assertIn("local_exit_1 sent h", reference)
        self.assertIn("A x ==> after x = h x", reference)
        self.assertEqual(made["stack"]["origin"], "inferred")
        self.assertGreaterEqual(made["stack"]["bytes"], 128)
        replay = self.query("verify", self.proof, *args, "--python")
        self.assertTrue(replay["receipt"]["Python"])
        self.assertEqual(replay["receipt"]["Image"], made["receipt"]["Image"])
        self.assertEqual(self.src.read_text(), STAMP)
        altered = bytearray(self.obj.read_bytes())
        altered[made["object"]["at"]] ^= 1
        self.obj.write_bytes(altered)
        self.query("verify", self.proof, *args, accepted=False)

    def test_a_discarded_result_still_binds_writes_and_safety(self):
        self.src.write_text(SILENT)
        build = "build", "--library", self.src, "silent", "-o", self.obj
        self.pel(*build)
        original = self.obj.read_bytes()
        args = self.src, "silent", "--execution", "--object", self.obj
        verify = "verify", self.proof, *args
        self.query("check", *args, "--out", self.proof)
        self.query(*verify)
        for changed in (
            SILENT.replace("tmp[1] = 37", "tmp[1] = 38"),
            SILENT.replace("if n == 0", "if n == 1"),
            SILENT.replace("return n;", "return 1;"),
        ):
            self.src.write_text(changed)
            self.assertIn("does not prove this contract", self.query(*verify, accepted=False)["reason"])
        for changed in (
            SILENT.replace("if n == 0", "let lost = 9 / n; if n == 0"),
            SILENT.replace("requires s.len() > 0", "requires s.len() > 0 ensures result == 0", 1),
        ):
            self.src.write_text(changed)
            self.pel(*build)
            self.assertEqual(self.obj.read_bytes(), original)
            self.assertIn("does not prove this contract", self.query(*verify, accepted=False)["reason"])
            self.query("check", *args, accepted=False)
        self.src.write_text(SILENT)
        self.query(*verify)

    def test_partial_output_does_not_grant_a_read_on_return(self):
        text = Path(__file__).with_suffix(".pel").read_text()
        self.src.write_text(text)
        args = self.src, "writing", "--execution"
        self.query("check", *args, "--out", self.proof)
        verify = "verify", self.proof, *args
        self.query(*verify)
        self.src.write_text(text.replace("out[2] = x;", "out[1] = x;"))
        self.assertIn("does not prove this contract", self.query(*verify, accepted=False)["reason"])
        for changed in (
            text.replace("if x > 99", "let ignored = out[2]; if x > 99"),
            text.replace("return make(s, w, x);", "let value = make(s, w, x); return w[2];"),
        ):
            self.src.write_text(changed)
            self.query(*verify, accepted=False)
            self.query("check", *args, accepted=False)


if __name__ == "__main__":
    unittest.main()
