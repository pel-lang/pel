import json
from pathlib import Path
import platform
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import component
from verify import ROOT, digest


PEL = ROOT / "bin/pel"
ENTRY = """use bank;
fn ticket(n: usize) -> usize
    requires n < 100
    ensures result == n + 1
{
    let mut receipt: [u64; 2];
    let k = reserve(n);
    receipt[0] = k;
    return receipt[0];
}
"""
HELPER = """fn reserve(n: usize) -> usize
    requires n < 100
    ensures result == n + 1
{
    let mut slots: [u64; 3];
    slots[2] = n + 1;
    return slots[2];
}
"""


class StackPlanning(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.work = Path(folder.name)
        self.source = self.work / "entry.pel"
        self.helper = self.work / "bank.pel"
        self.source.write_text(ENTRY)
        self.helper.write_text(HELPER)

    def command(self, *args, fails=False):
        result = subprocess.run([PEL, *args], cwd=self.work, capture_output=True, text=True, timeout=240)
        self.assertEqual(result.returncode != 0, fails, (result.stdout, result.stderr))
        self.assertNotIn("Traceback", result.stderr)
        return result

    def library(self, *options, fails=False):
        return self.command("build", "--library", self.source, "ticket", "--infer-stack", *options, fails=fails)

    def test_export_and_recompile(self):
        self.assertIn("stack bound", self.command("build", "--library", self.source, "ticket", fails=True).stderr)
        for system in ("macos", "linux"):
            name = self.work / system
            output = name.with_suffix(".o")
            log = self.library("--system", system, "-o", output).stdout
            self.assertIn("inferred stack 48", log)
            self.assertIn("disjoint from every slice", log)
            self.assertIn("proves nothing", log)
            image = component.extract(output.read_bytes(), "ticket")[1]
            self.assertIn(digest(image), log)
            header = name.with_suffix(".h").read_text()
            for clause in ("stack 48", "requires n < 100", "ensures result == n + 1"):
                self.assertIn(clause, header)
            standalone = name.with_suffix(".stack.pel")
            text = standalone.read_text()
            self.assertIn("pub fn ticket(n: usize) -> usize stack 48", text)
            self.assertIn(" bank\n", text)
            ordinary = self.work / f"{system}-bounded.o"
            self.command("build", "--library", standalone, "--system", system, "-o", ordinary)
            self.assertEqual(ordinary.read_bytes(), output.read_bytes())
            self.assertEqual(ordinary.with_suffix(".h").read_text(), header)
        self.assertEqual(self.source.read_text(), ENTRY)
        self.assertEqual(self.helper.read_text(), HELPER)

    def test_unrelated_files_survive(self):
        outputs = [self.work / f"ticket.{ending}" for ending in ("o", "stack.pel", "h")]
        for output in outputs:
            output.write_text("keep this")
            self.library(fails=True)
            self.assertEqual(output.read_text(), "keep this")
            self.assertEqual([p for p in outputs if p.exists()], [output])
            output.unlink()
        outputs[1].symlink_to(self.helper)
        self.library(fails=True)
        self.assertEqual(self.helper.read_text(), HELPER)
        self.assertFalse(outputs[0].exists())

    def test_open_claims_can_build_without_overriding_a_limit(self):
        self.source.write_text(ENTRY.replace("usize\n    requires", "usize stack 16\n    requires"))
        self.assertIn("bytes of stack", self.library(fails=True).stderr)
        self.assertFalse((self.work / "ticket.o").exists())
        self.source.write_text(ENTRY.replace("n + 1", "n + 2"))
        self.library()
        self.assertIn("ensures result == n + 2", (self.work / "ticket.h").read_text())
        self.command("check", "ticket.stack.pel", "ticket", fails=True)

    def test_proof_is_about_this_bound_and_these_bytes(self):
        self.library()
        source = self.work / "ticket.stack.pel"
        obj = self.work / "ticket.o"
        image = self.work / "body.bin"
        raw = component.extract(obj.read_bytes(), "ticket")[1]
        image.write_bytes(raw)
        self.command("check", source, "ticket", "--out", "bundle")
        verify = "verify", "bundle", source, "ticket", "--image", image, "--json"
        result = json.loads(self.command(*verify, "--python").stdout)
        self.assertTrue(result["accepted"])
        self.assertTrue(result["receipt"]["Python"])
        self.assertEqual(result["receipt"]["Image"], digest(raw))
        image.write_bytes(bytes([raw[0] ^ 1]) + raw[1:])
        self.assertFalse(json.loads(self.command(*verify, fails=True).stdout)["accepted"])
        image.write_bytes(raw)
        source.write_text(source.read_text().replace("stack 48", "stack 64"))
        self.assertFalse(json.loads(self.command(*verify, fails=True).stdout)["accepted"])
        if platform.machine() in ("arm64", "aarch64"):
            main = self.work / "main.c"
            main.write_text('#include "ticket.h"\nint main(void) { return ticket(99) != 100; }\n')
            subprocess.run(["cc", main, obj, "-o", self.work / "app"], check=True)
            subprocess.run([self.work / "app"], check=True, timeout=10)


if __name__ == "__main__":
    unittest.main()
