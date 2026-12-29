import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from verify import ROOT, digest


PEL = ROOT / "bin/pel"
FRAME = """const ROOM: usize = 64;
fn frame(n: usize) -> usize stack ROOM {
    let mut slots: [u64; 3];
    slots[1] = n;
    return slots[1];
}
"""
SMALL = "fn small(n: usize) -> usize { return n; }\n"


class ExecutionBudget(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.work = Path(folder.name)

    def command(self, *args, status=0):
        result = subprocess.run([PEL, *args], cwd=self.work, capture_output=True, text=True, timeout=240)
        self.assertEqual(result.returncode, status, (result.stdout, result.stderr))
        self.assertNotIn("Traceback", result.stderr)
        return result

    def query(self, *args, accepted=True):
        report = json.loads(self.command(*args, "--json", status=0 if accepted else 1).stdout)
        self.assertEqual(report["accepted"], accepted, report)
        if not accepted:
            self.assertNotIn("receipt", report)
        return report

    def bound(self, report, amount, origin, pinned=False):
        self.assertEqual(report["stack"], dict(bytes=amount, origin=origin, pinned=pinned))
        receipt = report["receipt"]
        self.assertTrue(receipt["OK"])
        self.assertEqual(receipt["SelectedInput"], report["selected"])
        self.assertEqual(receipt["Input"], report["effective"])
        self.assertEqual(receipt["StackBytes"], amount)
        self.assertEqual(receipt["StackOrigin"], origin)
        self.assertEqual(receipt["StackPinned"], pinned)
        self.assertEqual(report["selected"] != report["effective"], origin == "inferred")

    def test_local_source_selects_the_budget_and_linked_image(self):
        lib = ROOT / "core/examples/dump.pel"
        original = lib.read_bytes()
        app = self.work / "main.pel"
        app.write_text("use dump;\npub fn app(args: &[u8]) -> usize with io stack 4096 { return dump_check(args); }\n")
        self.command("build", "--library", lib, "dump_check", "--infer-stack", "--system", "linux", "-o", "sum.o")
        (self.work / "sum.stack.pel").unlink()
        self.command("build", app, "app", "--locate", "dump_check", "--system", "linux", "-o", "app")
        base = (lib, "dump_check", "--execution", "--object", "sum.o", "--program", "app")
        args = (*base, "--infer-stack")
        proof = self.work / "proof"
        report = self.query("check", *args, "--out", proof)
        self.bound(report, 128, "inferred")
        self.assertEqual(report["program_status"], "open")
        self.assertEqual(report["receipt"]["Linked"], digest((self.work / "app").read_bytes()))
        self.assertEqual(report["object"]["bytes"], report["program"]["bytes"])
        self.assertEqual(json.loads((proof / "receipt.json").read_bytes()), report["receipt"])
        effective = (proof / "input.pel").read_bytes()
        self.assertEqual(digest(effective), report["effective"])
        self.assertEqual(digest(effective.replace(b" stack 128", b"", 1)), report["selected"])
        self.assertIn(b"covered 16 admitted expected agreed 128 image", (proof / "reference.thy").read_bytes())
        for name in ("input.pel", "receipt.json", "reference.thy", "demands.thy"):
            (proof / name).unlink()
        checked = self.query("verify", proof, *args, "--stack-bytes", "128", "--python")
        self.bound(checked, 128, "inferred", True)
        self.assertTrue(checked["receipt"]["Python"])
        for field in ("selected", "effective", "reference", "demands", "program"):
            self.assertEqual(checked[field], report[field])
        projected = self.query("verify", proof, app, "dump_check", "--execution", "--infer-stack",
                               "--entry", "app", "--program", "app")
        self.bound(projected, 128, "inferred")
        for field in ("reference", "demands", "program"):
            self.assertEqual(projected[field], report[field])
        self.assertIn("stack bound", self.query("verify", proof, *base, accepted=False)["reason"])
        for wrong in ("112", "144"):
            stale = self.query("verify", proof, *args, "--stack-bytes", wrong, accepted=False)
            self.assertIn("found 128", stale["reason"])
        for name, key in (("sum.o", "object"), ("app", "program")):
            path = self.work / name
            saved = path.read_bytes()
            changed = bytearray(saved)
            changed[report[key]["at"]] ^= 1
            path.write_bytes(changed)
            self.query("verify", proof, *args, accepted=False)
            path.write_bytes(saved)
        self.assertEqual(original, lib.read_bytes())
        self.assertFalse((self.work / "sum.stack.pel").exists())

    def test_declarations_and_unchanged_images(self):
        src = self.work / "frames.pel"
        src.write_text(FRAME + SMALL)
        args = (src, "frame", "small", "--execution", "--infer-stack")
        failed = self.query("check", *args, "--stack-bytes", "64", "--out", "partial", accepted=False)
        self.assertIn("found 0", failed["definitions"][1]["reason"])
        self.assertFalse((self.work / "partial").exists())
        group = self.query("check", *args, "--out", "group")
        first, second = group["definitions"]
        self.bound(first, 64, "declared")
        self.bound(second, 0, "none")
        proof = self.work / "group/symbols/frame"
        self.assertIn("stack ROOM", (proof / "input.pel").read_text())
        verify = ("verify", proof, src, "frame", "--execution", "--infer-stack")
        self.bound(self.query(*verify, "--stack-bytes", "64"), 64, "declared", True)
        small = self.query("verify", "group/symbols/small", src, "small", "--execution",
                           "--infer-stack", "--stack-bytes", "0")
        self.bound(small, 0, "none", True)
        for change in (FRAME.replace("= 64;", "= 80;"), FRAME.replace("return slots", "let lost = 9 / n; return slots")):
            src.write_text(change + SMALL)
            refused = self.query(*verify, accepted=False)
            self.assertIn("does not prove this contract", refused["reason"])
        src.write_text(FRAME.replace("= 64;", "= 16;"))
        refused = self.query("check", *args[:2], "--execution", "--infer-stack", "--out", "rejected", accepted=False)
        self.assertIn("bytes of stack", refused["reason"])
        self.assertFalse((self.work / "rejected").exists())

    def test_explicit_opt_in(self):
        for command in (("check", "input.pel"), ("verify", "proof", "input.pel")):
            for flags in (("--infer-stack",), ("--definition", "--infer-stack"),
                          ("--execution", "--stack-bytes", "0"),
                          ("--execution", "--infer-stack", "--stack-bytes", "-1")):
                self.command(*command, *flags, status=2)


if __name__ == "__main__":
    unittest.main()
