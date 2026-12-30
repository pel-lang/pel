import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest


PEL = Path(__file__).resolve().parents[2] / "bin/pel"
SOURCE = """pub fn size(data: &[u8]) -> usize {
    if data.len() < 2 { return 0; }
    return (data[0] << 8) | data[1];
}

pub fn tag(data: &[u8], at: usize) -> usize
    ensures result <= 255
{
    if at < data.len() && data[at] != 0 { return data[at] - 1; }
    return 0;
}

fn main() -> error {
    if size("") != 0 { return 1; }
    if size("ac") != 24931 { return 2; }
    if tag("pel", 1) != 100 { return 3; }
    if tag("pel", 3) != 0 { return 4; }
    return 0;
}
"""


class ReadResult(unittest.TestCase):
    def invoke(self, *command, status=0):
        result = subprocess.run(command, capture_output=True, timeout=90)
        self.assertEqual(result.returncode, status, (result.stdout[-700:], result.stderr[-700:]))
        return json.loads(result.stdout)

    def test_standalone_recipient_checks_the_linked_search(self):
        with tempfile.TemporaryDirectory() as home:
            root = Path(home)
            tree = PEL.parents[1]
            offer = [sys.executable, "-IB", tree / "core/offer.py"]
            receiver = root / "receiver"
            receiver.mkdir()
            empty = receiver / "empty"
            empty.mkdir()
            shutil.copy(tree / "target/release/pel-accept", receiver)
            declaration = root / "after.peli"
            declaration.write_text("""fn after(starts: &[u64], pos: usize) -> usize
  stack 0
  requires forall k in 1..starts.len(): starts[k - 1] <= starts[k]
  ensures result <= starts.len(),
          result < starts.len() ==> starts[result] > pos,
          forall j in 0..result: starts[j] <= pos;
""")
            subprocess.run([*offer, "claim", declaration, root / "approved"], check=True, timeout=90)
            shutil.move(root / "approved", receiver / "approved")

            def standalone(*args, refusal=None):
                run = subprocess.run(["./pel-accept", *args], cwd=receiver, capture_output=True, timeout=90,
                                     env={"PATH": str(empty), "HOME": str(empty), "XDG_CACHE_HOME": str(empty)})
                self.assertEqual(run.returncode, 1 if refusal else 0, (run.stdout[-400:], run.stderr[-400:]))
                if refusal is None:
                    return json.loads(run.stdout)
                self.assertIn(refusal, run.stdout + run.stderr)

            profile = standalone("--identify", "approved")
            self.assertFalse(profile["Accepted"])
            proof = root / "proof"
            report = self.invoke(PEL, "check", tree / "examples/location", "after",
                                 "--exact-result", "--out", proof, "--json")
            self.assertEqual(report["program_status"], "open")
            subprocess.run([*offer, "pack", proof, root / "package", "--compact"], check=True, timeout=90)
            shutil.move(root / "package", receiver / "package")
            app = receiver / "location"
            shutil.copyfile(proof / "program", app)
            app.chmod(0o600)
            verify = ["--still", "--verify", "approved", profile["Claim"], "package", "--linked", "location", "after"]
            receipt = standalone(*verify)
            self.assertTrue(receipt["Accepted"])
            self.assertEqual(receipt["Claim"], profile["Claim"])
            self.assertEqual(receipt["Symbol"], "after")
            self.assertEqual(receipt["Linked"], hashlib.sha256(app.read_bytes()).hexdigest())
            self.assertEqual(receipt["Image"], report["component"]["receipt"]["Image"])
            standalone(*verify[:3], "0" * 64, *verify[4:], refusal=b"differs from the selected claim")
            changed = bytearray(app.read_bytes())
            changed[report["component"]["program"]["at"]] ^= 1
            app.write_bytes(changed)
            standalone(*verify, refusal=b"linked bytes differ")
            self.assertEqual(list(empty.iterdir()), [])

    def test_short_packed_read_keeps_the_error_path(self):
        with tempfile.TemporaryDirectory() as home:
            root = Path(home)
            path = root / "main.pel"
            path.write_text("""pub fn field(a: &[u8], i: usize) -> usize {
    match try a[i: le u16] {
        ok(v) { return v; }
        error(code) { return code; }
    }
}

fn main() -> error {
    if field("ABC", 1) != 17218 { return 1; }
    if field("ABC", 2) != 34 { return 2; }
    if field("ABC", 18446744073709551615) != 34 { return 3; }
    return 0;
}
""")
            page = root / "field.peli"
            page.write_text("""fn field(a: &[u8], i: usize) -> usize
    stack 0
    ensures i > a.len() ==> result == 34,
        i <= a.len() && a.len() - i < 2 ==> result == 34,
        i <= a.len() && a.len() - i >= 2 ==> result == a[i: le u16];
""")
            app, objects, proof = (root / name for name in ("app", "objects", "proof"))
            subprocess.run([PEL, "build", root, "-o", app, "--objects", objects], check=True, timeout=30)
            subprocess.run([app], check=True, timeout=5)
            check = self.invoke(PEL, "check", root, "field", "--exact-result", "--out", proof, "--json")
            self.assertEqual(check["program_status"], "open")
            self.assertEqual((proof / "program").read_bytes(), app.read_bytes())
            image = objects / "pel.program.o"
            self.assertEqual((proof / "component.o").read_bytes(), image.read_bytes())
            replay = (PEL, "verify", proof, page, "--program", app, "--object", image, "--json")
            received = self.invoke(*replay)
            self.assertTrue(received["accepted"])
            self.assertEqual(received["receipt"]["Linked"], check["component"]["receipt"]["Linked"])
            law = page.read_text()
            page.write_text(law.replace("le u16", "be u16"))
            self.assertFalse(self.invoke(*replay, status=1)["accepted"])
            page.write_text(law.replace("result == 34", "result == 0", 1))
            self.assertFalse(self.invoke(*replay, status=1)["accepted"])

    def test_packet_fields_and_ordered_checks(self):
        with tempfile.TemporaryDirectory() as home:
            root = Path(home)
            path = root / "main.pel"
            path.write_text(SOURCE)
            bundle = root / "proof"
            check = [PEL, "check", root, "size", "tag", "--exact-result", "--json"]
            size, tag = self.invoke(*check, "--out", bundle)["components"]
            self.assertIn("data.len() >= 2 ==> result == data[0] << 8 | data[1]", size["declaration"])
            self.assertIn("ensures result <= 255,", tag["declaration"])
            self.assertIn("at < data.len() && data[at] != 0 ==> 1 <= data[at]", tag["declaration"])
            self.assertIn("at >= data.len() ==> result == 0", tag["declaration"])
            program = bundle / "program"
            image = bundle / "component.o"
            pages = [bundle / "symbols" / name / "contract.peli" for name in ("size", "tag")]
            verify = [PEL, "verify", bundle, *pages, "--object", image, "--program", program, "--json"]
            replay = self.invoke(*verify, "--python")
            self.assertTrue(replay["accepted"])
            for original, received in zip((size, tag), replay["components"], strict=True):
                self.assertEqual(original["program_status"], "open")
                self.assertNotIn("requires", original["declaration"])
                saved = original["component"]["receipt"]
                seen = received["component"]["receipt"]
                self.assertTrue(seen["Python"])
                for name in ("Image", "Linked", "Interface", "Steps"):
                    self.assertEqual(saved[name], seen[name])
            other = root / "changed.peli"
            other.write_text(size["declaration"].replace("| data[1]", "| data[0]"))
            verify[3] = other
            rejected = self.invoke(*verify, status=1)["components"]
            self.assertFalse(rejected[0]["component"]["accepted"])
            self.assertTrue(rejected[1]["component"]["accepted"])
            unsafe = SOURCE.replace("if data.len() < 2", "let unused = data[2]; if data.len() < 2")
            path.write_text(unsafe.replace("at < data.len() && data[at] != 0",
                                           "data[at] != 0 && at < data.len()"))
            size, tag = self.invoke(*check, status=1)["components"]
            for report, bound in ((size, "2 < data.len()"), (tag, "at < data.len()")):
                self.assertIn(bound + ",", report["declaration"])
                self.assertNotIn("requires", report["declaration"])
                self.assertFalse(report["component"]["accepted"])
                self.assertNotIn("receipt", report["component"])


if __name__ == "__main__":
    unittest.main()
