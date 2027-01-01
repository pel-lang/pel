import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[2]
PEL = ROOT / "bin/pel"
PROJECT = ROOT / "examples/digits"
CLAIM = PROJECT / "output.peli"
CHAIN = ("--chain", "pel_local_emit", "digits", "ascii")


class Pipeline(unittest.TestCase):
    def pel(self, *args, status=0):
        run = subprocess.run([PEL, *args, "--json"], capture_output=True, timeout=240)
        self.assertNotIn(b"Traceback", run.stderr)
        self.assertEqual(run.returncode, status, (run.stderr[-600:], run.stdout[-600:]))
        return json.loads(run.stdout)

    def test_linked_filter_and_map(self):
        for flags in [(), ("--without-search",)]:
            with self.subTest(flags=flags), tempfile.TemporaryDirectory(prefix="two calls ") as d:
                self.exercise(Path(d), flags)

    def exercise(self, root, flags):
        app, obj = root / "digits", root / "objects"
        first, second, combined = root / "kept", root / "converted", root / "both"
        subprocess.run([PEL, "build", PROJECT, *flags, "-o", app, "--objects", obj], check=True, timeout=120)
        for sample in (b"", b"\x0a\xff", bytes(range(256)) * 257, bytes(range(10)) * 8193, b"\xff\x09\x00" * 125):
            expected = bytes(b + 48 for b in sample if b <= 9)
            actual = subprocess.run([app], input=sample, capture_output=True, check=True, timeout=20)
            self.assertEqual((actual.stdout, actual.stderr), (expected, b""))
        a = self.pel("check", PROJECT, "digits", "--exact-result", *flags, "--out", first)
        self.assertTrue(a["component"]["accepted"])
        if flags:
            b, = self.pel("check", PROJECT / "ascii.peli", "--object", obj / "pel.program.o", "--out", second)
            self.assertTrue(b["proved"])
        else:
            b = self.pel("check", PROJECT, "ascii", "--exact-result", "--out", second)
            self.assertTrue(b["component"]["accepted"])
        self.assertEqual((second / "contract.peli").read_bytes(), (PROJECT / "ascii.peli").read_bytes())
        original = CLAIM.read_text()
        wrong = root / "altered.peli"
        wrong.write_text(original.replace("+ 48", "+ 47"))
        inputs = (*CHAIN, "--program", app, "--from-proofs", first, second)
        refused = self.pel("check", wrong, *inputs, "--out", combined, status=1)
        self.assertIn("cannot derive", refused["component"]["reason"])
        self.assertFalse(combined.exists())
        report = self.pel("check", CLAIM, *inputs, "--out", combined)
        result = report["component"]
        self.assertTrue(result["accepted"])
        self.assertEqual(report["scope"], "linked-chain")
        self.assertEqual((combined / "contract.peli").read_bytes(), CLAIM.read_bytes())
        policy = (combined / "policy.thy").read_text()
        self.assertIn("confined entry (entry + extent image)", policy)
        self.assertIn("ready_prefix R W (r 0) (u 0) m test", policy)
        self.assertIn("traversal left_bytes", policy)
        receipt = result["receipt"]
        self.assertEqual(receipt["Predicate"], "chained")
        self.assertEqual(receipt["Linked"], hashlib.sha256(app.read_bytes()).hexdigest())
        self.assertEqual({r["Symbol"] for r in receipt["Regions"]}, set(CHAIN[1:]))
        self.assertEqual(receipt["Bytes"], sum(8 + r["Bytes"] for r in receipt["Regions"]))
        caller = result["program"]
        self.assertLess(caller["begin"], caller["end"])
        self.assertLessEqual(caller["end"], caller["bytes"])
        for directory in (first, second, obj):
            shutil.rmtree(directory)
        for name in ("program", "policy.thy", "contract.peli"):
            (combined / name).unlink()
        answer = self.pel("verify", combined, CLAIM, *CHAIN, "--program", app, "--python")
        self.assertEqual(answer["receipt"], receipt)
        self.assertTrue(answer["python"])
        self.assertEqual(answer["program_status"], "open")
        self.assertEqual(answer["entry_status"], "assumed")
        mismatch = self.pel("verify", combined, wrong, *CHAIN, "--program", app, status=1)
        self.assertFalse(mismatch["accepted"])
        self.assertNotIn("receipt", mismatch)
        changed = root / "changed"
        code = bytearray(app.read_bytes())
        pc = caller["at"] + caller["begin"]
        code[pc + 8] ^= 32
        changed.write_bytes(code)
        failed = self.pel("verify", combined, CLAIM, *CHAIN, "--program", changed, status=1)
        self.assertIn("submitted image differs", failed["reason"])
        code[pc] ^= 1
        changed.write_bytes(code)
        target = self.pel("verify", combined, CLAIM, *CHAIN, "--program", changed, status=1)
        self.assertIn("expected one direct call", target["reason"])
        last = max((combined / "submission").glob("*.holproof"))
        last.write_bytes(last.read_bytes().replace(b"theorem entry ", b"lemma entry "))
        broken = self.pel("verify", combined, CLAIM, *CHAIN, "--program", app, status=1)
        self.assertFalse(broken["accepted"])
        self.assertNotIn("receipt", broken)


if __name__ == "__main__":
    unittest.main()
