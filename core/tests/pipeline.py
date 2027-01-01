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


class Commands(unittest.TestCase):
    def pel(self, *args, status=0):
        run = subprocess.run([PEL, args[0], "--json", *args[1:]], capture_output=True, timeout=240)
        self.assertNotIn(b"Traceback", run.stderr)
        self.assertEqual(run.returncode, status, (run.stderr[-600:], run.stdout[-600:]))
        if status == 2:
            return run.stderr.decode()
        return json.loads(run.stdout)


class LinkedUpdate(Commands):
    def setUp(self):
        folder = tempfile.TemporaryDirectory(prefix="linked slice ")
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name)
        self.app = self.root / "render"
        self.claim = self.root / "output.peli"
        self.claim.write_bytes(CLAIM.read_bytes())
        self.source = self.root / "main.pel"
        self.source.write_bytes((PROJECT / "main.pel").read_bytes())
        self.proof = self.root / "proof"
        self.symbol = "pel_compose_6_digits_ascii"
        subprocess.run([PEL, "build", self.source, "-o", self.app], check=True, timeout=120)

    def test_selected_image(self):
        check = ("check", self.source, "--contract", self.claim, "--program", self.app,
                 "--chain", "digits", "ascii", "--out", self.proof)
        no_entry = self.pel(*check, status=1)
        self.assertIn("--from-entry", no_entry["component"]["reason"])
        self.assertFalse(self.proof.exists())
        report = self.pel("check", self.source, "--exact-result", "--program", self.app,
                          "--chain", "digits", "ascii", "--from-entry", "--out", self.proof)
        self.assertEqual(report["declaration"], self.claim.read_text())
        self.assertTrue(report["exact_result"])
        self.assertEqual(report["source_functions"], ["digits", "ascii"])
        self.assertEqual(report["functions"], [self.symbol])
        self.assertEqual(report["caller"], "pel_local_emit")
        self.assertEqual(report["entry_status"], "proved")
        self.assertEqual(report["program_status"], "open")
        self.assertTrue(report["component"]["accepted"])
        self.assertIn(f"fn {self.symbol}(", report["declarations"][0])
        self.assertEqual((self.proof / "contract.peli").read_bytes(), self.claim.read_bytes())
        actual = report["component"]["receipt"]
        self.assertEqual({r["Symbol"] for r in actual["Regions"]}, {"pel_local_emit", self.symbol})
        self.assertEqual(actual["Linked"], hashlib.sha256(self.app.read_bytes()).hexdigest())
        point = report["component"]["program"]
        self.assertEqual(point["begin"], 0)
        self.assertEqual(point["end"], point["first_call"] + 4)
        self.assertGreater(point["frame_bytes"], 0)
        verify = ("verify", self.proof, self.claim, "--program", self.app, "--from-entry", "--chain", "pel_local_emit")
        self.assertNotIn("receipt", self.pel(*verify, "digits", "ascii", status=1))
        answer = self.pel(*verify, self.symbol, "--python")
        self.assertTrue(answer["accepted"] and answer["python"])
        self.assertEqual(answer["receipt"], actual)
        self.claim.write_text(CLAIM.read_text().replace("+ 48", "+ 47"))
        wrong = self.pel(*verify, self.symbol, status=1)
        self.assertNotIn("receipt", wrong)
        self.assertEqual(wrong["entry_status"], "open")
        self.claim.write_bytes(CLAIM.read_bytes())
        changed = bytearray(self.app.read_bytes())
        at = point["at"] + point["first_call"]
        changed[at:at + 4] = bytes.fromhex("c0035fd6")
        self.app.write_bytes(changed)
        missing = self.pel(*verify, self.symbol, status=1)
        self.assertIn("one direct call", missing["reason"])

    def test_contract_and_implementation_disagree(self):
        original = CLAIM.read_text()
        args = ("check", self.source, "--contract", self.claim, "--program", self.app,
                "--chain", "pel_local_emit", "digits", "ascii", "--from-entry", "--out", self.proof)
        for before, after in (("+ 48", "+ 47"), ("<= 9 { 1", "<= 8 { 1"), ("old(data[j])", "0")):
            with self.subTest(before=before):
                self.assertIn(before, original)
                self.claim.write_text(original.replace(before, after))
                result = self.pel(*args, status=1)
                self.assertFalse(result["component"]["accepted"])
                self.assertIn(self.symbol, result["component"]["reason"])
                self.assertFalse(self.proof.exists())
        self.claim.write_text(original)
        self.source.write_text(self.source.read_text().replace("+ 48", "+ 47"))
        mismatch = self.pel(*args, status=1)
        self.assertIn(f"different code at '{self.symbol}'", mismatch["component"]["reason"])
        self.assertFalse(self.proof.exists())
        self.assertEqual(subprocess.check_output([self.app], input=b"\0\x09\xff", timeout=10), b"09")


class Pipeline(Commands):
    def test_source_requires_a_matching_program_and_an_unambiguous_caller(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            source, app, pair = root / "main.pel", root / "digits", root / "pair"
            text = (PROJECT / "main.pel").read_text()
            emit = text[text.index("fn emit("):text.index("fn main(")]
            other = emit.replace("fn emit(", "fn send(").replace("write_all(1,", "write_all(2,")
            text = text.replace(emit, emit + other).replace("emit(buffer[..n])?;", "emit(buffer[..n])?; send(buffer[..n])?;")
            source.write_text(text)
            subprocess.run([PEL, "build", source, "--without-search", "-o", app], check=True, timeout=120)
            check = ("check", source, "--contract", CLAIM, "--program", app, "--without-search")
            args = (*check, "--chain", "digits", "ascii")
            for options in ((), ("--from-entry",)):
                ambiguous = self.pel(*args, *options, "--out", pair, status=1)
                for word in ("pel_local_emit", "pel_local_send", "--chain CALLER"):
                    self.assertIn(word, ambiguous["component"]["reason"])
            absent = self.pel(*check, "--chain", "ascii", "digits", "--out", pair, status=1)
            self.assertIn("no supported caller", absent["component"]["reason"])
            self.assertIn("--from-proofs", self.pel(*args, "--from-proofs", pair, pair, status=2))
            self.assertIn("--chain", self.pel("verify", pair, CLAIM, "--program", app, "--chain", "digits", "ascii", status=2))
            self.assertIn("--from-entry requires --chain", self.pel(*check, "--from-entry", status=2))
            self.assertIn("--from-entry requires --chain", self.pel("verify", pair, CLAIM, "--from-entry", status=2))
            self.assertIn("--chain", self.pel("verify", pair, CLAIM, "--program", app, "--from-entry",
                                             "--chain", "digits", status=2))
            self.pel(*args, "--out", source, status=1)
            self.assertEqual(source.read_text(), text)
            source.write_text(text.replace("+ 48", "+ 47"))
            changed = self.pel(*check, *CHAIN, "--out", pair, status=1)
            self.assertIn("different code at 'ascii'", changed["component"]["reason"])
            self.assertFalse(pair.exists())

    def test_linked_filter_and_map(self):
        for flags in [(), ("--without-search",)]:
            with self.subTest(flags=flags), tempfile.TemporaryDirectory(prefix="two calls ") as d:
                self.exercise(Path(d), flags)

    def exercise(self, root, flags):
        app, obj = root / "digits", root / "objects"
        first, second, combined = root / "kept", root / "converted", root / "both"
        subprocess.run([PEL, "build", PROJECT, *(flags or ("--keep-call", "digits")), "-o", app, "--objects", obj], check=True, timeout=120)
        for sample in (b"", b"\x0a\xff", bytes(range(256)) * 257, bytes(range(10)) * 8193, b"\xff\x09\x00" * 125):
            expected = bytes(b + 48 for b in sample if b <= 9)
            actual = subprocess.run([app], input=sample, capture_output=True, check=True, timeout=20)
            self.assertEqual((actual.stdout, actual.stderr), (expected, b""))
        wrong = root / "altered.peli"
        wrong.write_text(CLAIM.read_text().replace("+ 48", "+ 47"))
        if flags:
            a = self.pel("check", PROJECT, "digits", "--exact-result", *flags, "--out", first)
            self.assertTrue(a["component"]["accepted"])
            b, = self.pel("check", PROJECT / "ascii.peli", "--object", obj / "pel.program.o", "--out", second)
            self.assertTrue(b["proved"])
            self.assertEqual((second / "contract.peli").read_bytes(), (PROJECT / "ascii.peli").read_bytes())
            inputs = (CLAIM, *CHAIN, "--from-proofs", first, second)
            refused = self.pel("check", wrong, *CHAIN, "--program", app, "--from-proofs",
                               first, second, "--out", combined, status=1)
            self.assertIn("cannot derive", refused["component"]["reason"])
            self.assertFalse(combined.exists())
            report = self.pel("check", *inputs, "--program", app, "--out", combined)
        else:
            inputs = (PROJECT, "--keep-call", "digits", "--contract", CLAIM, *CHAIN)
            report = self.pel("check", PROJECT, "--keep-call", "digits", "--contract", CLAIM, "--program", app,
                              "--chain", "digits", "ascii", "--out", combined)
            self.assertTrue(report["exact_result"])
            self.assertEqual(report["caller"], "pel_local_emit")
            self.assertEqual(report["functions"], ["digits", "ascii"])
            self.assertEqual(report["declarations"][1], (PROJECT / "ascii.peli").read_text())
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
        changed = root / "changed"
        code = bytearray(app.read_bytes())
        branch = caller["at"] + caller["end"] - 16
        code[branch:branch + 4] = bytes.fromhex("c0035fd6")
        changed.write_bytes(code)
        malformed = self.pel("check", *inputs, "--program", changed, status=1)
        self.assertIn("expected a conditional branch", malformed["component"]["reason"])
        self.from_entry(root, app, inputs if flags else None, combined, result)
        if flags:
            shutil.rmtree(first)
            shutil.rmtree(second)
        shutil.rmtree(obj)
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

    def from_entry(self, root, app, proofs, narrow, assumed):
        out = root / "from entry"
        inputs = proofs or (PROJECT, "--keep-call", "digits", "--contract", CLAIM, "--chain", "digits", "ascii")
        report = self.pel("check", *inputs, "--from-entry", "--program", app, "--out", out)
        self.assertEqual(report["entry_status"], "proved")
        self.assertEqual(report["program_status"], "open")
        self.assertEqual(report["caller"], "pel_local_emit")
        result = report["component"]
        self.assertTrue(result["accepted"])
        caller = result["program"]
        self.assertEqual(caller["begin"], 0)
        self.assertEqual(caller["first_call"], assumed["program"]["begin"])
        self.assertEqual(caller["end"], assumed["program"]["end"])
        self.assertGreater(caller["frame_bytes"], 0)
        self.assertEqual(caller["frame_bytes"] % 16, 0)
        receipt = result["receipt"]
        self.assertEqual(receipt["Image"], assumed["receipt"]["Image"])
        self.assertNotEqual(receipt["Claim"], assumed["receipt"]["Claim"])
        policy = (out / "policy.thy").read_text()
        for term in ("setup_possible left_bytes", "setup_space W r lo", "setup_ready W r h",
                     "caller_bytes slots.", "traversal left_bytes", "wanted R W u z c m nf vf"):
            self.assertIn(term, policy)
        self.assertNotIn(f"r {caller['base_register']} = r 0 ==>", policy)
        for name in ("program", "policy.thy", "contract.peli"):
            (out / name).unlink()
        check = (CLAIM, *CHAIN, "--program", app)
        answer = self.pel("verify", out, *check, "--from-entry", "--python")
        self.assertEqual(answer["receipt"], receipt)
        self.assertTrue(answer["python"])
        self.assertEqual(answer["entry_status"], "proved")
        self.assertEqual(answer["program_status"], "open")
        if not proofs:
            for path, extra in ((out, ()), (narrow, ("--from-entry",))):
                with self.subTest(proof=path.name):
                    mismatch = self.pel("verify", path, *check, *extra, status=1)
                    self.assertFalse(mismatch["accepted"])
                    self.assertNotIn("receipt", mismatch)
            return
        data = bytearray(app.read_bytes())
        start = caller["at"]
        faulty = root / "misaligned-frame"
        data[start + 1] ^= 4
        faulty.write_bytes(data)
        data[start + 1] ^= 4
        failed = self.pel("verify", out, CLAIM, *CHAIN, "--program", faulty, "--from-entry", status=1)
        self.assertIn("16-byte aligned frame", failed["reason"])
        self.assertEqual(failed["entry_status"], "open")
        self.assertNotIn("receipt", failed)
        save = (0xAA0003E0 | caller["base_register"]).to_bytes(4, "little")
        at = data.index(save, start, start + caller["first_call"])
        data[at + 2] = 2
        faulty = root / "wrong-copy"
        faulty.write_bytes(data)
        rejected = root / "rejected"
        reason = self.pel("check", *proofs, "--program", faulty, "--from-entry", "--out", rejected, status=1)
        self.assertIn("register saves and slice arguments", reason["component"]["reason"])
        self.assertEqual(reason["entry_status"], "open")
        self.assertFalse(rejected.exists())
        failed = self.pel("verify", out, CLAIM, *CHAIN, "--program", faulty, "--from-entry", status=1)
        self.assertIn("submitted image differs", failed["reason"])
        self.assertNotIn("receipt", failed)


if __name__ == "__main__":
    unittest.main()
