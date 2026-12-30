import json
from pathlib import Path
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[2]
PEL = ROOT / "bin/pel"
SOURCE = Path(__file__).with_suffix(".pel").read_text()


class ExecutionLoans(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.work = Path(temp.name)

    def pel(self, *args, status=0):
        proc = subprocess.run([PEL, *args], cwd=self.work, capture_output=True, timeout=360)
        self.assertEqual(proc.returncode, status, (proc.stdout, proc.stderr))
        if "--json" in args:
            report = json.loads(proc.stdout)
            self.assertEqual(report["accepted"], status == 0)
            return report

    def test_returned_windows_keep_their_lender_bounds_and_permissions(self):
        src = self.work / "views.pel"
        src.write_text(SOURCE)
        names = ("length", "fetch_word", "sample", "stamp", "prefix_size")
        claim = (src, *names, "--execution", "--json")
        made = self.pel("check", *claim, "--out", "proof")["definitions"]
        seen = self.pel("verify", "proof", *claim, "--python")["definitions"]
        self.assertEqual([item["symbol"] for item in seen], list(names))
        for a, b in zip(made, seen):
            self.assertTrue(b["receipt"]["Python"])
            for key in ("Input", "Image", "Reference", "Demands"):
                self.assertEqual(a["receipt"][key], b["receipt"][key])

        def stale(name, text):
            src.write_text(text)
            proof = self.work / "proof" / "symbols" / name
            bad = self.pel("verify", proof, src, name, "--execution", "--json", status=1)
            self.assertIn("does not prove this contract", bad["reason"])
            self.assertNotIn("receipt", bad)

        stale("length", SOURCE.replace("from b", "from a").replace("b[..n]", "a[..n]"))
        other = self.pel("check", src, "length", "--execution", "--json")
        self.assertEqual(other["receipt"]["Image"], made[0]["receipt"]["Image"])
        self.assertNotEqual(other["reference"], made[0]["reference"])

        stale("length", SOURCE.replace("return b[..n];", "let dead = 9 / n; return b[..n];"))
        for search in ((), ("--without", "haste")):
            unsafe = self.pel("check", src, "length", "--execution", "--json", *search, status=1)
            self.assertIn("cannot prove division (0 < n)", unsafe["reason"])
            self.assertNotIn("receipt", unsafe)

        stale("stamp", SOURCE.replace("first <= last, ", "first <= s.len(), "))
        overlap = self.pel("check", src, "stamp", "--execution", "--json", status=1)
        self.assertIn("disjoint", overlap["reason"])

    def test_record_fields_bind_the_ordinary_object_and_the_helper_claim(self):
        src = self.work / "read_note.pel"
        original = (ROOT / "core/examples/read_note.pel").read_text()
        src.write_text(original)
        obj = self.work / "read.o"
        self.pel("build", "--library", src, "read_note", "-o", obj)
        claim = (src, "read_note", "--execution", "--object", obj, "--json")
        made = self.pel("check", *claim, "--out", "proof")
        verify = ("verify", "proof", *claim)
        seen = self.pel(*verify, "--python")
        self.assertTrue(seen["receipt"]["Python"])
        self.assertEqual(seen["receipt"]["Image"], made["receipt"]["Image"])

        src.write_text(original.replace("result.key is s[17..", "result.key is s[16.."))
        stale = self.pel(*verify, status=1)
        self.assertIn("does not prove this contract", stale["reason"])
        self.assertNotIn("receipt", stale)
        false = self.pel("check", *claim, status=1)
        self.assertIn("postcondition", false["reason"])

        src.write_text(original)
        changed = bytearray(obj.read_bytes())
        changed[seen["object"]["at"]] ^= 1
        obj.write_bytes(changed)
        mismatch = self.pel(*verify, status=1)
        self.assertIn("submitted bytes differ", mismatch["reason"])
        self.assertNotIn("receipt", mismatch)

    def test_early_and_joined_results_of_an_inlined_predicate(self):
        src = self.work / "predicate.pel"
        src.write_text(SOURCE)
        claim = (src, "whole_size", "empty_mark", "--execution", "--json")
        self.pel("check", *claim, "--out", "proof")
        result = self.pel("verify", "proof", *claim, "--python")
        self.assertEqual([r["receipt"]["Python"] for r in result["definitions"]], [True, True])
        src.write_text(SOURCE.replace("at >= s.len() || s[at] == 0", "s[at] == 0 || at >= s.len()"))
        for action in (("verify", "proof"), ("check",)):
            refused = self.pel(*action, *claim, status=1)["definitions"]
            self.assertEqual([r["accepted"] for r in refused], [False, False])
            for item in refused:
                self.assertNotIn("receipt", item)
                if action[0] == "check":
                    self.assertIn("at < s.len()", item["reason"])

    def test_slot_insertion_checks_the_guard_before_lending_the_page(self):
        src = ROOT / "core/examples/record_slots.pel"
        self.pel("build", "--library", src, "insert_note", "-o", "slot.o")
        claim = (src, "insert_note", "--execution", "--object", "slot.o", "--json")
        made = self.pel("check", *claim, "--out", "proof")
        got = self.pel("verify", "proof", *claim, "--python")
        self.assertTrue(got["receipt"]["Python"])
        self.assertEqual(made["receipt"]["Image"], got["receipt"]["Image"])

    def test_longer_search_keeps_the_ordinary_image(self):
        src = ROOT / "core/examples/record_slots.pel"
        self.pel("build", "--library", src, "find_note", "-o", "find.o")
        claim = (src, "find_note", "--execution", "--object", "find.o", "--json")
        made = self.pel("check", *claim, "--without", "haste", "--out", "proof")
        verified = self.pel("verify", "proof", *claim, "--python")
        self.assertTrue(verified["receipt"]["Python"])
        for key in ("Image", "Input", "Reference", "Demands"):
            self.assertEqual(made["receipt"][key], verified["receipt"][key])
        obj = self.work / "find.o"
        changed = bytearray(obj.read_bytes())
        changed[made["object"]["at"]] ^= 1
        obj.write_bytes(changed)
        bad = self.pel("check", *claim, "--without", "haste", status=1)
        self.assertIn("differs from the ordinary compiled function", bad["reason"])
        self.assertNotIn("receipt", bad)

    def test_execution_modes_refuse_image_changing_switches(self):
        src = ROOT / "core/examples/record_slots.pel"
        for mode in ("--execution", "--events", "--process"):
            for skip in ("order", "vectors", "haste,range"):
                with self.subTest(mode=mode, skip=skip):
                    bad = self.pel("check", src, "find_note", mode, "--without", skip, "--json", status=1)
                    self.assertIn("only --without haste", bad["reason"])
                    self.assertNotIn("receipt", bad)


if __name__ == "__main__":
    unittest.main()
