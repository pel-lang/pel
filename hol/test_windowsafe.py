import json
from pathlib import Path
import runpy
import unittest


ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(str(ROOT / "hol/windowsafecheck.py"))
replace = runpy.run_path(str(ROOT / "hol/test_guidance.py"))["replacements"]


class BorrowedResults(unittest.TestCase):
    def verify(self):
        return CHECK["release_windowsafe"](ROOT, self.data, self.data["receiver_log"])

    def test_reading_fallible_generic_borrow_signatures(self):
        reader = runpy.run_path(str(ROOT / "hol/roundtrip.py"))
        forms = (ROOT / "examples/checkedviews/range.peli").read_text()
        bodies = {}
        fns, _, _ = reader["read_source"]([forms], bodies)
        self.assertEqual(set(fns), {"checked_range", "checked_target", "checked_space"})
        for name, spec in fns.items():
            self.assertTrue(spec["fallible_view"])
            for ty in ("u8", "u64"):
                reader["inline_view"](name, spec, bodies[name][1], {"T": ty})
        for old, new in [
            ("return Err(code);", "return Ok(code);"),
            ("return Ok(&s[lo..hi]);", "return &s[lo..hi];"),
            ("Ok(&s[lo..hi])", "Ok(&other[lo..hi])"),
            ("Result<&'a [T], usize>", "Result<&'b [T], usize>"),
            ("Result<&'a [T], usize>", "Result<&'a mut [T], usize>"),
        ]:
            changed = {}
            malformed, _, _ = reader["read_source"]([forms.replace(old, new)], changed)
            with self.subTest(new=new), self.assertRaises(reader["No"]):
                reader["inline_view"]("checked_range", malformed["checked_range"], changed["checked_range"][1], {"T": "u8"})

    def test_checked_ranges_and_propagated_loans(self):
        self.data = json.loads((ROOT / "experiments/devloop/windowsafe-m110.json").read_bytes())
        report = self.verify()
        self.assertEqual((report["exports"], report["rejections"]), (8, 28))
        bad = "0" * 64
        replace(self, self.data, {
            "windowsafe verified functions windowsafe_width8 proofs main_body": bad,
            "windowsafe verified functions windowsafe_write64 proofs fill_range__pel_u64_body": bad,
            "windowsafe verified functions windowsafe_copy8 proofs copy_window__pel_u8_body": bad,
            "windowsafe verified functions windowsafe_append64 proofs extend_from__pel_u64_body": bad,
            "windowsafe verified linked 1 sha256": bad,
            "windowsafe verified code windowsafe_copy64": bad,
            "windowsafe packages checkedviews range.peli": bad,
            "windowsafe packages checkedviews append_window.pel": bad,
            "windowsafe packages combine extend_from.pel": bad,
            "windowsafe failed_obligations before 1": "return",
            "windowsafe failed_obligations collision 0": "foo",
            "linux_receivers 0 linked": 3,
        }, self.verify)
        self.data["commands"] = [c for c in self.data["commands"] if c["name"] != "windowsafe reject lifetime"]
        with self.assertRaises(ValueError):
            self.verify()


if __name__ == "__main__":
    unittest.main()
