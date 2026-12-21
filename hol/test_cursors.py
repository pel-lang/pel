import json
from pathlib import Path
import runpy
import unittest


ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(str(ROOT / "hol/cursorscheck.py"))
replace = runpy.run_path(str(ROOT / "hol/test_guidance.py"))["replacements"]


class ElementViews(unittest.TestCase):
    def verify(self):
        return CHECK["release_cursors"](ROOT, self.data, self.data["receiver_log"])

    def test_lending_iterators(self):
        self.data = json.loads((ROOT / "experiments/devloop/cursors-m113.json").read_bytes())
        report = self.verify()
        self.assertEqual((report["exports"], report["rejections"]), (8, 22))
        bad = "0" * 64
        replace(self, self.data, {
            "cursors verified functions cursors_overwrite64 proofs overwrite__pel_u64_body": bad,
            "cursors verified functions cursors_drain64 proofs consume_first__pel_u64_body": bad,
            "cursors verified functions cursors_position8 proofs position__pel_u8_facts": bad,
            "cursors verified linked 2 sha256": bad,
            "cursors verified code cursors_index64": bad,
            "cursors packages iteration elements.peli": bad,
            "cursors packages iteration position.pel": bad,
            "linux_receivers 0 linked": 3,
        }, self.verify)
        self.data["commands"] = [c for c in self.data["commands"] if c["name"] != "cursors reject after_drop"]
        with self.assertRaises(ValueError):
            self.verify()


if __name__ == "__main__":
    unittest.main()
