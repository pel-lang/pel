import json
from pathlib import Path
import runpy
import unittest


ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(str(ROOT / "hol/tableviewcheck.py"))
replace = runpy.run_path(str(ROOT / "hol/test_guidance.py"))["replacements"]


class RecordViews(unittest.TestCase):
    def verify(self):
        return CHECK["release_tableview"](ROOT, self.data, self.data["receiver_log"])

    def test_typed_ranges(self):
        self.data = json.loads((ROOT / "experiments/devloop/tableview-m111.json").read_bytes())
        report = self.verify()
        self.assertEqual((report["exports"], report["rejections"]), (11, 28))
        bad = "0" * 64
        replace(self, self.data, {
            "tableview verified functions tableview_keywire proofs record_key__pel_l57697265_body": bad,
            "tableview verified functions tableview_select proofs main_body": bad,
            "tableview verified functions tableview_scratch proofs main_facts": bad,
            "tableview verified linked 2 sha256": bad,
            "tableview verified code tableview_countwire": bad,
            "tableview packages recordspan record_byte.pel": bad,
            "tableview packages recordspan record_count.pel": bad,
            "linux_receivers 0 linked": 3,
        }, self.verify)
        self.data["commands"] = [c for c in self.data["commands"] if c["name"] != "tableview reject padding"]
        with self.assertRaises(ValueError):
            self.verify()


if __name__ == "__main__":
    unittest.main()
