import json
from pathlib import Path
import runpy
import unittest


ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(str(ROOT / "hol/propagatecheck.py"))
replace = runpy.run_path(str(ROOT / "hol/test_guidance.py"))["replacements"]


class Propagate(unittest.TestCase):
    def verify(self):
        return CHECK["release_propagate"](ROOT, self.data, self.data["receiver_log"])

    def test_owned_results(self):
        self.data = json.loads((ROOT / "experiments/devloop/propagate-m110.json").read_bytes())
        report = self.verify()
        self.assertEqual((report["exports"], report["rejections"]), (3, 17))
        bad = "0" * 64
        replace(self, self.data, {
            "propagate verified functions propagate_pair8 proofs append_pair__pel_u8_body": bad,
            "propagate verified functions propagate_pair64 proofs append__pel_u64_body": bad,
            "propagate verified functions propagate_consume proofs staged_body": bad,
            "propagate verified linked 2 sha256": bad,
            "propagate verified code propagate_pair8": bad,
            "propagate packages attempts append_pair.pel": bad,
            "propagate packages fallible update.pel": bad,
            "linux_receivers 0 linked": 3,
        }, self.verify)
        self.data["commands"] = [c for c in self.data["commands"] if c["name"] != "propagate reject cleanup"]
        with self.assertRaises(ValueError):
            self.verify()


if __name__ == "__main__":
    unittest.main()
