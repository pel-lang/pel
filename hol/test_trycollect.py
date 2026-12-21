import json
from pathlib import Path
import runpy
import unittest


ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(str(ROOT / "hol/trycollectcheck.py"))
replace = runpy.run_path(str(ROOT / "hol/test_guidance.py"))["replacements"]


class MixedResults(unittest.TestCase):
    def verify(self):
        return CHECK["release_trycollect"](ROOT, self.data, self.data["receiver_log"])

    def test_error_after_move_and_error_during_iteration(self):
        self.data = json.loads((ROOT / "experiments/devloop/trycollect-m110.json").read_bytes())
        report = self.verify()
        self.assertEqual((report["exports"], report["rejections"]), (4, 20))
        bad = "0" * 64
        replace(self, self.data, {
            "trycollect verified functions trycollect_two8 proofs get_at__pel_u8_body": bad,
            "trycollect verified functions trycollect_two64 proofs append__pel_u64_facts": bad,
            "trycollect verified functions trycollect_extend8 proofs extend_from__pel_u8_body": bad,
            "trycollect verified linked 1 sha256": bad,
            "trycollect verified code trycollect_extend64": bad,
            "trycollect packages checked get_at.pel": bad,
            "trycollect packages combine gather_two.pel": bad,
            "trycollect packages combine extend_from.pel": bad,
            "linux_receivers 0 linked": 3,
        }, self.verify)
        self.data["commands"] = [c for c in self.data["commands"] if c["name"] != "trycollect reject rollback"]
        with self.assertRaises(ValueError):
            self.verify()


if __name__ == "__main__":
    unittest.main()
