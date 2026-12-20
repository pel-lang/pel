import json
from pathlib import Path
import runpy
import unittest


ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(str(ROOT / "hol/extentscheck.py"))
replace = runpy.run_path(str(ROOT / "hol/test_guidance.py"))["replacements"]


class AlignedAllocation(unittest.TestCase):
    def verify(self):
        return CHECK["release_extents"](ROOT, self.data, self.data["receiver_log"])

    def test_aligned_extents(self):
        self.data = json.loads((ROOT / "experiments/devloop/extents-m112.json").read_bytes())
        report = self.verify()
        self.assertEqual((report["exports"], report["rejections"]), (14, 29))
        bad = "0" * 64
        replace(self, self.data, {
            "extents verified functions extents_resize64 proofs move_span__pel_u64_body": bad,
            "extents verified functions extents_allocate8 proofs acquire_span__pel_u8_body": bad,
            "extents verified functions extents_write64 proofs write_span__pel_u64_facts": bad,
            "extents verified linked 2 sha256": bad,
            "extents verified code extents_check8": bad,
            "extents packages granules spans.peli": bad,
            "extents packages granules span_count.pel": bad,
            "linux_receivers 0 linked": 3,
        }, self.verify)
        self.data["commands"] = [c for c in self.data["commands"] if c["name"] != "extents reject copy"]
        with self.assertRaises(ValueError):
            self.verify()


if __name__ == "__main__":
    unittest.main()
