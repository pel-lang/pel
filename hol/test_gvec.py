import json
from pathlib import Path
import runpy
import unittest


ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(str(ROOT / "hol/gveccheck.py"))
replace = runpy.run_path(str(ROOT / "hol/test_guidance.py"))["replacements"]


class Growing(unittest.TestCase):
    def verify(self):
        return CHECK["release_gvec"](ROOT, self.data, self.data["receiver_log"])

    def test_shared_allocation_proofs(self):
        self.data = json.loads((ROOT / "experiments/devloop/gvec-m113.json").read_bytes())
        report = self.verify()
        self.assertEqual((report["exports"], report["rejections"]), (14, 24))
        bad = "0" * 64
        replace(self, self.data, {
            "gvec verified functions gvec_insert8 proofs vec_push__pel_u8_body": bad,
            "gvec verified functions gvec_resize64 proofs renew_body": bad,
            "gvec verified functions gvec_remove8 proofs inspect_body": bad,
            "gvec verified functions gvec_insert64 proofs vocab_expand": bad,
            "gvec verified linked 2 sha256": bad,
            "gvec verified code gvec_pop8": bad,
            "gvec packages growth vec_insert.pel": bad,
            "gvec packages blocks ledger.peli": bad,
            "linux_receivers 0 linked": 3,
        }, self.verify)
        self.data["commands"] = [c for c in self.data["commands"] if c["name"] != "gvec reject shift"]
        with self.assertRaises(ValueError):
            self.verify()


if __name__ == "__main__":
    unittest.main()
