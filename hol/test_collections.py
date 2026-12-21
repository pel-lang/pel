import json
from pathlib import Path
import runpy
import unittest


ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(str(ROOT / "hol/collectionscheck.py"))
replace = runpy.run_path(str(ROOT / "hol/test_guidance.py"))["replacements"]


class Handles(unittest.TestCase):
    def verify(self):
        return CHECK["release_collections"](ROOT, self.data, self.data["receiver_log"])

    def test_shared_handles_proofs(self):
        self.data = json.loads((ROOT / "experiments/devloop/collections-m113.json").read_bytes())
        report = self.verify()
        self.assertEqual((report["exports"], report["rejections"]), (18, 31))
        bad = "0" * 64
        replace(self, self.data, {
            "collections verified functions collections_put8 proofs cell_find_body": bad,
            "collections verified functions collections_connect proofs claim_body": bad,
            "collections verified functions collections_prune proofs cell_resolve_body": bad,
            "collections verified functions collections_target proofs vocab_endpoints": bad,
            "collections verified linked 2 sha256": bad,
            "collections verified code collections_front": bad,
            "collections packages handles cell_prune.pel": bad,
            "collections packages handles binding.peli": bad,
            "linux_receivers 0 linked": 3,
        }, self.verify)
        self.data["commands"] = [c for c in self.data["commands"] if c["name"] != "collections reject order"]
        with self.assertRaises(ValueError):
            self.verify()


if __name__ == "__main__":
    unittest.main()
