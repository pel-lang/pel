import json
from pathlib import Path
import runpy
import unittest


ROOT = Path(__file__).resolve().parents[1]
EVIDENCE = ROOT / "experiments/devloop/views-m110.json"
CHECK = runpy.run_path(str(ROOT / "hol/viewcheck.py"))
replace = runpy.run_path(str(ROOT / "hol/test_guidance.py"))["replacements"]
BAD = "0" * 64


class Views(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = json.loads(EVIDENCE.read_bytes())

    def validate(self):
        return CHECK["release_views"](ROOT, self.data, self.data["receiver_log"])

    def test_contracts_and_reuse(self):
        result = self.validate()
        self.assertEqual(result["exports"], 6)
        self.assertEqual(result["bytes"], [112, 100])
        self.assertEqual(result["rejections"], 10)
        self.assertEqual(result["total"], 44)
        self.assertEqual(result["hits"], [33, 44, 33, 33, 32])

    def test_change_restoration_and_images(self):
        replace(self, self.data, {
            "views source": BAD,
            "views control views_extract code": BAD,
            "views verified functions views_patch proofs main_body": BAD,
            "views steps 0 inventory views_length code": BAD,
            "views steps 1 inventory views_extract proofs program": BAD,
            "views steps 2 inventory views_length code": BAD,
            "views steps 2 inventory views_patch proofs main_body":
                self.data["views"]["steps"][0]["inventory"]["views_patch"]["proofs"]["main_body"],
            "views steps 2 work views_length regenerated": [],
            "views steps 3 inventory views_limit proofs main_body": BAD,
            "views steps 3 work views_extract regenerated": [],
            "views steps 4 inventory views_patch bytes": 28,
        }, self.validate)

    def test_linkage_and_rejections(self):
        denied = next(i for i, c in enumerate(self.data["commands"]) if c["name"] == "view reject overlap")
        replace(self, self.data, {
            "views verified linked 0 sha256": BAD,
            "linux_receivers 0 phase": "elsewhere",
            "linux_receivers 0 images 0": BAD,
            "receiver_log": "",
            f"commands {denied} rejection": "wrong error",
            f"commands {denied} status": 0,
        }, self.validate)
        receipt = self.data["linux_receivers"][0]
        self.data["linux_receivers"].append(dict(receipt, phase="elsewhere"))
        try:
            self.validate()
            self.data["linux_receivers"][-1]["phase"] = "views"
            with self.assertRaises(ValueError):
                self.validate()
        finally:
            self.data["linux_receivers"].pop()


if __name__ == "__main__":
    unittest.main()
