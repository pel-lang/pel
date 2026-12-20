import json
from pathlib import Path
import runpy
import unittest


ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(str(ROOT / "hol/fieldviewcheck.py"))
replace = runpy.run_path(str(ROOT / "hol/test_guidance.py"))["replacements"]
BAD = "0" * 64


class FieldViews(unittest.TestCase):
    def setUp(self):
        self.data = json.loads((ROOT / "experiments/devloop/fieldviews-m110.json").read_bytes())

    def validate(self):
        return CHECK["release_fieldviews"](ROOT, self.data, self.data["receiver_log"])

    def test_checked_clients_and_lifetimes(self):
        result = self.validate()
        self.assertEqual(result["exports"], 4)
        self.assertEqual(result["rejections"], 10)
        self.assertEqual(set(result["bytes"]), {"fieldviews_" + op for op in ("key", "pair", "rotate", "write")})

    def test_storage_and_code(self):
        replace(self, self.data, {
            "fieldviews package": BAD,
            "fieldviews verified policy_sha256": BAD,
            "fieldviews verified code fieldviews_pair": BAD,
            "fieldviews verified functions fieldviews_write proofs main_body": BAD,
            "fieldviews verified independent": "unchecked",
            "fieldviews verified linked 1 platform": "other",
            "fieldviews verified linked 1 sha256": BAD,
        }, self.validate)

    def test_rejections_and_linked_images(self):
        denied = next(i for i, c in enumerate(self.data["commands"]) if c["name"] == "field range reject borrow")
        guest = next(i for i, r in enumerate(self.data["linux_receivers"]) if r["phase"] == "fieldviews")
        replace(self, self.data, {
            f"commands {denied} rejection": "wrong owner",
            f"commands {denied} status": 0,
            f"linux_receivers {guest} images 1": BAD,
            f"linux_receivers {guest} exports": 3,
            "receiver_log": "",
        }, self.validate)
        self.data["linux_receivers"][guest]["images"][1] = "bad"
        self.data["fieldviews"]["verified"]["linked"][1]["sha256"] = "bad"
        with self.assertRaises(ValueError):
            self.validate()


if __name__ == "__main__":
    unittest.main()
