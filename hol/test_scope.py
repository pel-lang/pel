import json
from pathlib import Path
import runpy
import unittest


ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(str(ROOT / "hol/scopecheck.py"))
replace = runpy.run_path(str(ROOT / "hol/test_guidance.py"))["replacements"]


class ScopedMappings(unittest.TestCase):
    def setUp(self):
        self.data = json.loads((ROOT / "experiments/devloop/scopemap-m112.json").read_bytes())

    def verify(self):
        return CHECK["release_scopemap"](ROOT, self.data, self.data["receiver_log"])

    def test_grant_and_cleanup(self):
        result = self.verify()
        self.assertEqual((result["apps"], result["rejections"]), (2, 13))
        self.assertEqual(result["workload"], dict(steps=8192, errors=4217))
        bad = "0" * 64
        replace(self, self.data, {
            "scopemap clients c": bad,
            "scopemap apps scoperead sources main.pel": bad,
            "scopemap apps scoperead target": "region",
            "scopemap apps scoperead verification stack_bytes": 112,
            "scopemap apps scoperead verification checked_theorems 9": "forged",
            "scopemap apps scoperead proofs scopeentry": "wrong",
            "scopemap apps scopewrite adapter": "",
            "scopemap apps scopewrite proofs try_extent__pel_u32_body": "wrong",
            "scopemap apps scopewrite policy_sha256": bad,
            "scopemap apps scopewrite verification target": "pel-linux-arm64-region64-1",
            "scopemap apps scopewrite verification symbol": "pel_scoperead",
            "scopemap apps scopewrite linked 1 sha256": bad,
            "scopemap apps scopewrite code": bad,
            "scopemap workload errors": 0,
            "linux_profiles scopemap-c peak_kib": 0,
            "linux_regions 0 function_sha256": bad,
        }, self.verify)
        self.data["commands"] = [c for c in self.data["commands"] if c["name"] != "scopemap reject cleanup"]
        with self.assertRaises(ValueError):
            self.verify()

    def test_profile_and_abi_are_separate(self):
        queue = json.loads((ROOT / "experiments/devloop/queue-m113.json").read_bytes())
        self.data["queue"] = queue["queue"]
        self.data["linux_profiles"].update(queue["linux_profiles"])
        for key in ("linux_regions", "linux", "commands"):
            self.data[key].extend(queue[key])
        self.data["receiver_log"] = "\n".join([self.data["receiver_log"], queue["receiver_log"], "PEL LINUX REGIONS 5"])
        self.assertEqual(self.verify()["apps"], 2)
        release = runpy.run_path(str(ROOT / "hol/queuecheck.py"))["release_queue"]
        self.assertEqual(release(ROOT, self.data, self.data["receiver_log"])["apps"], 3)
        self.data["linux_regions"][1] = self.data["linux_regions"][-1]
        with self.assertRaises(ValueError):
            self.verify()


if __name__ == "__main__":
    unittest.main()
