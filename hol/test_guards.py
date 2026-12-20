import json
from pathlib import Path
import runpy
import unittest


ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(str(ROOT / "hol/guardscheck.py"))
replace = runpy.run_path(str(ROOT / "hol/test_guidance.py"))["replacements"]


class CheckedCleanup(unittest.TestCase):
    def verify(self):
        return CHECK["release_guards"](ROOT, self.data, self.data["receiver_log"])

    def test_release_on_every_exit(self):
        self.data = json.loads((ROOT / "experiments/devloop/guards-m110.json").read_bytes())
        report = self.verify()
        self.assertEqual((report["exports"], report["rejections"]), (7, 22))
        bad = "0" * 64
        replace(self, self.data, {
            "guards verified functions guards_clear64 proofs guarded__pel_u64_body": bad,
            "guards verified functions guards_nested8 proofs scoped_store__pel_u8_body": bad,
            "guards verified functions guards_walk64 proofs walk__pel_u64_facts": bad,
            "guards verified linked 2 sha256": bad,
            "guards verified code guards_reserve_once": bad,
            "guards packages lease release.peli": bad,
            "guards packages lease dispose.pel": bad,
            "linux_receivers 0 linked": 3,
        }, self.verify)
        self.data["commands"] = [c for c in self.data["commands"] if c["name"] != "guards reject twice"]
        with self.assertRaises(ValueError):
            self.verify()


if __name__ == "__main__":
    unittest.main()
