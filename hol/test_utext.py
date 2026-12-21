import json
from pathlib import Path
import runpy
import unittest


ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(str(ROOT / "hol/utextcheck.py"))
replace = runpy.run_path(str(ROOT / "hol/test_guidance.py"))["replacements"]


class TextBuffer(unittest.TestCase):
    def verify(self):
        return CHECK["release_utext"](ROOT, self.data, self.data["receiver_log"])

    def test_text_proofs(self):
        self.data = json.loads((ROOT / "experiments/devloop/utext-m113.json").read_bytes())
        report = self.verify()
        self.assertEqual((report["exports"], report["rejections"]), (6, 16))
        bad = "0" * 64
        replace(self, self.data, {
            "utext verified functions utext_join proofs vec_extend__pel_u8_body": bad,
            "utext verified functions utext_append64 proofs renew_body": bad,
            "utext verified functions utext_truncate proofs valid_body": bad,
            "utext verified functions utext_join proofs vocab_coding": bad,
            "utext verified linked 2 sha256": bad,
            "utext verified code utext_step": bad,
            "utext packages utf8 width.steps": bad,
            "utext packages text coding.peli": bad,
            "linux_receivers 0 linked": 3,
        }, self.verify)
        self.data["commands"] = [c for c in self.data["commands"] if c["name"] != "utext reject split"]
        with self.assertRaises(ValueError):
            self.verify()


if __name__ == "__main__":
    unittest.main()
