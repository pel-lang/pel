import json
from pathlib import Path
import runpy
import unittest


ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(str(ROOT / "hol/bloblibcheck.py"))
replace = runpy.run_path(str(ROOT / "hol/test_guidance.py"))["replacements"]


class OwnedValues(unittest.TestCase):
    def verify(self):
        return CHECK["release_bloblib"](ROOT, self.data, self.data["receiver_log"])

    def test_replace_load_and_consume(self):
        self.data = json.loads((ROOT / "experiments/devloop/bloblib-m113.json").read_bytes())
        report = self.verify()
        self.assertEqual((report["exports"], report["rejections"]), (10, 28))
        bad = "0" * 64
        replace(self, self.data, {
            "bloblib verified functions bloblib_save8 proofs replace_run_body": bad,
            "bloblib verified functions bloblib_save64 proofs vocab_selection": bad,
            "bloblib verified functions bloblib_load8 proofs copy_from__pel_u8_body": bad,
            "bloblib verified functions bloblib_take64 proofs load_blob__pel_u64_body": bad,
            "bloblib verified functions bloblib_erase64 proofs close_slot__pel_u64_body": bad,
            "bloblib verified functions bloblib_shift8 proofs reissue_body": bad,
            "bloblib verified linked 1 sha256": bad,
            "bloblib verified code bloblib_take8": bad,
            "bloblib packages blobs take_blob.pel": bad,
            "bloblib packages tickets window.peli": bad,
            "bloblib packages firstfit find_run.pel": bad,
            "bloblib failed_obligations stale 1": "return",
            "bloblib failed_obligations premature 0": "main",
            "linux_receivers 0 linked": 3,
        }, self.verify)
        self.data["commands"] = [c for c in self.data["commands"] if c["name"] != "bloblib reject leak"]
        with self.assertRaises(ValueError):
            self.verify()


if __name__ == "__main__":
    unittest.main()
