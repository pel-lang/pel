import json
from pathlib import Path
import runpy
import unittest


ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(str(ROOT / "hol/ownedslotscheck.py"))
replace = runpy.run_path(str(ROOT / "hol/test_guidance.py"))["replacements"]


class SlotOwnership(unittest.TestCase):
    def verify(self):
        return CHECK["release_ownedslots"](ROOT, self.data, self.data["receiver_log"])

    def test_owner_and_ledger_are_both_checked(self):
        self.data = json.loads((ROOT / "experiments/devloop/ownedslots-m110.json").read_bytes())
        report = self.verify()
        self.assertEqual((report["exports"], report["rejections"]), (13, 33))
        bad = "0" * 64
        replace(self, self.data, {
            "ownedslots verified functions ownedslots_transfer8 proofs prepare_move__pel_u8_body": bad,
            "ownedslots verified functions ownedslots_transfer64 proofs transfer__pel_u64_facts": bad,
            "ownedslots verified functions ownedslots_move_slot64 proofs reissue_body": bad,
            "ownedslots verified functions ownedslots_close_slot8 proofs expire_body": bad,
            "ownedslots verified linked 1 sha256": bad,
            "ownedslots verified code ownedslots_read_slot8": bad,
            "ownedslots packages tickets ticket.peli": bad,
            "ownedslots packages tickets window.peli": bad,
            "ownedslots packages tickets transfer.pel": bad,
            "linux_receivers 0 linked": 3,
        }, self.verify)
        self.data["commands"] = [c for c in self.data["commands"] if c["name"] != "ownedslots reject active_tag"]
        with self.assertRaises(ValueError):
            self.verify()


if __name__ == "__main__":
    unittest.main()
