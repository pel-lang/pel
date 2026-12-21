import json
from pathlib import Path
import runpy
import unittest


ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(str(ROOT / "hol/fifocheck.py"))
replace = runpy.run_path(str(ROOT / "hol/test_guidance.py"))["replacements"]


class RingQueue(unittest.TestCase):
    def verify(self):
        return CHECK["release_fifo"](ROOT, self.data, self.data["receiver_log"])

    def test_queue_contracts_and_receivers(self):
        self.data = json.loads((ROOT / "experiments/devloop/fifo-m113.json").read_bytes())
        report = self.verify()
        self.assertEqual((report["exports"], report["rejections"]), (8, 23))
        bad = "0" * 64
        replace(self, self.data, {
            "fifo verified functions fifo_offer8 proofs ring_offer__pel_u8_body": bad,
            "fifo verified functions fifo_poll64 proofs advance_index_body": bad,
            "fifo verified functions fifo_drain64 proofs contiguous_body": bad,
            "fifo verified functions fifo_drain8 proofs copy_from__pel_u8_body": bad,
            "fifo verified functions fifo_expand64 proofs copy_within__pel_u64_body": bad,
            "fifo verified functions fifo_expand8 proofs main_body": bad,
            "fifo verified linked 1 sha256": bad,
            "fifo verified code fifo_poll8": bad,
            "fifo packages ring ring_front.peli": bad,
            "fifo packages ring ring_offer.pel": bad,
            "fifo failed_obligations count 0": "main",
            "fifo failed_obligations live 1": "return",
            "linux_receivers 0 linked": 3,
        }, self.verify)
        self.data["commands"] = [c for c in self.data["commands"] if c["name"] != "fifo reject exact"]
        with self.assertRaises(ValueError):
            self.verify()


if __name__ == "__main__":
    unittest.main()
