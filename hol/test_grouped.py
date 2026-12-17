import json
from pathlib import Path
import runpy
import unittest

ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(str(ROOT / "hol/groupcheck.py"))
RECORDS = ROOT / "experiments/devloop"
replacements = runpy.run_path(str(ROOT / "hol/test_guidance.py"))["replacements"]
BAD = "a" * 64


class Grouped(unittest.TestCase):
    def setUp(self):
        self.data = json.loads((RECORDS / "grouped-m109.json").read_bytes())

    def validate(self):
        return CHECK["release_grouped"](ROOT, self.data, self.data["receiver_log"])

    def test_coverage(self):
        summary = self.validate()
        self.assertEqual(summary["packed"]["bytes"], [484, 136])
        self.assertEqual(summary["packed"]["hits"], [26, 56, 24])
        self.assertEqual(summary["entries"]["bytes"], [388, 296])
        self.assertEqual(summary["entries"]["hits"], [148, 156, 148])
        self.assertEqual(sum("rejection" in c for c in self.data["commands"]), 7)
        transfer = json.loads((RECORDS / "transfers-m109.json").read_bytes())["transfers"]["entries"]
        control = self.data["grouped"]["entries"]["control"]
        for symbol, previous in transfer["switches"][0]["inventory"].items():
            self.assertEqual(previous, {key: control[symbol][key] for key in previous})

    def test_bounds_and_byte_order(self):
        for symbol, key, wrong in (
            ("packed_little64", "loads", [4, 4]),
            ("packed_network32", "reversals", 0),
            ("packed_gapped", "loads", [2]),
            ("packed_split", "rules", ["loadsteps"]),
            ("entries_keyitem", "loads", [8]),
            ("entries_keywire", "rules", ["loadsteps"]),
        ):
            with self.subTest(symbol=symbol):
                rows = self.data["grouped"][symbol.split("_")[0]]["switches"]
                a, b = (row["inventory"][symbol] for row in rows[:2])
                saved = a[key]
                self.assertNotEqual(saved, wrong)
                try:
                    a[key] = b[key] = wrong
                    with self.assertRaises(ValueError):
                        self.validate()
                finally:
                    a[key] = b[key] = saved

    def test_invalidation(self):
        replacements(self, self.data["grouped"], {
            "packed switches 0 work packed_little32 regenerated": ["program"],
            "packed switches 1 work packed_leading16 reused": [],
            "packed switches 2 work packed_gapped regenerated": [],
            "packed switches 0 inventory packed_split bytes": 8,
            "entries switches 0 work entries_keyitem regenerated": ["program"],
            "entries switches 1 mode": "transfer",
            "entries switches 2 inventory entries_keywire code": BAD,
            "entries switches 0 work entries_pushwire reused": [],
        }, self.validate)

    def test_proofs_and_clients(self):
        replacements(self, self.data, {
            "grouped entries verified proof_sets go": BAD,
            "grouped packed verified proof_sets py": BAD,
            "grouped entries verified functions entries_keywire proofs slot_key__pel_l57697265_body": BAD,
            "grouped entries verified functions entries_keyitem proofs main_body": BAD,
            "grouped packed verified functions packed_leading16 proofs program": BAD,
            "grouped packed verified exports packed_network32 verified": False,
            "grouped packed verified translations": 0,
            "linux_receivers 0 phase": "packed",
            "linux_receivers 1 policy_sha256": BAD,
            "receiver_log": "",
        }, self.validate)

    def test_required_rejections(self):
        for command in self.data["commands"]:
            if "rejection" in command:
                original = command["rejection"]
                try:
                    command["rejection"] = "a different failure"
                    with self.assertRaises(ValueError):
                        self.validate()
                finally:
                    command["rejection"] = original


if __name__ == "__main__":
    unittest.main()
