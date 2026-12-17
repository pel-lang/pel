import json
from pathlib import Path
import runpy
import unittest

ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(str(ROOT / "hol/slotcheck.py"))
EVIDENCE = ROOT / "experiments/devloop/slots-m109.json"
replacements = runpy.run_path(str(ROOT / "hol/test_guidance.py"))["replacements"]
WRONG = "f" * 64


class Instances(unittest.TestCase):
    def test_type_name_encoding(self):
        instance = CHECK["instance"]
        self.assertEqual(instance("key", "Item_Row"), "slot_key__pel_l4974656d5f526f77")
        self.assertEqual(instance("get", "u16"), "slot_get__pel_u16")
        self.assertNotEqual(instance("key", "Wire"), instance("key", "wire"))

    def test_layout_evidence(self):
        spec = CHECK["spec"](ROOT)
        self.assertEqual(len(spec["functions"]), 14)
        self.assertEqual({k["size"] for k in spec["functions"].values()}, {2, 4, 5, 16})
        self.assertEqual({k["align"] for k in spec["functions"].values()}, {1, 2, 4, 8})
        self.assertEqual(len(CHECK["invalid"](ROOT)), 11)


class Verification(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report = json.loads(EVIDENCE.read_bytes())

    def validate(self):
        return CHECK["release_slots"](ROOT, self.report, self.report["receiver_log"])

    def test_complete(self):
        result = self.validate()
        self.assertEqual(result["rejections"], 12)
        self.assertEqual(sum(lib["invocations"] for lib in result["libraries"].values()), 458752)

    def test_wrong_programs(self):
        replacements(self, self.report["slots"], {
            "spec layouts 0 fields 1 offset": 8,
            "spec layouts 1 fields 1 order": "little",
            "spec functions rows_push16 size": 4,
            "spec functions entries_getitem align": 1,
            "spec functions entries_getitem bodies": [],
            "spec sources examples/slots/slot_get.pel": WRONG,
            "libraries rows exports rows_set32 verified": False,
            "libraries entries proof_sets go": WRONG,
            "libraries entries functions entries_keywire proofs main_body": WRONG,
            "libraries entries functions entries_keyitem bodies": {},
            "libraries rows linked 3 sha256": WRONG,
            "libraries rows translations": 0,
            "rejected": {},
        }, self.validate)

    def test_stale_and_unrelated_proofs(self):
        replacements(self, self.report["slots"]["edit"], {
            "restored inventory entries_keyitem proofs main_code": WRONG,
            "changed code entries_keywire": WRONG,
            "restored work entries_keyitem regenerated": [],
            "changed work entries_setitem bytes": 0,
            "policy exports entries_getwire stack_bytes": 0,
        }, self.validate)

    def test_missing_receiver(self):
        replacements(self, self.report, {
            "receiver_log": "",
            "linux": [],
            "linux_receivers": [],
            "commands": [],
        }, self.validate)


if __name__ == "__main__":
    unittest.main()
