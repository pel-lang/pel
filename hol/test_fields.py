import copy
import json
from pathlib import Path
import runpy
import unittest


ROOT = Path(__file__).resolve().parents[1]
check = runpy.run_path(str(ROOT / "hol/fieldcheck.py"))
source = runpy.run_path(str(ROOT / "hol/roundtrip.py"))


class OwnerFields(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report = json.loads((ROOT / "experiments/devloop/field-checks.json").read_bytes())

    def verify(self, data):
        return check["checked_fields"](ROOT, data, data["commands"])

    def test_sources(self):
        program = (ROOT / "examples/owner_fields/history_append.pel").read_text()
        f = source["read_source"]([program])[0]["history_append"]
        self.assertEqual(f["params"], [("pel__record_4_0_7_History_u_3_cut_w_4_text", "& mut [ u64 ]"),
                                       ("pel__field_1_0_text", "& mut [ u64 ]"), ("src", "& [ u64 ]")])
        self.assertEqual(len(f["requires"]), 3)
        self.assertEqual(len(f["ensures"]), 9)
        entry = source["read_source"]([program.replace("cut: u64, text: own [u64]", "text: own [u64], cut: u64")])[0]["history_append"]
        self.assertNotEqual(f["params"], entry["params"])
        self.assertNotEqual(f["requires"], entry["requires"])
        self.assertNotEqual(f["ensures"], entry["ensures"])

    def test_coverage(self):
        data = self.verify(self.report)
        self.assertGreaterEqual(data["rejected"], 30)
        self.assertEqual(data["linked"], 4)

    def test_tampered_receipts(self):
        wrong = "0" * 64
        cases = {
            "exports fields_line_push checked_theorems": ["program_machine_code"],
            "exports fields_exchange verified": False,
            "exports fields_exchange function_sha256": wrong,
            "exports fields_exchange policy_sha256": wrong,
            "functions fields_exchange proofs main_face": wrong,
            "functions fields_exchange bodies main_body": 1,
            "functions fields_history_push bytes": 4,
            "proof_sets py": wrong,
            "code fields_line_clear": wrong,
            "invalid": {},
            "images rejected write_capacity": wrong,
            "images rejected skip_length": wrong,
            "rejections position sha256": wrong,
            "independent": self.report["independent"].replace("unchecked: 0", "unchecked: 1"),
            "linked": [],
            "commands": [],
        }
        for path, value in cases.items():
            with self.subTest(path=path):
                data = copy.deepcopy(self.report)
                item = data
                *keys, last = path.split()
                for key in keys:
                    item = item[key]
                item[last] = value
                with self.assertRaises(ValueError):
                    self.verify(data)


measurement = runpy.run_path(str(ROOT / "benchmarks/fields/compare.py"))
OUTPUT = ROOT / "experiments/runtime/fields-m105"


class RecordCosts(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.record = json.loads((OUTPUT / "result.json").read_bytes())

    def validate(self):
        measurement["require"](self.record["passed"] is True and self.record["config"] == measurement["M104"]["settings"](False),
                               "expected the full record measurement")
        measurement["validate"](OUTPUT, self.record)

    def test_complete_measurement(self):
        self.validate()

    def test_measurement_rejects_changes(self):
        forged = "0" * 64
        mutations = {
            "inputs files benchmarks/fields/calls.c": forged,
            "inputs policies pel": forged,
            "inputs sources previous line_extend.pel": forged,
            "host checkers check.py": forged,
            "host cflags": [],
            "passed": False,
            "config quick": True,
            "config rounds": 1,
            "rounds 0 0 order": [],
            "rounds 0 0 rows pel calibrated": 0,
            "rounds 0 0 rows c runs 0 1": 0,
            "rounds 0 0 rows previous runs 0 2": -1,
            "rounds 0 0 rows rust runs 0 3": "wrong",
            "rounds 0 0 rows c wall_ns": 1,
            "builds pel clean 0 status": 1,
            "builds pel edit 0 cost peak_mib": 0,
            "builds previous edit 0 code fields_line_extend": self.record["origins"]["previous"]["line_extend"]["code"],
            "builds pel edit 0 proofs fields_history_extend reused": ["main_face", "main_shape"],
            "builds pel edit 0 proofs fields_line_extend regenerated": [],
            "images previous listing_sha256": forged,
            "receipts pel exports fields_line_extend checked_theorems": ["program_machine_code", "program_sized", "pel_main_unique"],
            "receipts pel exports fields_history_extend policy_sha256": forged,
            "receipts pel linked 0 sha256": forged,
            "origins previous line_extend bodies main_body": 0,
            "origins pel history_extend code": forged,
            "origins pel line_extend stack": 0,
            "crosscheck replay": "",
            "callers pel line_extend entry_bytes": 4,
            "receipts pel abi": "arm64-registers-1",
            "receipts previous abi": "arm64-records-1",
            "callers pel history_extend callee_sha256": forged,
            "callers previous line_extend caller_instructions": 44,
            "summary overall": {},
        }
        for path, value in mutations.items():
            with self.subTest(path=path):
                *parts, key = [int(k) if k.isdigit() else k for k in path.split()]
                field = self.record
                for part in parts:
                    field = field[part]
                original = field[key]
                try:
                    field[key] = value
                    with self.assertRaises((ValueError, SystemExit)):
                        self.validate()
                finally:
                    field[key] = original

if __name__ == "__main__":
    unittest.main()
