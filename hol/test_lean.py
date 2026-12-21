import copy
import json
from pathlib import Path
import runpy
import unittest

ROOT = Path(__file__).resolve().parents[1]
fixture = runpy.run_path(str(ROOT / "hol/comparison_fixture.py"))
CHECK = runpy.run_path(str(ROOT / "hol/leancheck.py"))["release_lean"]


class Leaf(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report = json.loads((ROOT / "hol/fixtures/lean.json").read_bytes())

    def check(self, report):
        return CHECK(ROOT, report, report["receiver_log"])

    def test_coverage(self):
        rows = self.check(self.report)
        self.assertEqual(set(rows), {"nested", "variants"})
        for name, old, new in (("nested", 484, 316), ("variants", 504, 336)):
            row = rows[name]
            self.assertEqual((row["exports"], row["before"], row["after"]), (6, old, new))
            self.assertEqual(row["hits"], [18, 42, 18, 18])

    def test_evidence(self):
        wrong = "0" * 64
        changes = {
            "lean variants before variants_code": wrong,
            "lean variants bodies variants_status": "00" * 68,
            "lean nested code nested_get_id": wrong,
            "lean nested policy_sha256": wrong,
            "lean variants translations": [],
            "lean nested independent": "unchecked: 0",
            "lean nested exports nested_get_kind stack_bytes": 96,
            "lean variants builds 0 mode": "values",
            "lean variants builds 1 work variants_count reused": [],
            "lean variants builds 2 work variants_count regenerated": [],
            "lean variants builds 3 code variants_count": wrong,
            "lean nested builds 2 work nested_get_id bytes": 0,
            "lean nested linked 1 platform": "unknown",
            "lean variants linked 1 sha256": wrong,
            "linux_receivers 0 policy_sha256": wrong,
            "linux_receivers 1 linked": 3,
            "linux": [],
            "receiver_log": "",
        }
        for path, value in changes.items():
            with self.subTest(path=path):
                report = copy.deepcopy(self.report)
                field = report
                *keys, last = path.split()
                for key in keys:
                    field = field[int(key) if isinstance(field, list) else key]
                self.assertNotEqual(field[last], value)
                field[last] = value
                with self.assertRaises(ValueError):
                    self.check(report)

    def test_approvals_and_builds(self):
        for cmd in self.report["commands"]:
            if "lean-" not in cmd["name"]:
                continue
            with self.subTest(command=cmd["name"]):
                report = copy.deepcopy(self.report)
                report["commands"].remove(cmd)
                with self.assertRaises(ValueError):
                    self.check(report)


class Measurement(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.measurement = runpy.run_path(str(ROOT / "benchmarks/leaf/compare.py"))
        cls.base = fixture["directory"](cls)
        cls.system = json.loads((ROOT / "hol/fixtures/lean.json").read_bytes())["lean"]
        cls.records = {k: fixture["comparison"](cls.base / k, cls.measurement, cls.system[k], (42, 42), k)
                       for k in ("nested", "variants")}

    def validate(self, name):
        record = self.records[name]
        require = self.measurement["require"]
        require(record["passed"] is True and record["config"] == self.measurement["common"]["settings"](False)
                and record["suite"]["library"] == name, "expected a complete leaf measurement")
        for lane, key, stack in (("previous", "before", 96), ("pel", "code", 0)):
            require(record["receipts"][lane]["body_sha256"] == self.system[name][key]
                    and record["builds"][lane]["first"]["project_proofs"] == dict(regenerated=42, reused=0)
                    and all(o["stack"] == stack for o in record["origins"][lane].values()),
                    "different library, stack or proof count")
        self.measurement["validate"](self.base / name, record)

    def test_complete(self):
        for name in self.records:
            self.validate(name)

    def test_changed_evidence(self):
        wrong = "0"*64
        changes = {
            "inputs files benchmarks/leaf/compare.py": wrong,
            "inputs policies previous": wrong,
            "inputs sources pel storage.peli": wrong,
            "host checkers check.py": wrong,
            "host rustflags": [],
            "passed": False,
            "config rounds": 1,
            "config quick": True,
            "suite modes previous": "bulk",
            "rounds 0 0 order": [],
            "rounds 0 0 rows pel calibrated": 0,
            "rounds 0 0 rows rust runs 0 0": 1,
            "rounds 0 0 rows previous runs 0 1": 0,
            "rounds 0 0 rows c runs 0 3": "invalid",
            "receipts pel exports variants_count function_sha256": wrong,
            "receipts previous body_sha256 variants_status": wrong,
            "receipts pel linked 0 sha256": wrong,
            "receipts previous exports variants_assign checked_theorems": [],
            "receipts pel exports variants_select stack_bytes": 96,
            "builds pel clean 0 status": 1,
            "builds previous unchanged 0 project_proofs reused": 41,
            "builds pel first project_proofs regenerated": 43,
            "origins pel count given": ["external"],
            "origins previous select stack": 0,
            "images pel listing_sha256": wrong,
            "crosscheck replay": "",
            "summary overall": {},
        }
        for path, value in changes.items():
            with self.subTest(path=path):
                field = self.records["variants"]
                *keys, last = path.split()
                for key in keys:
                    field = field[int(key) if isinstance(field, list) else key]
                index = int(last) if isinstance(field, list) else last
                self.assertNotEqual(field[index], value)
                saved, field[index] = field[index], value
                try:
                    with self.assertRaises(ValueError):
                        self.validate("variants")
                finally:
                    field[index] = saved


if __name__ == "__main__":
    unittest.main()
