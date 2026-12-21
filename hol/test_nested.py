import copy
import json
from pathlib import Path
import runpy
import unittest

ROOT = Path(__file__).resolve().parents[1]
fixture = runpy.run_path(str(ROOT / "hol/comparison_fixture.py"))
check = runpy.run_path(str(ROOT / "hol/nestedcheck.py"))


class Nested(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report = json.loads((ROOT / "hol/fixtures/nested.json").read_bytes())

    def verify(self, data):
        return check["release_nested"](ROOT, data, data["receiver_log"])

    def test_receiver_belongs_to_phase(self):
        data = copy.deepcopy(self.report)
        guests = data["linux_receivers"]
        own = next(r for r in guests if r["phase"] == "nested" and r["name"] == "nested")
        guests.extend(dict(own, phase=phase) for phase in ("lean", "spans", "mutable"))
        self.verify(data)
        guests.append(dict(own))
        with self.assertRaises(ValueError):
            self.verify(data)
        guests.pop()
        own["phase"] = "spans"
        with self.assertRaises(ValueError):
            self.verify(data)

    def test_coverage(self):
        row = self.verify(self.report)
        self.assertEqual(row["layouts"], 19)
        self.assertEqual(row["exports"], 6)
        self.assertEqual(row["linked"], 8)
        self.assertEqual(row["calls"], 786432)
        self.assertLess(row["optimized_bytes"], row["bytes"])
        self.assertEqual(row["reuse"], [26, 42, 26, 26])
        self.assertGreaterEqual(row["rejected"], 28)
        self.assertGreaterEqual(row["translations"], 900)

    def test_packed_container_keeps_inner_padding(self):
        manifest = check["layout_manifest"]("""
            layout Leaf align(16) { label: u8, values: [u32be; 2] }
            layout packed Row { lead: u8, items: [Leaf; 257] }
            layout Tree { count: u64, rows: [Row; 3], tag: u32 }
        """)
        leaf, row, tree = manifest["layouts"]
        self.assertEqual((leaf["size"], leaf["align"], leaf["fields"][1]["offset"]), (16, 16, 4))
        self.assertEqual((row["size"], row["align"], row["fields"][1]["offset"]), (4113, 1, 1))
        self.assertEqual((tree["size"], tree["align"], tree["fields"][2]["offset"]), (12352, 8, 12348))
        self.assertEqual(tree["fields"][1]["stride"], 4113)
        self.assertEqual(tree["fields"][1]["order"], "layout")
        self.assertEqual(leaf["fields"][1]["order"], "big")

    def test_independent_rejection(self):
        for name, (program, _) in check["INVALID"].items():
            with self.subTest(name=name), self.assertRaises(check["No"]):
                check["layout_manifest"](program)

    def test_reject_incomplete_measurements(self):
        changes = {
            "layouts library": "1"*64,
            "invalid alignment": "",
            "proof_sets go": "1"*64,
            "proof_sets py": "1"*64,
            "functions nested_set_id proofs main_body": "2"*64,
            "exports nested_set_id checked_theorems": ["program_machine_code"],
            "exports nested_get_value function_sha256": "3"*64,
            "exports nested_get_kind verified": False,
            "exports nested_get_kind stack_bytes": 4096,
            "exports nested_set_value shared_model_proofs": 10000,
            "controls padding": self.report["nested"]["controls"]["neighbor"],
            "controls base_raw": "0"*64,
            "translations": 0,
            "rust_cases": 0,
            "values proof_sets go": "1"*64,
            "values functions nested_get_id proofs main_code": "0"*64,
            "values exports nested_get_value checked_theorems": ["program_machine_code"],
            "values code nested_get_id": self.report["nested"]["code"]["nested_get_id"],
        }
        for path, value in changes.items():
            with self.subTest(path=path):
                data = copy.deepcopy(self.report)
                item = data["nested"]
                *parents, key = path.split()
                for k in parents:
                    item = item[k]
                self.assertNotEqual(item[key], value)
                item[key] = value
                with self.assertRaises(ValueError):
                    self.verify(data)

    def test_mode_changes_invalidate_only_changed_proofs(self):
        for kind in ("code", "hit", "miss", "mode", "missing", "repeat", "hybrid"):
            with self.subTest(kind=kind):
                data = copy.deepcopy(self.report)
                rows = data["nested"]["modes"]
                if kind == "code":
                    rows[2]["code"] = rows[1]["code"]
                elif kind == "hit":
                    rows[0]["work"]["nested_get_value"]["reused"].append("main_body")
                elif kind == "miss":
                    rows[1]["work"]["nested_get_value"]["regenerated"].append("main_code")
                elif kind == "mode":
                    rows[0]["mode"] = "registers"
                elif kind == "missing":
                    rows.pop()
                elif kind == "repeat":
                    rows.append(rows[1])
                else:
                    data["nested"]["values"]["linked"] = data["nested"]["linked"]
                with self.assertRaises(ValueError):
                    self.verify(data)

    def test_command_evidence(self):
        for role in ("control outer_raw", "reject inner_raw", "reject short_raw", "layout lock", "stale receipt",
                     "old pack", "old archive", "values 0", "registers 2", "moved field", "locked field", "approve", "layout library", "invalid overflow"):
            with self.subTest(role=role):
                data = copy.deepcopy(self.report)
                data["commands"] = [c for c in data["commands"] if c["name"] != "nested " + role]
                with self.assertRaises(ValueError):
                    self.verify(data)

    def test_mixed_kits_must_identify_the_affected_archive(self):
        for role, wrong_target in (("old pack", "linux"), ("old archive", "macos")):
            with self.subTest(role=role):
                data = copy.deepcopy(self.report)
                command = next(c for c in data["commands"] if c["name"] == "nested " + role)
                command["rejection"] = f"library artifact differs: {wrong_target}-arm64/libnested.a"
                with self.assertRaisesRegex(ValueError, "incomplete nested controls"):
                    self.verify(data)

    def test_independent_receiver_evidence(self):
        for mutation in ("receiver", "hash", "image", "log", "host"):
            with self.subTest(mutation=mutation):
                data = copy.deepcopy(self.report)
                if mutation == "receiver":
                    data["linux_receivers"] = []
                elif mutation == "hash":
                    data["linux_receivers"][0]["policy_sha256"] = "1"*64
                elif mutation == "image":
                    data["nested"]["linked"][1]["sha256"] = "2"*64
                elif mutation == "log":
                    data["receiver_log"] = ""
                else:
                    data["linux"] = ["nested-host"]
                with self.assertRaises(ValueError):
                    self.verify(data)


class Measurement(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.measurement = runpy.run_path(str(ROOT / "benchmarks/nested/compare.py"))
        cls.base = fixture["directory"](cls)
        cls.system = json.loads((ROOT / "hol/fixtures/nested.json").read_bytes())["nested"]
        bodies = cls.system["values"]["code"]
        cls.records = {name: fixture["comparison"](cls.base / name, cls.measurement,
                       dict(baseline=cls.system["code"] if name == "values" else bodies, code=bodies),
                       (42, 42), name) for name in ("values", "windows")}

    def validate(self, name):
        record = self.records[name]
        require = self.measurement["require"]
        require(record["passed"] is True and record["suite"]["comparison"] == name
                and record["config"] == self.measurement["common"]["settings"](False),
                "expected a complete nested measurement")
        for lane in ("previous", "pel"):
            reference = self.system if name == "values" and lane == "previous" else self.system["values"]
            require(record["receipts"][lane]["body_sha256"] == reference["code"]
                    and record["builds"][lane]["first"]["project_proofs"] == dict(regenerated=42, reused=0),
                    "different nested bodies or proof count")
        self.measurement["validate"](self.base / name, record)

    def test_complete(self):
        for name in self.records:
            with self.subTest(comparison=name):
                self.validate(name)

    def test_changed_evidence(self):
        wrong = "0"*64
        changes = {
            "inputs files benchmarks/nested/calls.c": wrong,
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
            "receipts pel exports nested_get_value function_sha256": wrong,
            "receipts previous body_sha256 nested_get_id": wrong,
            "receipts pel linked 0 sha256": wrong,
            "receipts previous exports nested_set_id checked_theorems": [],
            "builds pel clean 0 status": 1,
            "builds previous unchanged 0 project_proofs reused": 41,
            "builds pel first project_proofs regenerated": 43,
            "origins pel get_value given": ["external"],
            "origins previous set_kind stack": 0,
            "images pel listing_sha256": wrong,
            "crosscheck replay": "",
            "summary overall": {},
        }
        for name, record in self.records.items():
            for path, value in changes.items():
                with self.subTest(comparison=name, path=path):
                    field = record
                    *keys, last = path.split()
                    for key in keys:
                        field = field[int(key) if isinstance(field, list) else key]
                    index = int(last) if isinstance(field, list) else last
                    self.assertNotEqual(field[index], value)
                    saved, field[index] = field[index], value
                    try:
                        with self.assertRaises(ValueError):
                            self.validate(name)
                    finally:
                        field[index] = saved


if __name__ == "__main__":
    unittest.main()
