import copy
import json
from pathlib import Path
import runpy
import unittest

ROOT = Path(__file__).resolve().parents[1]
fixture = runpy.run_path(str(ROOT / "hol/comparison_fixture.py"))
checks = runpy.run_path(str(ROOT / "hol/variantcheck.py"))


class Variants(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report = json.loads((ROOT / "hol/fixtures/variants.json").read_bytes())

    def check(self, report):
        return checks["release_variants"](ROOT, report, report["receiver_log"])

    def test_receiver_belongs_to_phase(self):
        data = copy.deepcopy(self.report)
        guests = data["linux_receivers"]
        own = next(r for r in guests if r["phase"] == "variants" and r["name"] == "variants")
        guests.extend(dict(own, phase=phase) for phase in ("lean", "spans", "mutable"))
        self.check(data)
        guests.append(dict(own))
        with self.assertRaises(ValueError):
            self.check(data)
        guests.pop()
        own["phase"] = "spans"
        with self.assertRaises(ValueError):
            self.check(data)

    def test_coverage(self):
        row = self.check(self.report)
        self.assertEqual((row["exports"], row["layouts"], row["linked"]), (6, 28, 4))
        self.assertEqual(row["rejected"], 28)
        self.assertEqual(row["calls"], 2359296)
        self.assertGreaterEqual(row["translations"], 900)

    def test_discriminator_does_not_move_with_array_index(self):
        model = checks["layout_manifest"]("""
            layout Payload { id: u16be, code: [u8; 17] }
            layout Value align(32) tagged(kind) { small: u8 = 3, wide: [u64; 2] = 5, other: Payload = 1+1 }
            layout packed Wire tagged(tag) { seq: [Value; 2] = 255, typ: u16 = 0 }
        """)
        self.assertEqual(model["schema"], "pel-layout-2")
        payload, value, wire = model["layouts"]
        self.assertEqual(payload["size"], 20)
        self.assertEqual((value["size"], value["align"], value["discriminator"]), (32, 32, "kind"))
        self.assertEqual([(f["offset"], f.get("tag")) for f in value["fields"]], [(0, None), (8, 3), (8, 5), (8, 2)])
        self.assertEqual((wire["size"], wire["align"], wire["discriminator"]), (65, 1, "tag"))
        self.assertEqual((wire["fields"][1]["stride"], wire["fields"][2]["offset"]), (32, 1))
        plain = checks["layout_manifest"]("layout R { data: u8 }")
        self.assertEqual(plain["schema"], "pel-layout-1")
        self.assertNotIn("discriminator", plain["layouts"][0])

    def test_independent_rejection(self):
        for name, (src, _) in checks["INVALID"].items():
            with self.subTest(name=name), self.assertRaises(checks["No"]):
                checks["layout_manifest"](src)

    def test_source_and_policy_agree(self):
        windows = checks["expected_windows"]()
        entries = json.loads((ROOT / "hol/clients/variants.policy").read_bytes())["exports"]
        self.assertEqual(windows, {k: entry["read_window"] for k, entry in entries.items()})
        self.assertEqual(windows["variants_assign"], windows["variants_select"])
        self.assertEqual(windows["variants_set_count"], windows["variants_select"])
        self.assertEqual(windows["variants_status"].count("h (r "), 2)

    def test_evidence_is_bound_to_the_checked_images(self):
        bad = "1"*64
        replacements = {
            "proof_sets go": bad,
            "proof_sets py": bad,
            "translations": 0,
            "layouts library": bad,
            "invalid empty": "",
            "controls early": self.report["variants"]["controls"]["nested"],
            "policy_sha256": bad,
            "functions variants_count proofs main_body": bad,
            "exports variants_status checked_theorems": ["program_machine_code"],
            "exports variants_code verified": False,
            "exports variants_set_count shared_model_proofs": 5000,
            "code variants_select": bad,
            "exports variants_assign function_sha256": bad,
            "c_cases": 256,
            "rust_cases": 256,
        }
        for path, change in replacements.items():
            with self.subTest(path=path):
                record = copy.deepcopy(self.report)
                obj = record["variants"]
                *keys, last = path.split()
                for key in keys:
                    obj = obj[key]
                self.assertNotEqual(obj[last], change)
                obj[last] = change
                with self.assertRaises(ValueError):
                    self.check(record)

    def test_absent_check_is_not_a_rejection(self):
        for tag in ["control " + k for k in checks["CONTROL"]] + ["reject " + k for k in checks["REJECT"]] + list(checks["LOCK"]):
            with self.subTest(tag=tag):
                record = copy.deepcopy(self.report)
                record["commands"] = [c for c in record["commands"] if c["name"] != "variants " + tag]
                with self.assertRaises(ValueError):
                    self.check(record)

    def test_incomplete_receiver(self):
        for key in ("host", "policy", "image", "log", "platform"):
            with self.subTest(key=key):
                record = copy.deepcopy(self.report)
                if key == "host":
                    record["linux"] = ["variants-host"]
                elif key == "policy":
                    record["linux_receivers"][0]["policy_sha256"] = "0"*64
                elif key == "image":
                    record["variants"]["linked"][0]["sha256"] = "2"*64
                elif key == "platform":
                    record["variants"]["linked"][0]["platform"] = "invalid"
                else:
                    record["receiver_log"] = ""
                with self.assertRaises(ValueError):
                    self.check(record)


class Measurement(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.measurement = runpy.run_path(str(ROOT / "benchmarks/variants/compare.py"))
        cls.base = fixture["directory"](cls)
        cls.system = json.loads((ROOT / "hol/fixtures/variants.json").read_bytes())["variants"]
        cls.record = fixture["comparison"](cls.base, cls.measurement, dict.fromkeys(("baseline", "code"), cls.system["code"]), (42, 42))

    def validate(self):
        record = self.record
        require = self.measurement["require"]
        require(record["passed"] is True and record["config"] == self.measurement["common"]["settings"](False),
                "expected a complete variants measurement")
        for lane in ("previous", "pel"):
            require(record["receipts"][lane]["body_sha256"] == self.system["code"]
                    and record["builds"][lane]["first"]["project_proofs"] == dict(regenerated=42, reused=0),
                    "different variant bodies or proof count")
        self.measurement["validate"](self.base, record)

    def test_complete(self):
        self.validate()

    def test_changed_evidence(self):
        wrong = "0"*64
        changes = {
            "inputs files benchmarks/variants/calls.c": wrong,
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
                field = self.record
                *keys, last = path.split()
                for key in keys:
                    field = field[int(key) if isinstance(field, list) else key]
                index = int(last) if isinstance(field, list) else last
                self.assertNotEqual(field[index], value)
                saved, field[index] = field[index], value
                try:
                    with self.assertRaises(ValueError):
                        self.validate()
                finally:
                    field[index] = saved


if __name__ == "__main__":
    unittest.main()
