import copy
import json
from pathlib import Path
import runpy
import unittest

ROOT = Path(__file__).resolve().parents[1]
fixture = runpy.run_path(str(ROOT / "hol/comparison_fixture.py"))
CHECKS = runpy.run_path(str(ROOT / "hol/guidancecheck.py"))
EVIDENCE = ROOT / "hol/fixtures/guidance.json"


def replacements(test, data, changes, validate):
    for path, value in changes.items():
        with test.subTest(path=path):
            field = data
            *keys, last = path.split()
            for key in keys:
                field = field[int(key) if isinstance(field, list) else key]
            index = int(last) if isinstance(field, list) else last
            test.assertNotEqual(field[index], value)
            saved, field[index] = field[index], value
            try:
                with test.assertRaises(ValueError):
                    validate()
            finally:
                field[index] = saved


class Guidance(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report = json.loads(EVIDENCE.read_bytes())

    def check(self, report):
        return CHECKS["release_guidance"](ROOT, report, report["receiver_log"])

    def test_coverage(self):
        r = self.check(self.report)
        self.assertEqual((r["exports"], r["facts"], r["before"], r["after"], r["linked"]), (9, 14, 120, 108, 4))
        self.assertEqual(r["hits"], [34, 71, 31, 34])
        self.assertGreaterEqual(r["translations"], 1000)

    def test_certificate_binding(self):
        data = self.report["guidance"]
        split = data["ranges"]["guidance_split"]
        wrong = "0" * 64
        changes = {
            "policy_sha256": wrong,
            "code guidance_stride": wrong,
            "baseline guidance_select": wrong,
            "ranges guidance_split script": split["script"].replace("255", "256"),
            "ranges guidance_split face": split["face"].replace("258", "259"),
            "ranges guidance_split closed 0": split["closed"][0].replace(" 0 ", " 1 "),
            "ranges guidance_split exports 0": split["exports"][0].replace(" false ", " true "),
            "ranges guidance_split proof": wrong,
            "ranges guidance_narrow": split,
            "ranges guidance_ordered closed": [],
            "ranges guidance_offset script": split["script"],
            "exports guidance_narrow stack_bytes": 96,
            "exports guidance_offset checked_theorems": [],
            "independent": "unchecked: 0",
            "translations": 0,
            "proof_sets py": wrong,
            "functions guidance_ordered proofs main_ranges": wrong,
            "linked 1 platform": "unknown",
            "linked 0 sha256": wrong,
            "builds 2 enabled": 1,
            "builds 1 work guidance_edge reused": [],
            "builds 0 work guidance_edge reused": ["main_body", "main_face", "main_shape", "vocab_digits"],
            "builds 0 work guidance_bucket regenerated": [],
            "builds 3 code guidance_quotient": wrong,
            "edits trace proof": wrong,
            "edits library library": wrong,
            "edits source theory": wrong,
            "edits restore machine": data["edits"]["wider"]["machine"],
            "edits wider": data["edits"]["initial"],
        }
        replacements(self, data, changes, lambda: self.check(self.report))

    def test_code_changes_need_more_than_new_hashes(self):
        for field, key in (("optimized", "code"), ("plain", "baseline")):
            for name in CHECKS["EXPECTED"]:
                with self.subTest(field=field, name=name):
                    value = copy.deepcopy(self.report["guidance"])
                    symbol = "guidance_" + name
                    value[field][symbol] = "00000000" + value[field][symbol]
                    value[key][symbol] = CHECKS["digest"](bytes.fromhex(value[field][symbol]))
                    with self.assertRaises(ValueError):
                        CHECKS["check_code"](value)

    def test_rejections_and_receiver_are_required(self):
        for cmd in self.report["commands"]:
            if "guidance" not in cmd["name"]:
                continue
            with self.subTest(command=cmd["name"]):
                report = copy.deepcopy(self.report)
                report["commands"].remove(cmd)
                with self.assertRaises(ValueError):
                    self.check(report)
        replacements(self, self.report, {"receiver_log": "", "linux": [], "linux_receivers 0 linked": 3},
                     lambda: self.check(self.report))

    def test_library_settings(self):
        library = runpy.run_path(str(ROOT / "hol/library.py"))
        options = library["build_environment"]
        for flag in ("0", "1"):
            self.assertEqual(options(dict(PEL_OPT="guided", PEL_FACTS=flag), False)["PEL_FACTS"], flag)
            self.assertNotIn("PEL_FACTS", options(dict(PEL_OPT="lean", PEL_FACTS=flag), False))
        with self.assertRaises(ValueError):
            options(dict(PEL_OPT="guided", PEL_FACTS="unknown"), False)


class Measurement(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.bench = runpy.run_path(str(ROOT / "benchmarks/guidance/compare.py"))
        cls.base = fixture["directory"](cls)
        cls.system = json.loads(EVIDENCE.read_bytes())["guidance"]
        cls.records = {k: fixture["comparison"](cls.base / k, cls.bench, cls.system, (63, 71), k)
                       for k in cls.bench["NATIVE"]}

    def validate(self, name):
        data = self.records[name]
        require = self.bench["require"]
        require(data["passed"] is True and data["config"] == self.bench["common"]["settings"](False)
                and data["suite"]["native"] == name, "incomplete comparison")
        for lane, key in (("previous", "baseline"), ("pel", "code")):
            require(data["receipts"][lane]["body_sha256"] == self.system[key], "different measured code")
        self.bench["validate"](self.base / name, data)

    def test_complete(self):
        a, b = self.records.values()
        for name in self.records:
            self.validate(name)
        for key in ("harness", "inputs", "config"):
            self.assertEqual(a[key], b[key])
        for key in ("cpu", "cc", "rustc", "tools", "checkers", "cflags", "rustflags"):
            self.assertEqual(a["host"][key], b["host"][key])
        for lane in self.bench["PROVED"]:
            self.assertEqual(a["images"][lane]["functions"], b["images"][lane]["functions"])
        for lane in ("c", "rust"):
            self.assertNotEqual(a["builds"][lane]["first"]["object_sha256"],
                                b["builds"][lane]["first"]["object_sha256"])

    def test_changed_evidence(self):
        wrong = "0"*64
        changes = {
            "inputs files benchmarks/guidance/functions.rs": wrong,
            "inputs policies previous": wrong,
            "inputs sources pel split.pel": wrong,
            "host cflags": [],
            "host checkers check.py": wrong,
            "passed": False,
            "config quick": True,
            "suite native": "ordinary",
            "suite facts previous": "1",
            "suite modes pel": "lean",
            "rounds 0 0 order": [],
            "rounds 0 0 rows pel calibrated": 0,
            "rounds 0 0 rows rust runs 0 0": 1,
            "rounds 0 0 rows previous runs 0 1": 0,
            "rounds 0 0 rows c runs 0 3": "invalid",
            "receipts pel exports guidance_split function_sha256": wrong,
            "receipts previous body_sha256 guidance_edge": wrong,
            "receipts pel linked 0 sha256": wrong,
            "receipts previous exports guidance_ordered checked_theorems": [],
            "receipts pel exports guidance_bucket stack_bytes": 96,
            "builds pel clean 0 status": 1,
            "builds previous unchanged 0 project_proofs reused": 62,
            "builds pel first project_proofs regenerated": 63,
            "origins pel narrow given": ["external"],
            "origins previous select stack": 96,
            "images pel listing_sha256": wrong,
            "crosscheck replay": "",
            "summary overall": {},
        }
        replacements(self, self.records["informed"], changes, lambda: self.validate("informed"))


if __name__ == "__main__":
    unittest.main()
