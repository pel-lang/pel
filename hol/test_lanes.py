import json
from pathlib import Path
import runpy
import unittest

ROOT = Path(__file__).resolve().parents[1]
fixture = runpy.run_path(str(ROOT / "hol/comparison_fixture.py"))
CHECKS = runpy.run_path(str(ROOT / "hol/lanecheck.py"))
EVIDENCE = ROOT / "hol/fixtures/lanes.json"
replacements = runpy.run_path(str(ROOT / "hol/test_guidance.py"))["replacements"]


class Lanes(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report = json.loads(EVIDENCE.read_bytes())

    def check(self):
        return CHECKS["release_lanes"](ROOT, self.report, self.report["receiver_log"])

    def test_complete(self):
        result = self.check()
        self.assertEqual(result["exports"], 4)
        self.assertEqual(result["hits"], [12, 28, 12, 12])
        self.assertEqual(result["rejections"], 10)
        self.assertEqual(result["sizes"], [224, 428])

    def test_stale_claims_or_wrong_bytes(self):
        data = self.report["lanes"]
        wrong = "0"*64
        changes = {
            "sources first_zero.pel": wrong,
            "sources pel.lib.json": wrong,
            "policy_sha256": wrong,
            "code probes_common_prefix": wrong,
            "baseline probes_first_zero": wrong,
            "exports probes_common_prefix stack_bytes": 96,
            "exports probes_first_zero verified": False,
            "functions probes_first_zero proofs main_body": wrong,
            "functions probes_common_prefix proofs main_code": wrong,
            "proof_sets go": wrong,
            "proof_sets py": wrong,
            "independent": "",
            "changes second why": "",
            "changes tail code": data["changes"]["skip"]["code"],
            "builds 0 mode": "scalar",
            "builds 1 work probes_first_zero reused": [],
            "builds 2 work probes_common_prefix regenerated": [],
            "builds 3 code probes_common_prefix": data["baseline"]["probes_common_prefix"],
            "linked 1 sha256": wrong,
        }
        replacements(self, data, changes, self.check)
        for symbol, pattern in (("probes_first_zero", "00a8316e"), ("probes_common_prefix", "008c216e")):
            self.assertIn(pattern, data["after"][symbol])
            replacements(self, data, {"after " + symbol: data["after"][symbol].replace(pattern, "00000000")}, self.check)

    def test_required_rejections_and_linked_replay(self):
        with self.assertRaises(ValueError):
            CHECKS["release_lanes"](ROOT, self.report, "")
        for name in ("lane reject guard", "lane code equality", "lane reject second", "replay lane-probes functions",
                     "lanes switch 1"):
            with self.subTest(command=name):
                new = dict(self.report, commands=[c for c in self.report["commands"] if c["name"] != name])
                with self.assertRaises(ValueError):
                    CHECKS["release_lanes"](ROOT, new, self.report["receiver_log"])

    def test_library_modes_require_guided_optimizer(self):
        options = runpy.run_path(str(ROOT / "hol/library.py"))["build_environment"]
        for mode in CHECKS["SWITCHES"][:3]:
            self.assertEqual(options(dict(PEL_OPT="guided", PEL_FACTS=mode), False)["PEL_FACTS"], mode)
            self.assertNotIn("PEL_FACTS", options(dict(PEL_OPT="lean", PEL_FACTS=mode), False))


class Measurement(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.bench = runpy.run_path(str(ROOT / "benchmarks/lanes/compare.py"))
        cls.base = fixture["directory"](cls)
        cls.system = json.loads(EVIDENCE.read_bytes())["lanes"]
        cls.records = {k: fixture["comparison"](cls.base / k, cls.bench, cls.system, cls.bench["COUNTS"], k)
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
            "inputs files benchmarks/lanes/informed.rs": wrong,
            "inputs policies previous": wrong,
            "inputs sources pel first_zero.pel": wrong,
            "host cflags": [],
            "host checkers check.py": wrong,
            "passed": False,
            "config quick": True,
            "suite native": "ordinary",
            "suite copies common_prefix": [0, 3],
            "suite layouts 0 0": 33,
            "suite facts previous": "1",
            "suite modes pel": "lean",
            "rounds 0 0 order": [],
            "rounds 0 0 rows pel calibrated": 0,
            "rounds 0 0 rows rust runs 0 0": 1,
            "rounds 0 0 rows previous runs 0 1": 0,
            "rounds 0 0 rows c runs 0 3": "invalid",
            "receipts pel exports probes_first_zero function_sha256": wrong,
            "receipts previous body_sha256 probes_common_prefix": wrong,
            "receipts pel linked 0 sha256": wrong,
            "receipts previous exports probes_first_zero checked_theorems": [],
            "receipts pel exports probes_common_prefix stack_bytes": 96,
            "builds pel clean 0 status": 1,
            "builds previous unchanged 0 project_proofs reused": 13,
            "builds pel first project_proofs regenerated": 13,
            "origins pel first_zero given": ["external"],
            "origins previous common_prefix stack": 96,
            "images pel listing_sha256": wrong,
            "crosscheck replay": "",
            "summary overall": {},
        }
        replacements(self, self.records["informed"], changes, lambda: self.validate("informed"))


if __name__ == "__main__":
    unittest.main()
