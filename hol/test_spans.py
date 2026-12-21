import json
from pathlib import Path
import runpy
import unittest

ROOT = Path(__file__).resolve().parents[1]
fixture = runpy.run_path(str(ROOT / "hol/comparison_fixture.py"))
CHECKS = runpy.run_path(str(ROOT / "hol/windowcheck.py"))
replace = runpy.run_path(str(ROOT / "hol/test_guidance.py"))["replacements"]
EVIDENCE = ROOT / "hol/fixtures/spans.json"


class Spans(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report = json.loads(EVIDENCE.read_bytes())

    def check(self):
        return CHECKS["release_spans"](ROOT, self.report, self.report["receiver_log"])

    def test_coverage(self):
        results = self.check()
        self.assertEqual(set(results), {"nested", "records"})
        for name, count, before, hits in (("nested", 2, 296, [26, 48, 18, 26]), ("records", 3, 408, [26, 47, 22, 26])):
            r = results[name]
            self.assertEqual((r["loads"], r["exports"], r["before"], r["after"], r["hits"]),
                             (count, 6, before, 236, hits))

    def test_width_and_address(self):
        records = self.report["spans"]["records"]
        name = "records_read_stamp"
        cert = records["bounds"][name]
        line = next(s for s in cert["script"].splitlines() if s.startswith("theorem "))
        label, statement = line.removeprefix("theorem ").split(": ", 1)
        digest = CHECKS["digest"]
        for claim in (statement.replace("j < 8", "j < 9"), statement.replace("r 2 + 8", "r 2 + 7"),
                      statement.replace("pel_main_requires", "pel_main_ensures")):
            self.assertNotEqual(statement, claim)
            key = digest((cert["face"] + "\n" + claim).encode())
            new = label[:-64] + key
            forged = dict(cert, script=cert["script"].replace(label, new).replace(statement, claim),
                          closed=[v.replace(label, new) for v in cert["closed"]],
                          exports=[v.replace(label, new) for v in cert["exports"]])
            window = json.loads((ROOT / "hol/clients/records-window.policy").read_bytes())["exports"][name]["read_window"]
            with self.assertRaises(ValueError):
                CHECKS["check_certificate"](forged, cert["proof"], 8, window)

    def test_input_and_execution(self):
        bad = "a" * 64
        replace(self, self.report["spans"], {
            "nested policy_sha256": bad,
            "nested sources storage.peli": bad,
            "records baseline records_read_stamp": bad,
            "records before records_read_count": "a0",
            "records after records_write_stamp": "10",
            "nested exports nested_get_id stack_bytes": 96,
            "nested proof_sets go": bad,
            "records bounds records_read_stamp proof": bad,
            "records bounds records_read_stamp closed 0": "lemma wrong 1 7",
            "nested bounds nested_get_id exports 0": "fact wrong true 1",
            "records bounds records_read_sample face": "wrong",
            "records builds 0 work records_read_stamp regenerated": [],
            "nested builds 1 work nested_get_id reused": [],
            "records builds 2 enabled": 1,
            "nested builds 3 code nested_get_value": bad,
            "edits restored linked": bad,
            "edits first code": "",
            "edits wider manifest": bad,
            "edits wider facts face": "wrong",
            "records linked 0 sha256": "0"*64,
            "nested independent": "",
        }, self.check)

    def test_rejections_and_receiver(self):
        with self.assertRaises(ValueError):
            CHECKS["release_spans"](ROOT, self.report, "")
        for label in ("interval false lemma", "interval shifted", "interval narrow", "interval report shifted",
                      "interval variant sibling", "interval variant early", "interval variant padding",
                      "interval restored", "replay span-nested functions"):
            with self.subTest(label=label):
                new = dict(self.report, commands=[c for c in self.report["commands"] if c["name"] != label])
                with self.assertRaises(ValueError):
                    CHECKS["release_spans"](ROOT, new, self.report["receiver_log"])


class Measurement(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.bench = runpy.run_path(str(ROOT / "benchmarks/spans/compare.py"))
        cls.base = fixture["directory"](cls)
        cls.system = json.loads(EVIDENCE.read_bytes())["spans"]
        cls.records = {k: fixture["comparison"](cls.base / k, cls.bench, cls.system[k], cls.bench["COUNTS"][k], k)
                       for k in cls.bench["LIBRARIES"]}

    def validate(self, name):
        data = self.records[name]
        require = self.bench["require"]
        require(data["passed"] is True and data["config"] == self.bench["common"]["settings"](False)
                and data["suite"]["library"] == name, "incomplete comparison")
        for lane, key in (("previous", "baseline"), ("pel", "code")):
            require(data["receipts"][lane]["body_sha256"] == self.system[name][key], "different measured code")
        self.bench["validate"](self.base / name, data)

    def test_complete(self):
        for name in self.records:
            self.validate(name)

    def test_changed_evidence(self):
        wrong = "1" * 64
        replace(self, self.records["records"], {
            "passed": False,
            "suite facts previous": "1",
            "inputs policies pel": wrong,
            "inputs sources pel read_stamp.pel": wrong,
            "receipts previous body_sha256 records_read_stamp": wrong,
            "receipts pel exports records_read_sample checked_theorems": [],
            "builds previous unchanged 0 project_proofs reused": 48,
            "builds pel first project_proofs regenerated": 42,
            "origins pel read_count given": ["external"],
            "images pel listing_sha256": wrong,
            "crosscheck replay": "",
            "summary overall": {},
        }, lambda: self.validate("records"))


if __name__ == "__main__":
    unittest.main()
