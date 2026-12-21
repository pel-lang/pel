import json
from pathlib import Path
import runpy
import unittest

ROOT = Path(__file__).resolve().parents[1]
fixture = runpy.run_path(str(ROOT / "hol/comparison_fixture.py"))
CHECKS = runpy.run_path(str(ROOT / "hol/mutablecheck.py"))
replace = runpy.run_path(str(ROOT / "hol/test_guidance.py"))["replacements"]
EVIDENCE = ROOT / "hol/fixtures/mutable.json"


class Mutable(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report = json.loads(EVIDENCE.read_bytes())

    def check(self):
        return CHECKS["release_mutable"](ROOT, self.report, self.report["receiver_log"])

    def test_coverage(self):
        results = self.check()
        self.assertEqual(set(results), {"nested", "records"})
        for name, count, after, hits in (("nested", 2, 192, [35, 48, 33, 35]), ("records", 3, 108, [33, 48, 33, 33])):
            r = results[name]
            self.assertEqual((r["merged"], r["exports"], r["before"], r["after"], r["hits"]),
                             (count, 6, 236, after, hits))

    def test_permission_and_registers(self):
        records = self.report["mutable"]["records"]
        cert = records["bounds"]["records_write_stamp"]
        line = next(s for s in cert["script"].splitlines() if s.startswith("theorem "))
        label, statement = line.removeprefix("theorem ").split(": ", 1)
        for claim in (statement.replace("r 0", "r 1"), statement.replace("r 1", "r 2"),
                      statement.replace(" + i)", " + i + 1)"), statement.replace("i <", "i <=")):
            self.assertNotEqual(statement, claim)
            key = CHECKS["digest"]((cert["face"] + "\n" + claim).encode())
            new = label[:-64] + key
            forged = dict(cert, script=cert["script"].replace(label, new).replace(statement, claim),
                          closed=[v.replace(label, new) for v in cert["closed"]],
                          exports=[v.replace(label, new) for v in cert["exports"]])
            with self.assertRaises(ValueError):
                CHECKS["check_permission"](forged, cert["proof"], records["original"]["write_stamp"])

    def test_input_and_execution(self):
        bad = "a" * 64
        replace(self, self.report["mutable"], {
            "nested policy_sha256": bad,
            "nested sources storage.peli": bad,
            "records baseline records_write_stamp": bad,
            "records after records_write_count": "",
            "nested bounds nested_set_kind closed 0": "lemma bad 1 7",
            "nested bounds nested_set_id exports 0": "fact wrong true 1",
            "records bounds records_write_sample face": "wrong",
            "records builds 0 work records_write_stamp regenerated": [],
            "nested builds 1 work nested_set_id reused": [],
            "records builds 2 mode": "memory",
            "nested builds 3 code nested_get_value": bad,
            "records linked 0 sha256": "0"*64,
            "nested independent": "",
        }, self.check)

    def test_rejections_and_receiver(self):
        with self.assertRaises(ValueError):
            CHECKS["release_mutable"](ROOT, self.report, "")
        for label in ("write false length", "write false offset", "build mutable-nested",
                      "mutable-records switch 1", "replay mutable-nested functions"):
            commands = self.report["commands"]
            changed = dict(self.report, commands=[c for c in commands if c["name"] != label])
            with self.assertRaises(ValueError):
                CHECKS["release_mutable"](ROOT, changed, self.report["receiver_log"])


class Measurement(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.bench = runpy.run_path(str(ROOT / "benchmarks/mutable/compare.py"))
        cls.base = fixture["directory"](cls)
        cls.system = json.loads(EVIDENCE.read_bytes())["mutable"]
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
            "suite facts previous": "memory",
            "inputs policies pel": wrong,
            "inputs sources pel write_stamp.pel": wrong,
            "receipts previous body_sha256 records_write_stamp": wrong,
            "receipts pel exports records_write_sample checked_theorems": [],
            "builds previous unchanged 0 project_proofs reused": 48,
            "builds pel first project_proofs regenerated": 42,
            "origins pel write_count given": ["external"],
            "images pel listing_sha256": wrong,
            "crosscheck replay": "",
            "summary overall": {},
        }, lambda: self.validate("records"))


if __name__ == "__main__":
    unittest.main()
