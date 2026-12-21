import json
from pathlib import Path
import runpy
import unittest

ROOT = Path(__file__).resolve().parents[1]
fixture = runpy.run_path(str(ROOT / "hol/comparison_fixture.py"))
CHECKS = runpy.run_path(str(ROOT / "hol/returncheck.py"))
EVIDENCE = ROOT / "hol/fixtures/returns.json"
replacements = runpy.run_path(str(ROOT / "hol/test_guidance.py"))["replacements"]
BAD = "0" * 64


class Results(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report = json.loads(EVIDENCE.read_bytes())

    def check(self):
        return CHECKS["release_returns"](ROOT, self.report, self.report["receiver_log"])

    def test_complete(self):
        summary = self.check()
        self.assertEqual(summary["reusable"], 2)
        self.assertEqual(summary["links"], 2)
        self.assertEqual(summary["rejections"], 12)

    def test_different_result_facts(self):
        replacements(self, self.report["returns"], {
            "proof_sets py": BAD,
            "facts narrow reduce script": "",
            "facts pair reduce uses": ["reduce_body"],
            "facts pair reduce closed": [],
            "facts pair narrow face": "",
            "facts pair narrow hashes .holproof": BAD,
            "facts bucket reduce exports": [],
            "plain returns_reduce": "00",
            "optimized returns_bucket": "00",
            "builds 1 mode": "1",
            "builds 2 code returns_narrow": BAD,
            "builds 3 work returns_pair regenerated": [],
        }, self.check)

    def test_object_substitution(self):
        replacements(self, self.report["returns"]["detached"], {
            "units restored inputs": BAD,
            "units main imports code": [],
            "units narrow results reduce_result uses": ["narrow_body"],
            "units narrow faces reduce_face": BAD,
            "units weak code": BAD,
            "units base size": 0,
            "units first interfaces reduce.peli": BAD,
            "links first units narrow code": BAD,
            "links second units reduce proof": BAD,
            "rejected circular": "unchecked",
        }, self.check)

    def test_replay_with_an_independent_equation_client(self):
        entries = list(self.report["linux_receivers"])
        item = next(v for v in entries if v["name"] == "returns" and v["phase"] == "returns")
        try:
            self.report["linux_receivers"] = entries + [dict(item, phase="equations")]
            self.check()
            self.report["linux_receivers"].append(item)
            with self.assertRaises(ValueError):
                self.check()
            self.report["linux_receivers"] = [dict(v, phase="equations") if v == item else v for v in entries]
            with self.assertRaises(ValueError):
                self.check()
        finally:
            self.report["linux_receivers"] = entries

    def test_host_and_receiver(self):
        replacements(self, self.report, {
            "receiver_log": "",
            "returns linked 0 sha256": BAD,
            "returns detached rejected": {},
            "linux": [],
            "linux_receivers": [],
            "commands": [],
        }, self.check)


class Comparison(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.suite = runpy.run_path(str(ROOT / "benchmarks/returns/compare.py"))
        cls.out = fixture["directory"](cls)
        cls.report = json.loads(EVIDENCE.read_bytes())["returns"]
        cls.data = fixture["comparison"](cls.out, cls.suite, cls.report, (48, 52))

    def validate(self):
        require = self.suite["require"]
        require(self.data["passed"] is True and self.data["config"] == self.suite["common"]["settings"](False),
                "incomplete return comparison")
        for mode, field in (("previous", "baseline"), ("pel", "code")):
            require(self.data["receipts"][mode]["body_sha256"] == self.report[field], "different machine code")
        self.suite["validate"](self.out, self.data)

    def test_measured_code(self):
        self.validate()

    def test_measurement_inputs(self):
        replacements(self, self.data, {
            "config rounds": 1,
            "suite facts previous": "exports",
            "receipts pel body_sha256 returns_narrow": BAD,
            "host rustflags": [],
            "crosscheck replay": "",
            "summary timings": {},
        }, self.validate)


if __name__ == "__main__":
    unittest.main()
