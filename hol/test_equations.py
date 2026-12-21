import json
from pathlib import Path
import runpy
import unittest


ROOT = Path(__file__).resolve().parents[1]
fixture = runpy.run_path(str(ROOT / "hol/comparison_fixture.py"))
EVIDENCE = ROOT / "hol/fixtures/equations.json"
CHECK = runpy.run_path(str(ROOT / "hol/equationcheck.py"))
replace = runpy.run_path(str(ROOT / "hol/test_guidance.py"))["replacements"]
BAD = "0" * 64


class Equations(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = json.loads(EVIDENCE.read_bytes())

    def validate(self):
        return CHECK["release_equations"](ROOT, self.data, self.data["receiver_log"])

    def test_machines(self):
        result = self.validate()
        for name, sizes, hits, totals in (
            ("returns", [304, 40], [49, 67, 49], [67, 67, 52]),
            ("compose", [876, 68], [91, 127, 91], [127, 127, 97]),
        ):
            row = result[name]
            self.assertEqual((row["bytes"], row["hits"], row["totals"]), (sizes, hits, totals))
        self.assertEqual(sum(r["functions"] for r in result.values()), 10)
        self.assertEqual(sum("rejection" in c for c in self.data["commands"]), 18)

    def test_required_source_and_candidate_proofs(self):
        replace(self, self.data, {
            "equations returns control returns_pair proofs narrow_body": BAD,
            "equations compose control compose_remaining proofs main_face": BAD,
            "equations returns switches 0 inventory returns_bucket proofs combined_entry_body": BAD,
            "equations compose switches 1 inventory compose_longest proofs main_body": BAD,
            "equations compose switches 2 inventory compose_pair_scale code": BAD,
            "equations returns switches 1 work returns_narrow reused": [],
            "equations compose switches 2 work compose_difference regenerated": [],
            "equations returns verified functions returns_narrow proofs combined_entry_code": BAD,
            "equations compose verified code compose_blend": BAD,
            "equations returns verified exports returns_bucket stack_bytes": 0,
        }, self.validate)

    def test_failed_proposal_and_contract_change(self):
        replace(self, self.data, {
            "equations fallback before 0": BAD,
            "equations fallback after 1": BAD,
            "equations fallback replay": "",
            "equations weaken 0": BAD,
            "equations weaken 1": self.data["equations"]["weaken"][0],
            "equations weaken 2": BAD,
        }, self.validate)

    def test_linked_clients_and_mandatory_rejections(self):
        replace(self, self.data, {
            "linux_receivers 0 phase": "returns",
            "linux_receivers 1 phase": "compose",
            "equations returns verified independent": "",
            "equations compose verified linked": [],
            "receiver_log": "",
        }, self.validate)
        for i, step in enumerate(self.data["commands"]):
            if "rejection" in step:
                replace(self, self.data, {f"commands {i} rejection": "unexpected"}, self.validate)


class Runtime(unittest.TestCase):
    def test_images_and_reuse(self):
        m = runpy.run_path(str(ROOT / "benchmarks/equations/compare.py"))
        for name in CHECK["CASES"]:
            path = fixture["directory"](self)
            record = json.loads(m["RECORD"].read_bytes())["equations"][name]
            data = fixture["switches"](path, m, record, name)

            def validate():
                m["require"](data["passed"] is True and data["config"] == m["common"]["settings"](False),
                             "partial equation comparison")
                m["validate"](path, data, name)
            validate()
            symbol = CHECK["TARGETS"][name]
            replace(self, data, {
                "config rounds": 1,
                "suite facts pel": "exports",
                "inputs policies previous": BAD,
                "rounds 0 0 order": [],
                "receipts pel exports " + symbol + " function_sha256": BAD,
                "builds pel unchanged 0 project_proofs reused": 0,
            }, validate)


if __name__ == "__main__":
    unittest.main()
