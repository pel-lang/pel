import json
from pathlib import Path
import runpy
import unittest


ROOT = runpy.run_path(str(Path(__file__).with_name("edithistory.py")))["replay_root"]()
BENCH = runpy.run_path(str(ROOT / "benchmarks/worker-memory/compare.py"))
CHECK = BENCH["CHECK"]
replace = runpy.run_path(str(ROOT / "hol/test_guidance.py"))["replacements"]
BAD = "0" * 64


class WorkerMemory(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = {key: json.loads((BENCH["RECORD"] / (key + ".json")).read_bytes()) for key in ("control", "after")}
        cls.limits = (ROOT / "hol/edit.json").read_bytes()

    def validate(self):
        return BENCH["compare"](self.data["control"], self.data["after"], self.limits)

    def test_unchanged_proofs_and_limits(self):
        rows = self.validate()
        self.assertEqual(sum(record["requests"] for record in rows.values()), 120)
        self.assertEqual(len(self.data["control"]["budget"]["failures"]), 2)
        for fixture, pair in rows.items():
            with self.subTest(fixture=fixture):
                self.assertLess(pair["after"]["peak_mib"], pair["before"]["peak_mib"])
                for key in ("proof_rate", "replay_rate"):
                    self.assertEqual(pair["before"][key], pair["after"][key])

    def test_changed_obligation_or_measurement(self):
        replace(self, self.data, {
            "after trials tree-205 phases edit-5 checker Machine": BAD,
            "after trials tree-205 phases edit-5 checker Steps": 0,
            "after trials checker phases edit-0 checker Proof": BAD,
            "control budget checks shared-1025 values peak_mib": 99,
            "control budget failures": [],
            "after budget sha256": BAD,
            "after replay_tools check.py": BAD,
            "after tools pel": self.data["control"]["tools"]["pel"],
            "after invalidation passed": False,
        }, self.validate)


if __name__ == "__main__":
    unittest.main()
