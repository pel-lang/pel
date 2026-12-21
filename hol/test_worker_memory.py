import json
from pathlib import Path
import runpy
import unittest


ROOT = Path(__file__).resolve().parents[1]
fixtures = runpy.run_path(str(ROOT / "hol/edit_fixture.py"))
BENCH = runpy.run_path(str(ROOT / "benchmarks/worker-memory/compare.py"))
CHECK = BENCH["CHECK"]
replace = runpy.run_path(str(ROOT / "hol/test_guidance.py"))["replacements"]
BAD = "0" * 64


class WorkerMemory(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.limits = (ROOT / "hol/edit.json").read_bytes()
        after = fixtures["editcheck"](CHECK)
        control = json.loads(json.dumps(after))
        pel = control["tools"]["pel"] = fixtures["digest"]("control")
        control["full"]["tools"]["pel"] = pel
        for name, trial in control["trials"].items():
            trial["tools"]["pel"] = pel
            peak = 350 if name in ("shared-1025", "shared-8191") else 180
            trial["session"]["peak_mib"] = peak
            for row in trial["phases"].values():
                row["process"]["peak_mib"] = peak
            trial["summary"] = CHECK["sessions"]["summarize"](trial["phases"])
        verdict = CHECK["assess"](control, json.loads(cls.limits))
        control["budget"].update(verdict)
        control.update(passed=verdict["passed"], error="edit regression\n" + "\n".join(verdict["failures"]))
        cls.data = dict(control=control, after=after)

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
