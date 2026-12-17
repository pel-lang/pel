from copy import deepcopy
import json
from pathlib import Path
import runpy
import unittest


ROOT = runpy.run_path(str(Path(__file__).with_name("edithistory.py")))["replay_root"]()
KIT = ROOT / "benchmarks/editloop"
ARCHIVE = ROOT / "experiments/devloop"
budgets = runpy.run_path(str(KIT / "budget.py"))
faults = runpy.run_path(str(KIT / "overlap.py"))


def load(name):
    return json.loads((ARCHIVE / ("edit-overlap-" + name + ".json")).read_bytes())


class TestOverlap(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.a, cls.b, cls.faults = map(load, ("forward", "reverse", "faults"))

    def test_paired(self):
        self.assertEqual(self.a["tools"]["before"], self.b["tools"]["after"])
        self.assertEqual(self.a["tools"]["after"], self.b["tools"]["before"])
        self.assertEqual(self.a["tools"]["after"], self.faults["tools"])
        for comparison, old, new in ((self.a, "before", "after"), (self.b, "after", "before")):
            budgets["suite"].validate(comparison, retained=True)
            info = budgets["inspect"](comparison)
            self.assertEqual(comparison["tools"][old]["pel-check"], comparison["tools"][new]["pel-check"])
            self.assertLess(info[new]["p95_s"], info[old]["p95_s"])
            self.assertLess(info[new]["cpu_p50_s"], info[old]["cpu_p50_s"])
            self.assertEqual(info[new]["repeated_20_ms"], 49)
            for metric, limit in budgets["LIMITS"].items():
                self.assertLessEqual(info[new][metric], limit)

    def test_same_tool_required(self):
        with self.assertRaisesRegex(ValueError, "different tools"):
            budgets["assess"](self.a, self.faults["tools"])
        trial = deepcopy(self.a)
        trial["summary"]["total"]["edit"]["after"]["confirmed_s"]["p95"] = 0
        with self.assertRaises(ValueError):
            budgets["inspect"](trial)

    def test_damage(self):
        self.assertEqual(faults["assess"](self.faults), 64)
        for path in ("clean/operand-seal/operand", "parallel/first/report/Code",
                     "clean/machine-holproof/report/Proof", "one/supplied/report/Contract",
                     "serial/first/report/Face", "parallel/resumed/report/LocalStack"):
            trial = deepcopy(self.faults)
            mode, key, *fields = path.split("/")
            row = trial["runs"][mode]["rows"][key]
            for part in fields[:-1]:
                row = row[part]
            row[fields[-1]] = "wrong"
            with self.subTest(path=path), self.assertRaises(ValueError):
                faults["assess"](trial)
        trial = deepcopy(self.faults)
        trial["independent"] = trial["independent"].replace("unchecked: 0", "unchecked: 1")
        with self.assertRaises(ValueError):
            faults["assess"](trial)


if __name__ == "__main__":
    unittest.main()
