from copy import deepcopy
from pathlib import Path
import runpy
import unittest


ROOT = Path(__file__).resolve().parents[1]
fixtures = runpy.run_path(str(ROOT / "hol/edit_fixture.py"))
KIT = ROOT / "benchmarks/editloop"
budgets = runpy.run_path(str(KIT / "budget.py"))
digest = fixtures["digest"]
faults = runpy.run_path(str(KIT / "overlap.py"))


def fault_cases():
    source = (ROOT / "examples/checker/args.pel").read_bytes()
    edits = ["first"] + [p + "-" + ext for ext in faults["FAULTS"] for p in ("machine", "operand")]
    numbers = dict(zip(edits, range(30, 39), strict=True), supplied=42, resumed=43)
    runs = {}
    for mode in faults["MODES"]:
        parallel = mode in ("parallel", "clean")
        rows = {}
        for label in ["initial", "first", "repeat", *edits[1:], "supplied", "resumed", "invalid", "restored", "unchanged"]:
            raw = source
            if label == "invalid":
                raw = raw.replace(b"    let p =", b"    assert 1 == 0;\n    let p =")
                rows[label] = dict(inputs=digest(raw.hex()), stages=["rejected"])
                continue
            if label in ("repeat", "unchanged"):
                previous = rows["first" if label == "repeat" else "restored"]
                rows[label] = dict(previous, stages=["checked"], reused_from=len(rows))
                continue
            if label in numbers:
                raw = faults["different"]["change"]("args", raw.decode(), numbers[label]).encode()
            key = digest(raw.hex())
            active = label in edits or label == "resumed"
            overlap = active and parallel
            report = dict(Code=digest("code", key), Contract="pel_args_spec", Face=digest("face"),
                          Machine=digest("machine", key, overlap), Proof=digest("proof", key, overlap),
                          Evidence=digest("graph", key, overlap), Bytes=16, LocalStack=16, Calls=[], Axioms=["eta"])
            row = rows[label] = dict(inputs=key, stages=["generated", "checked"], report=report, loading=overlap)
            if overlap:
                row["operand"] = digest("operand", key)
        runs[mode] = dict(rows=rows)
    return dict(schema="pel-overlap-1", passed=True, tools=fixtures["tools"](), independent=fixtures["REPLAY"], runs=runs)


class TestOverlap(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        suite = budgets["suite"]
        cls.a = fixtures["paired"](vars(suite))
        cls.b = fixtures["reverse"](cls.a, suite)
        cls.faults = fault_cases()

    def test_paired(self):
        self.assertEqual(self.a["tools"]["before"], self.b["tools"]["after"])
        self.assertEqual(self.a["tools"]["after"], self.b["tools"]["before"])
        self.assertEqual(self.a["tools"]["after"], self.faults["tools"])
        for comparison, old, new in ((self.a, "before", "after"), (self.b, "after", "before")):
            budgets["suite"].validate(comparison, retained=True)
            info = budgets["inspect"](comparison)
            self.assertEqual(comparison["tools"][old]["pel-check"], comparison["tools"][new]["pel-check"])
            self.assertEqual(info[new]["repeated_20_ms"], 49)
            for metric, limit in budgets["LIMITS"].items():
                self.assertLessEqual(info[new][metric], limit)

    def test_same_tool_budget_rejects_slow_repeats_and_edits(self):
        suite = budgets["suite"]
        for prefix in ("repeat-", "edit-"):
            report = fixtures["paired"](vars(suite), change=None)
            self.assertTrue(budgets["assess"](report, self.faults["tools"])["passed"])
            for case in report["cases"].values():
                for key, row in case["rows"].items():
                    if key.split("/")[1].startswith(prefix):
                        row["after"]["process"]["confirmed_s"] = 1.
            report.update(binding=suite.binding(report), summary=suite.totals(report["cases"]))
            with self.subTest(prefix=prefix), self.assertRaisesRegex(ValueError, "snapshot regression"):
                budgets["assess"](report, self.faults["tools"])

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
