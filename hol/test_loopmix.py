from copy import deepcopy
import json
from pathlib import Path
import runpy
import unittest
from unittest.mock import patch


ROOT = runpy.run_path(str(Path(__file__).with_name("edithistory.py")))["replay_root"]()


class LoopFeedback(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.suite = runpy.run_path(str(ROOT / "benchmarks/editloop/loopmix.py"))["suite"]
        cls.report = json.loads((ROOT / "experiments/devloop/loop-reuse-m88.json").read_bytes())

    def test_mixed_loops(self):
        self.suite.validate(self.report, retained=True)
        self.assertEqual(self.suite.structural["modes"]["mixed"]["PEL_EDIT_LOOPS"], "1")
        summary = self.report["summary"]
        for side in ("before", "after"):
            self.assertEqual(summary["total"]["edit"][side]["confirmed_s"]["n"], 49)
            self.assertEqual(summary["total"]["repeat"][side]["within_ms"]["20"], 49)
            self.assertEqual(summary["phases"]["recovery"][side]["confirmed_s"]["n"], 1)
        self.assertLess(summary["total"]["edit"]["after"]["confirmed_s"]["p95"],
                        summary["total"]["edit"]["before"]["confirmed_s"]["p95"])

    def test_reject_changed_inputs_settings_or_paired_machine(self):
        data = deepcopy(self.report)
        row = data["cases"]["checker"]["rows"]["args/edit-loop-guard"]
        for target, key, value in (
            (data["drivers"], "loopmix", "e" * 64),
            (data["settings"], "PEL_EDIT_LOOPS", "0"),
            (row, "snapshot", "d" * 64),
            (row["after"]["claims"], "instructions", "c" * 64),
            (data["summary"]["total"]["edit"]["after"]["confirmed_s"], "p95", 0),
        ):
            with self.subTest(key=key), patch.dict(target, {key: value}):
                with patch.dict(data, {"binding": self.suite.binding(data)}), self.assertRaises(ValueError):
                    self.suite.validate(data, retained=True)


class InstructionFeedback(LoopFeedback):
    @classmethod
    def setUpClass(cls):
        cls.suite = runpy.run_path(str(ROOT / "benchmarks/editloop/lookup.py"))["suite"]
        cls.report = json.loads((ROOT / "experiments/devloop/lookup-m88.json").read_bytes())

    def test_indexed_inputs_and_binding(self):
        self.assertEqual(self.suite.structural["modes"]["mixed"]["PEL_EDIT_CODEMAP"], "1")
        data = deepcopy(self.report)
        with patch.dict(data["settings"], {"PEL_EDIT_CODEMAP": "0"}):
            with patch.dict(data, {"binding": self.suite.binding(data)}), self.assertRaises(ValueError):
                self.suite.validate(data, retained=True)


if __name__ == "__main__":
    unittest.main()
