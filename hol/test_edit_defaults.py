from copy import deepcopy
import json
from pathlib import Path
import runpy
import unittest
from unittest.mock import patch


ROOT = runpy.run_path(str(Path(__file__).with_name("edithistory.py")))["replay_root"]()
ARCHIVE = ROOT / "experiments/devloop"


class EditDefaults(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.search = runpy.run_path(str(ROOT / "benchmarks/editloop/search.py"))
        cls.suite = runpy.run_path(str(ROOT / "benchmarks/editloop/defaults.py"))["suite"]
        cls.options = json.loads((ARCHIVE / "edit-options-m88.json").read_bytes())
        cls.paired = json.loads((ARCHIVE / "edit-defaults-m88.json").read_bytes())
        cls.reverse = json.loads((ARCHIVE / "edit-reverse-m88.json").read_bytes())

    def test_real_editor_settings(self):
        self.search["validate"](self.options, replay=True)
        for data, old, new in ((self.paired, "before", "after"), (self.reverse, "after", "before")):
            self.suite.validate(data, retained=True)
            self.assertEqual(data["settings"], {})
            self.assertEqual(data["tools"][new], self.options["tools"])
            self.assertEqual(data["tools"][old], self.paired["tools"]["before"])
            self.assertEqual(data["tools"][old]["pel-check"], data["tools"][new]["pel-check"])
            total = data["summary"]["total"]
            a, b = total["edit"][old], total["edit"][new]
            self.assertEqual(b["confirmed_s"]["n"], 49)
            self.assertEqual(total["repeat"][new]["within_ms"]["20"], 49)
            for field, key in (("confirmed_s", "p50"), ("confirmed_s", "p95"),
                               ("cpu_s", "p50"), ("peak_mib", "maximum")):
                self.assertLess(b[field][key], a[field][key])
            self.assertGreaterEqual(b["within_ms"]["500"], a["within_ms"]["500"])
            self.assertLess(b["proof"]["proofs"], a["proof"]["proofs"])
            self.assertGreater(b["checker"]["ObligationHits"], a["checker"]["ObligationHits"])

    def test_option_identity_and_replay(self):
        result = deepcopy(self.options)
        runs = result["runs"]
        default = runs["default"]
        rows = default["rows"]
        for target, key, value in (
            (default["independent"], "replay", default["independent"]["replay"].replace("unchecked: 0", "unchecked: 1")),
            (rows["invalid"], "inputs", rows["operand"]["inputs"]),
            (rows["invalid"], "rejected", "broken command"),
            (rows["repair"]["report"], "Code", rows["original"]["report"]["Code"]),
            (rows["repeated_repair"], "reused_from", rows["invalid"]["id"]),
            (runs["explicit"], "bodies", ["proved"]),
            (runs["restore"], "own", runs["off"]["own"]),
            (runs["off"], "key", default["key"]),
        ):
            with self.subTest(key=key), patch.dict(target, {key: value}), self.assertRaises(ValueError):
                self.search["validate"](result, replay=True)
        for name in self.search["OPTIONS"]:
            for field, value in (("key", default["key"]), ("own", default["own"]), ("bodies", ["shared"])):
                with self.subTest(name=name, field=field), patch.dict(runs[name], {field: value}), self.assertRaises(ValueError):
                    self.search["validate"](result, replay=True)

    def test_no_hidden_flags_or_different_inputs(self):
        data = deepcopy(self.paired)
        row = data["cases"]["checker"]["rows"]["args/edit-loop-guard"]
        for target, key, value in (
            (data["drivers"], "defaults", "d" * 64),
            (data["settings"], "PEL_FAST", "1"),
            (row, "snapshot", "d" * 64),
            (data["summary"]["total"]["edit"]["after"]["confirmed_s"], "p95", 0.01),
        ):
            with patch.dict(target, {key: value}), patch.dict(data, {"binding": self.suite.binding(data)}):
                with self.assertRaises(ValueError):
                    self.suite.validate(data, retained=True)


if __name__ == "__main__":
    unittest.main()
