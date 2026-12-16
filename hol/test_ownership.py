import json
from pathlib import Path
import runpy
import unittest


ROOT = Path(__file__).resolve().parents[1]
measurement = runpy.run_path(str(ROOT / "benchmarks/ownership/compare.py"))
OUTPUT = ROOT / "experiments/runtime/ownership-m104"


class BufferCosts(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.record = json.loads((OUTPUT / "result.json").read_bytes())

    def validate(self):
        measurement["require"](self.record["passed"] is True and self.record["config"] == measurement["settings"](False),
                               "expected the full ownership measurement")
        measurement["validate"](OUTPUT, self.record)

    def test_complete_measurement(self):
        self.validate()

    def test_previous_compiler(self):
        folder = OUTPUT / "before"
        data = json.loads((folder / "result.json").read_bytes())
        current = self.record
        self.assertEqual(data["schema"], "pel-ownership-1")
        self.assertIs(data["passed"], True)
        for key in ("config", "suite", "harness"):
            self.assertEqual(data[key], current[key])
        self.assertEqual(data["inputs"]["sources"], current["inputs"]["sources"])
        self.assertEqual(data["inputs"]["policies"], current["inputs"]["policies"])
        prior = current["inputs"]["files"].copy()
        prior["benchmarks/ownership/compare.py"] = "3ccffa032206a96eeadc07bb9b067b48dd79e81e25aef57c9ea292b49a81b247"
        self.assertEqual(data["inputs"]["files"], prior)
        compiler = data["host"]["tools"]["pel"]
        self.assertNotEqual(compiler, current["host"]["tools"]["pel"])
        self.assertEqual(data["host"], dict(current["host"], tools=dict(current["host"]["tools"], pel=compiler)))
        self.assertEqual(data["origins"]["previous"], current["origins"]["previous"])
        self.assertEqual(data["receipts"]["previous"], current["receipts"]["previous"])
        report = measurement["report"]
        for lane in report["LANES"]:
            if lane != "pel":
                self.assertEqual(data["images"][lane], current["images"][lane])
            policy = data["inputs"]["policies"].get(lane)
            report["check_image"](folder, dict(data, inputs=dict(policy=policy)), lane)
        for lane in measurement["PROVED"]:
            measurement["check_origins"](data, lane)
            edits = data["builds"][lane]["edit"]
            self.assertEqual(len(edits), data["config"]["builds"])
            for row in edits:
                measurement["check_edit"](lane, row, data["origins"][lane])
        for name in measurement["OPERATIONS"]:
            before, after = (v["origins"]["pel"][name] for v in (data, current))
            self.assertEqual(before["stack"], after["stack"])
            self.assertLess(after["bytes"], before["bytes"])
            self.assertLess(after["bodies"]["main_body"], before["bodies"]["main_body"])
        for batch, expected in zip(data["rounds"], report["plan"](data["suite"], data["config"]), strict=True):
            for row, job in zip(batch, expected, strict=True):
                report["check_sample"](data["suite"], data["config"], row, *job)
                for sample in row["rows"].values():
                    measurement["check_runs"](sample, data["config"]["target_ms"])
        measurement["base"]["check_replay"]("previous ownership", data["crosscheck"]["replay"], "all")
        measurement["bench"]["budget"]["check_build"](data["crosscheck"]["cost"])
        self.assertEqual(data["summary"], report["summarize"](data))

    def test_measurement_rejects_changes(self):
        forged = "0" * 64
        mutations = {
            "inputs files benchmarks/ownership/calls.c": forged,
            "inputs policies pel": forged,
            "inputs sources previous push_all8.pel": forged,
            "host checkers check.py": forged,
            "host cflags": [],
            "passed": False,
            "config quick": True,
            "config rounds": 1,
            "rounds 0 0 order": [],
            "rounds 0 0 rows pel calibrated": 0,
            "rounds 0 0 rows c runs 0 1": 0,
            "rounds 0 0 rows previous runs 0 2": -1,
            "rounds 0 0 rows rust runs 0 3": "wrong",
            "rounds 0 0 rows c wall_ns": 1,
            "builds pel clean 0 status": 1,
            "builds pel edit 0 cost peak_mib": 0,
            "builds previous edit 0 code handoff_push_all8": self.record["origins"]["previous"]["push_all8"]["code"],
            "builds pel edit 0 proofs handoff_push_all64 reused": ["main_face", "main_shape"],
            "builds pel edit 0 proofs handoff_push_all8 regenerated": [],
            "images previous listing_sha256": forged,
            "receipts pel exports handoff_push_all8 checked_theorems": ["program_machine_code", "program_sized", "pel_main_unique"],
            "receipts pel exports handoff_push_all64 policy_sha256": forged,
            "receipts pel linked 0 sha256": forged,
            "origins previous push_all8 bodies main_body": 0,
            "origins pel push_all64 code": forged,
            "origins pel push_all8 stack": 0,
            "crosscheck replay": "",
            "wrappers pel push_all8 bytes": 4,
            "summary overall": {},
        }
        for path, value in mutations.items():
            with self.subTest(path=path):
                *parts, key = [int(k) if k.isdigit() else k for k in path.split()]
                field = self.record
                for part in parts:
                    field = field[part]
                original = field[key]
                try:
                    field[key] = value
                    with self.assertRaises((ValueError, SystemExit)):
                        self.validate()
                finally:
                    field[key] = original

    def test_call_binding(self):
        wrapper = measurement["wrapper"]
        words = [0x100000bd, 0xaa0103e6, 0xaa0603e1, 0xd63f03a0, 0xd65f03c0]
        _, cost = wrapper(words)
        self.assertEqual(cost["argument_moves"], [[6, 1], [1, 6]])
        for index, replacement in [(0, 0x1000009d), (1, 0xaa0203e6), (2, 0xaa0603e2), (3, 0xd63f0380)]:
            with self.subTest(index=index):
                altered = words.copy()
                altered[index] = replacement
                with self.assertRaises(ValueError):
                    wrapper(altered)


if __name__ == "__main__":
    unittest.main()
