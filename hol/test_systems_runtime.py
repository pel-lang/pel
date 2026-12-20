import json
from pathlib import Path
import runpy
import unittest


ROOT = Path(__file__).resolve().parents[1]
replace = runpy.run_path(str(ROOT / "hol/test_guidance.py"))["replacements"]


class SystemsRuntime(unittest.TestCase):
    def check(self, suite, milestone, projects):
        driver = runpy.run_path(str(ROOT / "benchmarks" / suite / "compare.py"))
        folder = ROOT / "experiments/runtime" / f"{suite}-{milestone}"
        data = json.loads((folder / "result.json").read_bytes())
        checked = {}
        for lane, library in projects.items():
            evidence = ROOT / "experiments/devloop" / f"{library}-{milestone}.json"
            checked[lane] = json.loads(evidence.read_bytes())[library]["verified"]["code"]

        def validate():
            if data["passed"] is not True or data["config"]["quick"] is not False:
                raise ValueError("expected a complete comparison")
            for lane, exports in checked.items():
                bodies = data["receipts"][lane]["body_sha256"]
                if not bodies or any(exports.get(name) != digest for name, digest in bodies.items()):
                    raise ValueError("measured functions differ from independent replay")
            driver["validate"](folder, data)

        validate()
        first = next(iter(data["origins"]["pel"]))
        body = next(iter(data["receipts"]["pel"]["body_sha256"]))
        bad = "0" * 64
        changes = {
            "passed": False,
            "config quick": True,
            "config rounds": 1,
            "images pel listing_sha256": bad,
            "builds pel clean 0 status": 1,
            "images rust kernels_bytes": 0,
            f"receipts pel body_sha256 {body}": bad,
            f"origins pel {first} given": ["proof"],
        }
        if suite == "allocators":
            changes.update({
                "rounds 0 0 cpu_ns": 0,
                "rounds 0 0 rss": 0,
                "rounds 0 0 total": -1,
                "summary equal_completion c": 1,
                "receipts previous body_sha256 heap_allocate": bad,
            })
        else:
            changes.update({
                "rounds 0 0 order": [],
                "rounds 0 0 rows pel calibrated": 0,
                "rounds 0 0 rows c wall_ns": 0,
                "summary overall all wall_ns rust": 0,
            })
        replace(self, data, changes, validate)

    def test_returned_borrows(self):
        self.check("views", "m110", {"pel": "views"})

    def test_owned_error_propagation(self):
        self.check("propagate", "m110", {"pel": "propagate"})

    def test_allocator_traces(self):
        self.check("allocators", "m112", {"pel": "extents", "previous": "heap"})


if __name__ == "__main__":
    unittest.main()
