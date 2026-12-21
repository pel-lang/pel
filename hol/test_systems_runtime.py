import hashlib
from pathlib import Path
import runpy
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]
replace = runpy.run_path(str(ROOT / "hol/test_guidance.py"))["replacements"]
fixture = runpy.run_path(str(ROOT / "hol/systems_runtime_fixture.py"))


class SystemsRuntime(unittest.TestCase):
    def check(self, suite, projects):
        driver = runpy.run_path(str(ROOT / "benchmarks" / suite / "compare.py"))
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        folder = Path(tmp.name)
        proofs = {library: fixture["evidence"](library) for library in projects.values()}
        data = fixture["trial"](folder, driver, proofs)

        def validate():
            if data["passed"] is not True or data["config"]["quick"] is not False:
                raise ValueError("expected a complete comparison")
            for lane, library in projects.items():
                exports = proofs[library]["verified"]["code"]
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
            "builds pel unchanged 0 project_proofs reused": 0,
            "images rust kernels_bytes": 0,
            f"images pel functions {first} sha256": bad,
            f"receipts pel body_sha256 {body}": bad,
            f"receipts pel exports {body} checked_theorems": [],
            "receipts pel linked 0 sha256": bad,
            "receipts previous policy_sha256": bad,
            "crosscheck replay": "",
            f"origins pel {first} given": ["proof"],
        }
        if suite == "allocators":
            changes.update({
                "rounds 0 0 cpu_ns": 0,
                "rounds 0 0 rss": 0,
                "rounds 0 0 total": -1,
                "pilots tiny pel passes": 1,
                "scenarios pressure grouped check": -1,
                "summary equal_completion c": 1,
                "receipts previous body_sha256 heap_allocate": bad,
            })
        else:
            changes.update({
                "rounds 0 0 order": [],
                "rounds 0 0 rows pel calibrated": 0,
                "rounds 0 0 rows c wall_ns": 0,
                "host checkers check.py": bad,
                f"inputs files hol/fixtures/{suite}.json": bad,
                "builds previous first project_proofs regenerated": 1,
                f"origins previous {first} code": bad,
                "summary overall all wall_ns rust": 0,
            })
        replace(self, data, changes, validate)
        path = folder / "pel.asm"
        blocks = path.read_text().split("\n\n")
        symbol = projects["pel"] + "_" + first
        index = next(i for i, block in enumerate(blocks) if block.startswith(symbol + ":\n"))
        lines = blocks[index].splitlines()
        row = next(i for i, line in enumerate(lines) if line.endswith("  .inst"))
        word = lines[row].split()[1]
        lines[row] = lines[row].replace(word, "d503201f" if word != "d503201f" else "d65f03c0")
        blocks[index] = "\n".join(lines)
        path.write_text("\n\n".join(blocks))
        data["images"]["pel"]["listing_sha256"] = hashlib.sha256(path.read_bytes()).hexdigest()
        with self.assertRaisesRegex(ValueError, "incorrect instruction bytes or counts " + first):
            validate()

    def test_returned_borrows(self):
        self.check("views", {"pel": "views"})

    def test_owned_error_propagation(self):
        self.check("propagate", {"pel": "propagate"})

    def test_allocator_traces(self):
        self.check("allocators", {"pel": "extents", "previous": "heap"})


if __name__ == "__main__":
    unittest.main()
