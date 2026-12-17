import json
from pathlib import Path
import runpy
import unittest


ROOT = runpy.run_path(str(Path(__file__).with_name("edithistory.py")))["replay_root"]()
DATA = ROOT / "experiments/devloop/motion-m88"
REPLAY = runpy.run_path(str(ROOT / "benchmarks/editloop/replay_motion.py"))
MOTION = REPLAY["motion"]
replace = runpy.run_path(str(ROOT / "hol/test_guidance.py"))["replacements"]
WRONG = "0" * 64


def read(stem):
    return json.loads((DATA / (stem + ".json")).read_bytes())


class Graphs(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.graphs = {mode: read("graph-" + mode) for mode in ("0", "4")}

    def test_machines(self):
        for mode, data in self.graphs.items():
            REPLAY["validate"](data)
            self.assertEqual(data["mode"], mode)
            self.assertEqual(tuple(data["projects"]), tuple(MOTION["projects"]))
            rows = [item for rows in data["projects"].values() for item in rows.values()]
            self.assertEqual(len(rows), 144)
            self.assertEqual(sum("evidence" in item for item in rows), 79)
        before, after = self.graphs.values()
        self.assertEqual(before["tools"], after["tools"])
        self.assertEqual(before["python_checker"], after["python_checker"])
        for project, rows in before["projects"].items():
            for key, row in rows.items():
                other = after["projects"][project][key]
                self.assertEqual(row["inputs"], other["inputs"])
                self.assertTrue(MOTION["equivalent"](row.get("claims"), other.get("claims")))

    def test_dependencies(self):
        data = self.graphs["4"]
        first = data["projects"]["checker"]["args/initial"]
        replace(self, data, {
            "projects checker args/edit-entry machine": first["machine"],
            "projects checker args/edit-entry evidence graph": first["evidence"]["graph"],
            "projects checker args/restore evidence proof": WRONG,
            "replay python steps": 1,
            "refused checks go": [],
            "refused checks python": [],
            "nodes " + first["machine"] + " sha256": WRONG,
            "nodes " + first["machine"] + " imports": [first["machine"]],
        }, lambda: REPLAY["validate"](data))


class Timings(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.pairs = [read("before-" + mode) for mode in ("0", "4")]
        cls.graphs = [read("graph-" + mode) for mode in ("0", "4")]

    def test_reversed_order(self):
        for data, modes in zip(self.pairs, (("0", "4"), ("4", "0"))):
            MOTION["validate"](data, retained=True)
            self.assertEqual(tuple(data["settings"][k] for k in ("before", "after")), modes)
            for graph in self.graphs:
                REPLAY["validate"](graph, data)

    def test_timings_match_replay(self):
        data = self.pairs[0]
        replace(self, data, {
            "tools pel-prover": WRONG,
            "cases checker rows args/edit-entry after evidence face": WRONG,
            "cases checker rows args/edit-entry after claims code": WRONG,
            "cases checker rows args/edit-entry after inputs": WRONG,
            "cases checker rows args/restore after evidence graph": WRONG,
        }, lambda: REPLAY["validate"](self.graphs[1], data))

    def test_comparison(self):
        data = self.pairs[0]
        replace(self, data, {
            "jobs": 1,
            "settings before": "4",
            "idle limit": 0,
            "cases checker rows args/edit-loop-call before process confirmed_s": -1,
            "cases checker rows args/edit-entry after prechecked": -1,
            "cases checker rows args/restore before evidence proof": WRONG,
            "summary projects checker edit after changed": -1,
        }, lambda: MOTION["validate"](data, retained=True))


if __name__ == "__main__":
    unittest.main()
