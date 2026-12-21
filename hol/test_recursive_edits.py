from copy import deepcopy
from pathlib import Path
import runpy
import unittest


ROOT = Path(__file__).resolve().parents[1]
fixtures = runpy.run_path(str(ROOT / "hol/edit_fixture.py"))
REPLAY = runpy.run_path(str(ROOT / "benchmarks/editloop/replay_motion.py"))
WORK = REPLAY["recursive"]
COMPARE = runpy.run_path(str(ROOT / "benchmarks/editloop/compare_recursion.py"))
replace = runpy.run_path(str(ROOT / "hol/test_guidance.py"))["replacements"]
OTHER = "f" * 64


class RecursiveEdits(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = fixtures["graph"](REPLAY, recursion=True)
        cls.before = deepcopy(cls.data)
        for key in ("pel", "pel-prover"):
            cls.before["tools"][key] = fixtures["digest"]("previous", key)
        cls.before["binding"] = WORK["binding"](cls.before, REPLAY["motion"])

    def check(self):
        REPLAY["validate"](self.data, recursion=True)

    def test_requests(self):
        self.check()
        projects = self.data["projects"]
        self.assertEqual(self.data["mode"], "4")
        self.assertEqual(tuple(projects), WORK["PROJECTS"])
        self.assertEqual(sum(map(len, projects.values())), 73)
        keys = [k for rows in projects.values() for k in rows]
        self.assertEqual(sum(k.endswith("/initial") for k in keys), 26)
        self.assertEqual(sum(k.endswith("/invalid") for k in keys), 6)
        self.assertEqual(sum(k.endswith("/edit-body") for k in keys), 3)
        self.assertEqual(sum("rules" in rows[k] for rows in projects.values() for k in rows if k.endswith("/initial")), 19)
        with self.assertRaises(ValueError):
            REPLAY["validate"](self.data)

    def test_lineage(self):
        row = self.data["projects"]["checker"]["tm_tvs/initial"]
        replace(self, self.data, {
            "recursion_driver": OTHER,
            "projects checker chk_bound/edit-body reused": False,
            "projects checker tm_tvs/edit-body rules": row["machine"],
            "projects checker tm_tvs/edit-body claims code": row["claims"]["code"],
            "projects checker tm_occ/edit-body inputs": OTHER,
            "projects checker chk_bound/restore evidence graph": OTHER,
            "projects round pang/invalid stages": ["checked"],
            "projects round pong/restore inputs": OTHER,
            "projects pingpong pong/initial machine": OTHER,
            "projects depth sumto/invalid inputs": OTHER,
            "projects json chars/initial rules": row["rules"],
            "projects heap_list length_rec/initial evidence steps": 0,
            "projects walk count/warm inputs": OTHER,
            "projects hilbert eq/initial evidence machine": OTHER,
        }, self.check)

    def test_same_contract_and_machine(self):
        stats = COMPARE["compare"](self.before, self.data)
        self.assertEqual(stats["edit"]["after"]["count"], 3)
        self.assertEqual(stats["same"]["before"]["count"], 29)
        with self.assertRaises(ValueError):
            COMPARE["compare"](self.data, self.data)

    def test_costs(self):
        replace(self, self.data, {
            "costs checker rows chk_bound/edit-body hits": 0,
            "costs checker rows tm_tvs/edit-body searched": ["tm_tvs_rules"],
            "costs checker rows tm_occ/edit-body process confirmed_s": 0,
            "costs json rows print/warm reused_from": -1,
            "costs round session total_cpu_s": 0,
            "costs depth rows sumto/initial check Steps": 0,
            "summary initial hits": -1,
            "summary edit bodies_s": -1,
            "binding": OTHER,
        }, self.check)

    def test_replay(self):
        row = self.data["projects"]["checker"]["chk_bound/initial"]
        replace(self, self.data, {
            "nodes " + row["rules"] + " imports": [row["machine"]],
            "nodes " + row["machine"] + " sha256": OTHER,
            "replay python bytes": 0,
            "replay go steps": 0,
            "refused checks python": [],
            "refused checks go": [row["machine"]],
        }, self.check)


if __name__ == "__main__":
    unittest.main()
