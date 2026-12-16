import copy
import json
from pathlib import Path
import runpy
import unittest


ROOT = Path(__file__).resolve().parents[1]
check = runpy.run_path(str(ROOT / "hol/veccheck.py"))
reader = runpy.run_path(str(ROOT / "hol/roundtrip.py"))
WRONG = "0" * 64


def change(root, path, replacement):
    parts = path.split()
    for node in parts[:-1]:
        root = root[int(node) if isinstance(root, list) else node]
    last = int(parts[-1]) if isinstance(root, list) else parts[-1]
    if root[last] == replacement:
        raise AssertionError("unchanged mutation " + path)
    root[last] = replacement


class Vectors(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report = json.loads((ROOT / "experiments/devloop/vector-packages-m107.json").read_bytes())

    def verify(self, record):
        return check["release_vectors"](ROOT, record, "\n".join(record["receiver_log"]))

    def test_delivery(self):
        result = self.verify(self.report)
        self.assertEqual([(v["exports"], v["linked"]) for v in result.values()], [(20, 4), (6, 4)])
        self.assertGreaterEqual(result["vectors"]["rejected"], 29)
        self.assertEqual(len(result["vecuse"]["generic"]), 8)
        self.assertTrue(result["vecuse"]["generic"].items() <= result["vectors"]["generic"].items())
        self.assertEqual(len(check["CALLS"]["vectors"]), 10)
        self.assertEqual(len(check["CALLS"]["vecuse"]), 3)

    def test_changed_evidence(self):
        cases = {
            "vectors exports vectors_insert8 function_sha256": WRONG,
            "vectors exports vectors_reserve64 verified": False,
            "vectors exports vectors_extend8 checked_theorems": ["buffer_machine_code"],
            "vectors proof_sets py": WRONG,
            "vectors functions vectors_push8 proofs main_facts": WRONG,
            "vectors functions vectors_insert64 bodies copy_within__pel_u64_body": 0,
            "vectors functions vectors_reserve8 proofs copy_from__pel_u8_body": WRONG,
            "vectors invalid push": "unrelated error",
            "vectors faulty insert": "unrelated error",
            "vectors images rejected width": WRONG,
            "vectors translations": 0,
            "vectors c_reserve": 8579,
            "vectors c_depth": 2,
            "vectors c_random": 0,
            "vectors c_random_steps": 23,
            "vecuse c_grow": 0,
            "vecuse rust_grow_steps": 7,
            "vecuse rust_cases": 65535,
            "vecuse functions vecuse_exchange8 proofs vec_set__pel_u8_body": WRONG,
            "vecuse exports vecuse_grow_push8 policy_sha256": WRONG,
            "vecuse functions vecuse_grow_push64 bodies vec_push__pel_u64_body": 0,
            "vecuse linked 0 sha256": WRONG,
            "vecuse proof_sets go": WRONG,
            "linux_receivers 1 images 0": WRONG,
            "linux_receivers 0 phase": "vecuse",
            "linux": self.report["linux"][:-1],
            "commands 1 name": "unrelated",
            "receiver_log 0": "",
            "commands": [c for c in self.report["commands"] if c["name"] != "vectors source free"],
        }
        for path, value in cases.items():
            with self.subTest(path=path):
                data = copy.deepcopy(self.report)
                change(data, path, value)
                with self.assertRaises(ValueError):
                    self.verify(data)

    def test_prefix(self):
        b = "buffer"
        for before, after in ((True, False), (True, True), (False, False), (False, True)):
            name = "old" if before else "var"
            seq = ("call", "#m.seq", [(name, b)])
            translated = reader["owned"](seq, b, after)
            current = not before and after
            self.assertEqual(translated, ("call", "#sq_sub", [("var" if current else "old", "pel__own_buffer"),
                             ("num", 0), ("var", "pel__new_buffer" if current else "pel__len_buffer")]))
            spare = ("call", "#m.keeps_spare", [(name, b)])
            if current:
                self.assertEqual(reader["owned"](spare, b, after),
                                 reader["kept_spare"]("pel__own_buffer", ("var", "pel__new_buffer")))
            else:
                with self.assertRaises(reader["No"]):
                    reader["owned"](spare, b, after)

    def test_arena_copy(self):
        for bits in ("8", "64"):
            for folder, operation in (("vecuse", "grow_push"), ("vectors", "reserve")):
                name = operation + bits
                source = (ROOT / f"examples/{folder}/{name}.pel").read_text().replace(f"fn {name}(", "fn main(")
                bodies = {}
                f = reader["read_source"]([source], bodies)[0]["main"]
                self.assertEqual(dict(f["params"])[f["arenas"]["a"]], "& mut [ u" + bits + " ]")
                if operation == "grow_push":
                    self.assertEqual(reader["resize_transfers"](bodies["main"][1], f["params"], {}, f["arenas"]),
                                     {("copy_from", "u" + bits)})


class Performance(unittest.TestCase):
    def compare(self, folder, experiment, cases):
        measurement = runpy.run_path(str(ROOT / "benchmarks" / folder / "compare.py"))
        output = ROOT / "experiments/runtime" / experiment
        data = json.loads((output / "result.json").read_bytes())

        def verify(report):
            measurement["require"](report["passed"] is True and report["config"]["quick"] is False,
                                   "missing full comparison")
            measurement["validate"](output, report)

        verify(data)
        cases.update({
            "passed": False,
            "config quick": True,
            "config rounds": 1,
            "inputs policies pel": WRONG,
            "inputs sources previous ../vec/vec_push.pel": WRONG,
            "receipts previous linked 0 sha256": WRONG,
            "host cflags": [],
            "host checkers check.py": WRONG,
            "builds previous clean 0 status": 1,
            "builds pel unchanged 0 peak_mib": 0,
            "images c functions push8 sha256": WRONG,
            "images rust listing_sha256": WRONG,
            "origins previous push8 given": ["main"],
            "origins pel extend8 delivered vec_extend__pel_u8_body": "missing",
            "crosscheck replay": "incomplete",
            "rounds 0 0 order": [],
        })
        for path, value in cases.items():
            with self.subTest(path=path):
                damaged = copy.deepcopy(data)
                change(damaged, path, value)
                with self.assertRaises(ValueError):
                    verify(damaged)

    def test_abi(self):
        self.compare("vectors", "vectors-m107", {
            "builds pel edit 0 proofs vectors_push8 regenerated": [],
            "rounds 0 0 rows pel runs 0 0": 1,
            "inputs files benchmarks/vectors/calls.c": WRONG,
        })

    def test_vec(self):
        self.compare("vecops", "vecops-m107", {
            "builds pel unchanged 0 project_proofs reused": 0,
            "rounds 0 0 samples rust 4": -1,
            "rounds 0 0 samples c 0": 3,
            "summary grow-64-4096-8 previous bytes_moved": 1,
            "inputs files benchmarks/vecops/kernels.rs": WRONG,
        })


if __name__ == "__main__":
    unittest.main()
