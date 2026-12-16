import copy
import json
from pathlib import Path
import runpy
import unittest


ROOT = Path(__file__).resolve().parents[1]
tests = runpy.run_path(str(ROOT / "hol/arenacheck.py"))
source = runpy.run_path(str(ROOT / "hol/roundtrip.py"))
measurement = runpy.run_path(str(ROOT / "benchmarks/arenas/compare.py"))
OUTPUT = ROOT / "experiments/runtime/arenas-m106"


class Allocations(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report = json.loads((ROOT / "experiments/devloop/arena-checks.json").read_bytes())

    def verify(self, data):
        return tests["checked_arenas"](ROOT, data, data["commands"])

    def test_allocation_result(self):
        program = (ROOT / "examples/regionarena/claim.pel").read_text()
        claim = source["read_source"]([program])[0]["claim"]
        header = "pel__record_3_1_10_PelArenaU8_b_7_storage"
        self.assertEqual(claim["params"], [("n", "usize"), (header, "& mut [ u64 ]"),
                                           ("pel__field_0_1_storage", "& mut [ u8 ]")])
        self.assertEqual(claim["result"], ("pel__allocated_" + header, "usize"))
        self.assertEqual(len(claim["requires"]), 3)
        self.assertEqual(len(claim["ensures"]), 10)
        self.assertIn("pel__outside", str(claim["ensures"][-1]))
        for name in ("pel__outside", "pel__entry_cursor", "pel__field_0_1_storage", "pel__receive_0_a_1",
                     "pel__own_a", "pel__record_local_3_12_x", "pel__allocated_fake"):
            with self.subTest(name=name), self.assertRaises(source["No"]):
                source["read_source"]([program.replace("n: usize", name + ": usize")])

    def test_transfer_modules(self):
        def transfers(text):
            bodies = {}
            function = source["read_source"]([text], bodies)[0]["main"]
            return source["resize_transfers"](bodies["main"][1], function["params"], {}, function.get("arenas", {}))

        for suffix, elem in (("", "u8"), ("_words", "u64")):
            for unit, expected in (("grow", set()), ("relocate", {("copy_from", elem)})):
                name = unit + suffix
                program = (ROOT / f"examples/arenas/{name}.pel").read_text().replace(f"fn {name}(", "fn main(")
                self.assertEqual(transfers(program), expected)
            local = f"""pub fn main(data: &mut [{elem}], k: usize) -> (r: usize) {{
                with mut a = data.arena(0) {{
                    with mut b = claim(k, &mut a) {{
                        with c = a.alloc(1, 1) {{
                            if a.try_reserve(&mut own b, k) {{ return b.len(); }} else {{ return 0; }}
                        }} else {{ return 0; }}
                    }} else {{ return 0; }}
                }} else {{ return 0; }}
            }}"""
            self.assertEqual(transfers(local), {("copy_from", elem)})
            with self.assertRaises(source["No"]):
                transfers(local.replace("claim(k, &mut a)", "claim(k, &mut data)"))
            with self.assertRaises(source["No"]):
                transfers(local.replace("a.try_reserve", "data.try_reserve"))

    def test_replay(self):
        result = self.verify(self.report)
        self.assertGreaterEqual(result["rejected"], 34)
        self.assertEqual(result["exports"], 12)
        self.assertEqual(result["linked"], 4)

    def test_tampering(self):
        wrong = "0" * 64
        mutations = {
            "exports arenas_take checked_theorems": ["buffer_machine_code"],
            "exports arenas_roundtrip verified": False,
            "exports arenas_grow stack_bytes": 0,
            "exports arenas_rollback function_sha256": wrong,
            "exports arenas_relocate_words policy_sha256": wrong,
            "functions arenas_grow proofs main_code": wrong,
            "functions arenas_relocate bodies copy_from__pel_u8_body": 0,
            "functions arenas_roundtrip_words bodies take_words_body": 4,
            "proof_sets go": wrong,
            "code arenas_release_pair": wrong,
            "invalid": {},
            "images rejected write_pointer": wrong,
            "images rejected skip_length": wrong,
            "images rejected swap_loads": wrong,
            "independent": self.report["independent"].replace("unchecked: 0", "unchecked: 1"),
            "rust_cases": 1000,
            "steps": 1,
            "c_sequences": 0,
            "linked": [],
            "commands": [],
        }
        for path, value in mutations.items():
            with self.subTest(path=path):
                data = copy.deepcopy(self.report)
                item = data
                *keys, last = path.split()
                for key in keys:
                    item = item[key]
                item[last] = value
                with self.assertRaises(ValueError):
                    self.verify(data)


class ArenaCosts(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.record = json.loads((OUTPUT / "result.json").read_bytes())

    def validate(self):
        measurement["require"](self.record["passed"] is True and self.record["config"] == measurement["common"]["settings"](False),
                               "expected the full arena measurement")
        measurement["validate"](OUTPUT, self.record)

    def test_complete(self):
        self.validate()

    def test_changed_evidence(self):
        wrong = "0" * 64
        mutations = {
            "inputs files benchmarks/arenas/calls.c": wrong,
            "inputs policies previous": wrong,
            "inputs sources pel grow.pel": wrong,
            "host checkers check.py": wrong,
            "host rustflags": [],
            "passed": False,
            "config rounds": 1,
            "config quick": True,
            "rounds 0 0 order": [],
            "rounds 0 0 rows pel calibrated": 0,
            "rounds 0 0 rows rust runs 0 0": 1,
            "rounds 0 0 rows previous runs 0 1": 0,
            "rounds 0 0 rows c runs 0 3": "invalid",
            "receipts pel exports arenas_rollback function_sha256": wrong,
            "receipts previous abi": "arm64-registers-1",
            "receipts pel linked 0 sha256": wrong,
            "builds pel clean 0 status": 1,
            "builds previous edit 0 cost peak_mib": 0,
            "builds pel edit 0 code arenas_take": self.record["origins"]["pel"]["take"]["code"],
            "builds previous edit 0 proofs arenas_take regenerated": [],
            "builds pel edit 0 proofs arenas_grow reused": [],
            "origins pel relocate delivered": {},
            "origins previous relocate_words stack": 0,
            "origins pel grow bodies main_body": 0,
            "images pel listing_sha256": wrong,
            "crosscheck replay": "",
            "summary overall": {},
        }
        for path, value in mutations.items():
            with self.subTest(path=path):
                field = self.record
                *keys, last = path.split()
                for key in keys:
                    field = field[int(key) if isinstance(field, list) else key]
                key = int(last) if isinstance(field, list) else last
                restored, field[key] = field[key], value
                try:
                    with self.assertRaises(ValueError):
                        self.validate()
                finally:
                    field[key] = restored


if __name__ == "__main__":
    unittest.main()
