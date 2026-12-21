from pathlib import Path
import runpy
import unittest


ROOT = Path(__file__).resolve().parents[1]
Trial = runpy.run_path(str(ROOT / "hol/owner_fixture.py"))["Trial"]
measurement = runpy.run_path(str(ROOT / "benchmarks/ownership/compare.py"))


class BufferCosts(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.trial = Trial(cls, measurement)

    def test_complete_measurement(self):
        self.trial.validate()

    def test_buffer_calls(self):
        costs = self.trial.record["wrappers"]
        for name in measurement["OPERATIONS"]:
            self.assertEqual(costs["previous"][name], dict(bytes=36, argument_moves=[[6, 1], [1, 6]]))
            self.assertEqual(costs["pel"][name], dict(bytes=28, argument_moves=[]))

    def test_measurement_rejects_changes(self):
        forged = "0" * 64
        mutations = {
            "inputs files benchmarks/ownership/calls.c": forged,
            "inputs policies pel": forged,
            "inputs sources previous push_all8.pel": forged,
            "rounds 0 0 rows c runs 0 1": 0,
            "rounds 0 0 rows previous runs 0 2": -1,
            "rounds 0 0 rows rust runs 0 3": "wrong",
            "rounds 0 0 rows c wall_ns": 1,
            "builds pel edit 0 cost peak_mib": 0,
            "builds previous edit 0 code handoff_push_all8": self.trial.record["origins"]["previous"]["push_all8"]["code"],
            "builds pel edit 0 proofs handoff_push_all64 reused": ["main_face", "main_shape"],
            "builds pel edit 0 proofs handoff_push_all8 regenerated": [],
            "images previous listing_sha256": forged,
            "receipts pel exports handoff_push_all8 checked_theorems": ["program_machine_code", "program_sized", "pel_main_unique"],
            "receipts pel exports handoff_push_all64 policy_sha256": forged,
            "origins previous push_all8 bodies main_body": 0,
            "origins pel push_all64 code": forged,
            "origins pel push_all8 stack": 0,
            "wrappers pel push_all8 bytes": 4,
        }
        self.trial.reject(self, mutations)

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
