import json
from pathlib import Path
import runpy
import unittest


ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(str(ROOT / "hol/forwardcheck.py"))
ROUND = runpy.run_path(str(ROOT / "hol/roundtrip.py"))
RECORD = ROOT / "experiments/devloop/forwarding-m109.json"
replacements = runpy.run_path(str(ROOT / "hol/test_guidance.py"))["replacements"]
BAD = "e" * 64


class Forwarding(unittest.TestCase):
    def setUp(self):
        self.data = json.loads(RECORD.read_bytes())

    def validate(self):
        return CHECK["release_forwarding"](ROOT, self.data, self.data["receiver_log"])

    def test_invalidation(self):
        r = self.validate()
        self.assertEqual(r["reserve"]["bytes"], [5888, 5456])
        self.assertEqual(r["rows"]["bytes"], [2008, 1696])
        self.assertEqual(r["reserve"]["hits"], [113, 121, 113])
        self.assertEqual(r["rows"]["hits"], [96, 102, 96])
        self.assertEqual(sum("rejection" in c for c in self.data["commands"]), 16)

    def test_proof_sets(self):
        replacements(self, self.data["forwarding"], {
            "reserve verified functions reserve_extend8 proofs program": BAD,
            "reserve verified functions reserve_insert64 proofs main_body": BAD,
            "reserve verified functions reserve_reserve8 bodies": {},
            "rows verified exports rows_get32 verified": False,
            "rows verified exports rows_push16 stack_bytes": 0,
            "rows verified proof_sets py": BAD,
            "rows verified translations": 0,
        }, self.validate)

    def test_reuse(self):
        replacements(self, self.data["forwarding"], {
            "rows switches 1 mode": "exports",
            "rows switches 1 work rows_push16 regenerated": ["program"],
            "rows switches 2 work rows_set32 reused": ["program"],
            "rows switches 0 inventory rows_get32 entry 1": 192,
            "rows switches 1 inventory rows_set16 entry 0": "main",
            "reserve switches 0 work reserve_append8 regenerated": [],
            "reserve switches 2 inventory reserve_insert8 proofs main_body": BAD,
            "reserve switches 2 inventory reserve_reserve8 code": BAD,
            "reserve control reserve_extend64 entry": ["inner", 96],
        }, self.validate)

    def test_replay(self):
        replacements(self, self.data, {
            "linux_receivers 0 phase": "slots",
            "linux_receivers 1 policy_sha256": BAD,
            "linux_receivers 1 images 0": BAD,
            "receiver_log": "",
            "linux": [],
            "commands 0 status": 1,
            "commands": [c for c in self.data["commands"] if "rejection" not in c],
        }, self.validate)
        receivers = self.data["linux_receivers"]
        receivers.append(dict(receivers[0], phase="other"))
        self.validate()
        receivers[-1] = receivers[0]
        with self.assertRaises(ValueError):
            self.validate()

    def test_guard_order(self):
        arg = ("bin", "<", ("var", "v"), ("num", 256))
        normal = [("var", "a"), ("var", "b")]
        body = dict(params=[("i", "usize"), ("v", "u8")], requires=normal)
        guard = "(v_v < 256)"
        marker = " r 1 < 256 /\\\n    pel_main_call "
        shape = ("prefix" + marker, "prefix\n    pel_main_call ")
        for i in range(3):
            parts = ["(a)", "(b)"]
            claim = " /\\ ".join(parts)
            parts.insert(i, guard)
            guarded = " /\\ ".join(parts)
            main = dict(params=[("i", "usize"), ("v", "usize")], requires=[*normal[:i], arg, *normal[i:]])
            found = {"main": {"requires": ([], guarded)}, "impl": {"requires": ([], claim)}}
            face = ("\n  " + claim + ";prefix" + marker, "\n  " + guarded + ";prefix\n    pel_main_call ")

            def verify(candidate, physical):
                return ROUND["byte_argument"](found, dict(main=candidate, impl=body), "impl", physical, shape)
            self.assertTrue(verify(main, face))
            self.assertFalse(verify(main, (face[0].replace("r 1", "r 2"), face[1])))
            self.assertFalse(verify(main, (face[0], face[1].replace("256", "257"))))
            self.assertFalse(verify(dict(main, requires=[*normal, ("bin", "<=", arg[2], arg[3])]), face))
            self.assertFalse(verify(dict(main, requires=[arg, *reversed(normal)]), face))


if __name__ == "__main__":
    unittest.main()
