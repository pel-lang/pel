import json
from pathlib import Path
import runpy
import unittest

ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(str(ROOT / "hol/conversioncheck.py"))
replace = runpy.run_path(str(ROOT / "hol/test_guidance.py"))["replacements"]


class Conversions(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report = json.loads((ROOT / "experiments/devloop/conversions-m109.json").read_bytes())

    def validate(self):
        return CHECK["release_conversions"](ROOT, self.report, self.report["receiver_log"])

    def test_both_targets(self):
        result = self.validate()
        self.assertEqual((result["exports"], result["arm_bytes"], result["rejections"]), (14, 128, 26))
        self.assertGreater(result["x86_bytes"], 0)

    def test_proof_binding(self):
        row = self.report["narrow"]
        bad = "1" * 64
        replace(self, row, {
            "functions conversions_low8 x86_image 1": bad,
            "functions conversions_low8 x86_image 0": 0,
            "functions conversions_prev16 bytes": 8,
            "functions conversions_low16 proofs xprogram": bad,
            "exports conversions_minus16 x86_64_sha256": bad,
            "exports conversions_checked8 checked_theorems": ["program_machine_code"],
            "exports conversions_bits16 stack_bytes": 8,
            "code conversions_bump16": bad,
            "policy_sha256": bad,
            "proof_sets go": bad,
            "proof_sets py": bad,
            "translations": 0,
            "independent": row["independent"].replace("unchecked: 0", "unchecked: 1"),
            "cases": 65535,
            "arm conversions_extend8": row["arm"]["conversions_extend16"],
            "arm conversions_prev16": row["arm"]["conversions_next8"],
            "changes width": row["functions"]["conversions_extend8"]["proofs"]["main_code"],
            "changes operand": row["changes"]["width"],
            "source": {},
        }, self.validate)

    def test_required_failures_and_receivers(self):
        r = self.report
        receiver = "linux_receivers " + str(next(i for i, row in enumerate(r["linux_receivers"]) if row["phase"] == "narrow"))
        replace(self, r, {
            "commands": [x for x in r["commands"] if x["name"] != "conversions reject width"],
            "receiver_log": "",
            "linux": [k for k in r["linux"] if k != "conversions-test-host"],
            receiver + " images 0": "1" * 64,
            receiver + " linked": 4,
            receiver + " phase": "signed",
            "linux_receivers": r["linux_receivers"] * 2,
            "narrow linked 0 platform": "other",
        }, self.validate)

    def test_decode_dependencies(self):
        decode = CHECK["arm_ops"]
        code = self.report["narrow"]["arm"]
        for op, expected in CHECK["expected_ops"]().items():
            self.assertEqual(decode(bytes.fromhex(code[op])), expected)
        for word in [0x13001c01, 0x13001c20, 0x13001c1f, 0x93401c00, 0x31000400, 0x11000420]:
            with self.subTest(word=word), self.assertRaises(ValueError):
                decode(word.to_bytes(4, "little") + bytes.fromhex("c0035fd6"))


if __name__ == "__main__":
    unittest.main()
