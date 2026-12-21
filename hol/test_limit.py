import json
from pathlib import Path
import runpy
import unittest


ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(str(ROOT / "hol/limitcheck.py"))
replace = runpy.run_path(str(ROOT / "hol/test_guidance.py"))["replacements"]


class IntegerLimits(unittest.TestCase):
    def setUp(self):
        self.data = json.loads((ROOT / "experiments/devloop/integers-m110.json").read_bytes())

    def verify(self):
        return CHECK["release_limitlib"](ROOT, self.data, self.data["receiver_log"])

    def test_unsigned_instances_check_arithmetic_and_conversion(self):
        report = self.verify()
        self.assertEqual((report["exports"], report["rejections"]), (6, 20))
        functions = self.data["limitlib"]["verified"]["functions"]
        for op in ("add", "number", "extent"):
            keys = ["try_" + op + "__pel_u" + str(bits) for bits in (8, 16, 32, 64)]
            for suffix in ("_body", "_face"):
                evidence = {functions["limitlib_extent" + str(bits)]["proofs"][key + suffix]
                            for bits, key in zip((8, 16, 32, 64), keys, strict=True)}
                self.assertEqual(len(evidence), 4)

    def test_wrong_arguments_bodies_and_rejections(self):
        bad = "0" * 64
        replace(self, self.data, {
            "limitlib verified functions limitlib_extent8 proofs try_number__pel_u8_face": bad,
            "limitlib verified functions limitlib_extent16 proofs try_add__pel_u16_body": bad,
            "limitlib verified functions limitlib_extent32 proofs try_extent__pel_u32_body": bad,
            "limitlib verified functions limitlib_extent64 proofs try_add__pel_u64_body": bad,
            "limitlib verified functions limitlib_fetch16 proofs take_be16_body": bad,
            "limitlib verified functions limitlib_fetch32 proofs take_be32_face": bad,
            "limitlib verified linked 1 sha256": bad,
            "limitlib packages integers try_number.pel": bad,
            "limitlib verified proof_sets go": bad,
            "receiver_log": "",
        }, self.verify)


if __name__ == "__main__":
    unittest.main()
