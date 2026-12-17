import json
from itertools import product
import platform
import subprocess
import tempfile
from pathlib import Path
import runpy
import unittest

ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(str(ROOT / "hol/samplecheck.py"))
replace = runpy.run_path(str(ROOT / "hol/test_guidance.py"))["replacements"]


class Samples(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report = json.loads((ROOT / "experiments/devloop/samples-m109.json").read_bytes())

    def validate(self):
        return CHECK["release_samples"](ROOT, self.report, self.report["receiver_log"])

    def test_signed_fields(self):
        result = self.validate()
        self.assertEqual((result["exports"], result["rejections"]), (14, 30))
        self.assertLess(result["after"], result["before"])
        self.assertGreater(result["hits"][1], result["hits"][0])

    def test_machine_contract(self):
        row = self.report["samples"]
        replace(self, row, {
            "exports samples_get_code checked_theorems": ["program_machine_code"],
            "exports samples_set_tick stack_bytes": 16,
            "functions samples_wrap_code bytes": 8,
            "bounds samples_get_value proof": "0" * 64,
            "bounds samples_get_temp closed": [],
            "bounds samples_set_temp exports": [],
            "bounds samples_get_shift face": row["bounds"]["samples_get_delta"]["face"],
            "imports samples_get_value": ["windowsteps"],
            "imports samples_set_shift": [],
            "original samples_set_value": row["bounds"]["samples_set_value"],
            "independent": row["independent"].replace("unchecked: 0", "unchecked: 1"),
            "after samples_get_tick": row["after"]["samples_get_delta"],
            "before samples_wrap_code": row["after"]["samples_wrap_code"],
            "invalid above-byte": row["invalid"]["below-byte"],
            "changes extend": row["functions"]["samples_get_code"]["proofs"]["main_code"],
            "changes wide": row["changes"]["stride"],
            "cases": 65535,
        }, self.validate)

    def test_invalidation(self):
        row = self.report["samples"]
        replace(self, row, {
            "builds 0 code": row["baseline"],
            "builds 1 work samples_get_delta reused": [],
            "builds 0 work samples_set_temp": row["builds"][1]["work"]["samples_set_temp"],
            "edits endian proofs main_body": row["edits"]["initial"]["proofs"]["main_body"],
            "edits width proofs main_shape": row["edits"]["initial"]["proofs"]["main_shape"],
            "edits signedness code": row["edits"]["endian"]["code"],
            "edits restore": row["edits"]["width"],
        }, self.validate)

    def test_delivery(self):
        r = self.report
        receiver = "linux_receivers " + str(next(i for i, row in enumerate(r["linux_receivers"]) if row["phase"] == "samples"))
        replace(self, r, {
            "commands": [x for x in r["commands"] if x["name"] != "samples reject wide"],
            "receiver_log": "",
            "linux": [k for k in r["linux"] if k != "samples-test-host-rust"],
            receiver + " images 0": "1" * 64,
            receiver + " phase": "other",
            receiver + " exports": 13,
            "linux_receivers": r["linux_receivers"] * 2,
            "samples linked 0 platform": "other",
        }, self.validate)


class Encoding(unittest.TestCase):
    @unittest.skipUnless(platform.system() == "Darwin" and platform.machine() == "arm64", "requires macOS ARM64")
    def test_signed_register_loads(self):
        with tempfile.TemporaryDirectory() as d:
            assembly, obj = Path(d) / "signed.s", Path(d) / "signed.o"
            words = []
            with assembly.open("w") as out:
                print(".text", file=out)
                for width, mnemonic in enumerate(("ldrsb", "ldrsh")):
                    for t, n, m in product(range(31), repeat=3):
                        print(f"    {mnemonic} w{t}, [x{n}, x{m}]", file=out)
                        words.append(0x38e06800 + (width << 30) + (m << 16) + (n << 5) + t)
            subprocess.run(["cc", "-arch", "arm64", "-c", assembly, "-o", obj], check=True)
            raw = subprocess.check_output(["otool", "-t", obj], text=True).splitlines()
            actual = [int(x, 16) for line in raw if line.startswith("0000") for x in line.split()[1:]]
            self.assertEqual(len(set(words)), 2 * 31 ** 3)
            self.assertEqual(actual, words)
            ret = bytes.fromhex("c0035fd6")
            for i, width in enumerate((1, 2)):
                body = b"".join(x.to_bytes(4, "little") for x in words[i * 31**3:(i + 1) * 31**3])
                self.assertEqual(CHECK["reads"](body + ret), ([], [width] * 31**3))
            for word in [0x38e0681f, 0x38e06be0, 0x78ff6800]:
                with self.assertRaises(ValueError):
                    CHECK["reads"](word.to_bytes(4, "little") + ret)


if __name__ == "__main__":
    unittest.main()
