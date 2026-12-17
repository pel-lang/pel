import json
from itertools import product
import platform
from pathlib import Path
import runpy
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
D = runpy.run_path(str(ROOT / "hol/decisioncheck.py"))
replace = runpy.run_path(str(ROOT / "hol/test_guidance.py"))["replacements"]
BAD = "f" * 64


class Decisions(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report = json.loads((ROOT / "experiments/devloop/decisions-m109.json").read_bytes())

    def validate(self):
        return D["release_decisions"](ROOT, self.report, self.report["receiver_log"])

    def test_coverage(self):
        r = self.validate()
        self.assertEqual((r["exports"], r["facts"], r["rejections"]), (16, 20, 15))
        self.assertEqual((r["before"], r["after"]), (404, 212))
        self.assertEqual(r["hits"], [57, 128, 48, 57])

    def test_declarations(self):
        data = self.report["decisions"]
        face = data["facts"]["decisions_sorted"]["face"]
        replace(self, data, {
            "facts decisions_sorted face": face.replace("pel_main_requires", "pel_main_ensures"),
            "facts decisions_index script": data["facts"]["decisions_index_edge"]["script"],
            "facts decisions_bump proof": BAD,
            "facts decisions_clamped closed": [],
            "facts decisions_fixed exports": [],
            "functions decisions_region proofs main_ranges": BAD,
            "functions decisions_equal proofs main_code": BAD,
            "proof_sets py": BAD,
            "independent": "",
            "baseline decisions_index": BAD,
            "code decisions_index": BAD,
            "after decisions_index": data["after"]["decisions_index_edge"],
            "before decisions_bump": data["after"]["decisions_bump"],
            "changes zero": data["functions"]["decisions_index"]["proofs"]["main_code"],
            "changes halfword": data["changes"]["width"],
        }, self.validate)

    def test_invalidations(self):
        data = self.report["decisions"]
        replace(self, data, {
            "builds 1 enabled": 0,
            "builds 1 work decisions_sorted reused": [],
            "builds 2 code decisions_fixed": data["code"]["decisions_fixed"],
            "builds 3 work decisions_within regenerated": [],
            "edits index restore body": BAD,
            "edits within wider bound": data["edits"]["within"]["initial"]["bound"],
            "edits region wider machine": data["edits"]["region"]["initial"]["machine"],
            "edits index wider source": BAD,
            "edits within stale": BAD,
            "edits region replay": "",
        }, self.validate)

    def test_approved_exports(self):
        report = self.report
        guest = next(i for i, r in enumerate(report["linux_receivers"]) if r["phase"] == "decisions")
        reject = next(i for i, c in enumerate(report["commands"]) if c["name"] == "decisions reject increment")
        replace(self, report, {
            "decisions linked 3 sha256": BAD,
            "decisions linked 0 platform": "other",
            "decisions policy_sha256": BAD,
            f"linux_receivers {guest} images 1": BAD,
            f"linux_receivers {guest} phase": "unrelated",
            f"commands {reject} rejection": "parse error",
            "linux": [],
            "receiver_log": "",
        }, self.validate)


class Encoding(unittest.TestCase):
    @unittest.skipUnless(platform.system() == "Darwin" and platform.machine() == "arm64", "requires macOS ARM64")
    def test_register_choices_and_inverted_literals(self):
        with tempfile.TemporaryDirectory() as d:
            assembly, obj = Path(d) / "choices.s", Path(d) / "choices.o"
            words = []
            registers = [f"x{i}" for i in range(31)] + ["xzr"]
            with assembly.open("w") as out:
                print(".text", file=out)
                for op, conds in (("csel", {0: "eq", 2: "hs", 10: "ge"}),
                                  ("csinc", {0: "eq", 1: "ne", 2: "hs", 3: "lo"})):
                    for (cc, cond), dst, n, m in product(conds.items(), range(31), range(32), range(32)):
                        print(f"    {op} x{dst}, {registers[n]}, {registers[m]}, {cond}", file=out)
                        words.append(0x9a800000 + (m << 16) + (cc << 12) + ((op == "csinc") << 10) + n * 32 + dst)
                for sf, kind in enumerate("wx"):
                    for dst, hw, k in product(range(31), range(2 << sf), (0, 1, 257, 1145, 32768, 65535)):
                        print(f"    movn {kind}{dst}, #{k}, lsl #{16 * hw}", file=out)
                        words.append(0x12800000 + (sf << 31) + (hw << 21) + (k << 5) + dst)
            subprocess.run(["cc", "-arch", "arm64", "-c", assembly, "-o", obj], check=True)
            raw = subprocess.check_output(["otool", "-t", obj], text=True).splitlines()
            actual = [int(x, 16) for line in raw if line.startswith("0000") for x in line.split()[1:]]
            self.assertEqual(len(set(words)), 7 * 31 * 32 * 32 + 31 * 36)
            self.assertEqual(actual, words)


if __name__ == "__main__":
    unittest.main()
