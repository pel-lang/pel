import hashlib
from itertools import product
import json
import platform
import subprocess
import tempfile
from pathlib import Path
import runpy
import unittest

ROOT = Path(__file__).resolve().parents[1]
fixture = runpy.run_path(str(ROOT / "hol/comparison_fixture.py"))
CHECKS = runpy.run_path(str(ROOT / "hol/mapcheck.py"))
EVIDENCE = ROOT / "hol/fixtures/remap.json"
replacements = runpy.run_path(str(ROOT / "hol/test_guidance.py"))["replacements"]


class Remap(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report = json.loads(EVIDENCE.read_bytes())

    def check(self):
        return CHECKS["release_remap"](ROOT, self.report, self.report["receiver_log"])

    def test_complete(self):
        result = self.check()
        self.assertEqual(result["exports"], 4)
        self.assertEqual(result["hits"], [13, 29, 13, 13])
        self.assertEqual(result["rejections"], 44)
        self.assertEqual(result["sizes"], [288, 224, 868])

    def test_stale_claims_or_wrong_bytes(self):
        data = self.report["remap"]
        wrong = "0"*64
        changes = {
            "sources upper.pel": wrong,
            "old_policy": wrong,
            "unbounded": data["after"]["remap_clip"],
            "legacy remap_scale": wrong,
            "previous remap_mark": data["after"]["remap_mark"],
            "locks 0": data["locks"][1],
            "bound": data["bound"].replace("255", "256"),
            "functions remap_clip proofs main_ranges": wrong,
            "sources pel.lib.json": wrong,
            "policy_sha256": wrong,
            "code remap_clip": wrong,
            "baseline remap_upper": wrong,
            "exports remap_clip stack_bytes": 96,
            "exports remap_upper verified": False,
            "functions remap_upper proofs main_body": wrong,
            "functions remap_clip proofs main_code": wrong,
            "proof_sets go": wrong,
            "proof_sets py": wrong,
            "independent": "",
            "changes start why": "",
            "changes half_step why": "",
            "changes second_store why": "",
            "changes equality why": "",
            "changes address why": "",
            "changes half_width code": data["changes"]["half_store"]["code"],
            "changes alias why": CHECKS["BOUNDS"],
            "changes tail code": data["changes"]["mask"]["code"],
            "builds 0 mode": "scalar",
            "builds 1 work remap_upper reused": [],
            "builds 2 work remap_clip regenerated": [],
            "builds 3 code remap_clip": data["baseline"]["remap_clip"],
            "linked 1 sha256": wrong,
        }
        replacements(self, data, changes, self.check)
        for symbol, pattern in (("remap_upper", "0484214e"), ("remap_clip", "810c014e")):
            self.assertIn(pattern, data["after"][symbol])
            replacements(self, data, {"after " + symbol: data["after"][symbol].replace(pattern, "00000000")}, self.check)

    def test_required_rejections_and_linked_replay(self):
        with self.assertRaises(ValueError):
            CHECKS["release_remap"](ROOT, self.report, "")
        for name in ("remap reject guard", "remap code negative", "remap reject encode", "replay remap-test functions",
                     "remap switch 1", "remap weaken", "remap legacy", *CHECKS["REJECTIONS"]):
            with self.subTest(command=name):
                new = dict(self.report, commands=[c for c in self.report["commands"] if c["name"] != name])
                with self.assertRaises(ValueError):
                    CHECKS["release_remap"](ROOT, new, self.report["receiver_log"])

    def test_library_modes_require_guided_optimizer(self):
        options = runpy.run_path(str(ROOT / "hol/library.py"))["build_environment"]
        for mode in CHECKS["SWITCHES"][:3]:
            self.assertEqual(options(dict(PEL_OPT="guided", PEL_FACTS=mode), False)["PEL_FACTS"], mode)
            self.assertNotIn("PEL_FACTS", options(dict(PEL_OPT="lean", PEL_FACTS=mode), False))


    @unittest.skipUnless(platform.system() == "Darwin" and platform.machine() == "arm64", "requires macOS ARM64")
    def test_machine_encodings(self):
        with tempfile.TemporaryDirectory() as tmp:
            assembly = Path(tmp) / "all.s"
            obj = Path(tmp) / "all.o"
            words = []
            with assembly.open("w") as out:
                print(".text\n.p2align 2\n_maps:", file=out)
                for d, x in product(range(32), range(31)):
                    print(f"    dup v{d}.16b, w{x}", file=out)
                    words.append(0x4e010c00 + d + 32 * x)
                for d, v in product(range(32), range(256)):
                    print(f"    movi v{d}.16b, #{v}", file=out)
                    words.append(0x4f00e400 + d + 32 * (v % 32) + 65536 * (v // 32))
                for d, x, y in product(range(32), repeat=3):
                    for name, code in [("add", 0x4e208400), ("cmhs", 0x6e203c00),
                                       ("cmeq", 0x6e208c00), ("umin", 0x6e206c00)]:
                        print(f"    {name} v{d}.16b, v{x}.16b, v{y}.16b", file=out)
                        words.append(code + d + 32 * x + 65536 * y)
                    if x < 31 and y < 31:
                        print(f"    str q{d}, [x{x}, x{y}]", file=out)
                        words.append(0x3ca06800 + d + 32 * x + 65536 * y)
                        print(f"    str d{d}, [x{x}, x{y}]", file=out)
                        words.append(0xfc206800 + d + 32 * x + 65536 * y)
                        print(f"    ldr q{d}, [x{x}, x{y}]", file=out)
                        words.append(0x3ce06800 + d + 32 * x + 65536 * y)
                        print(f"    ldr d{d}, [x{x}, x{y}]", file=out)
                        words.append(0xfc606800 + d + 32 * x + 65536 * y)
            subprocess.run(["cc", "-arch", "arm64", "-c", assembly, "-o", obj], check=True)
            raw = subprocess.check_output(["otool", "-t", obj], text=True).splitlines()
            actual = [int(x, 16) for line in raw if line.startswith("0000") for x in line.split()[1:]]
            self.assertEqual((len(words), len(set(words))), (263264, 263264))
            self.assertEqual(actual, words)
            digest = hashlib.sha256(b"".join(x.to_bytes(4, "little") for x in actual)).hexdigest()
            self.assertEqual(digest, "f2b03e76a4194580605b437255261d339d877af3f01744061c3a09b0adbdceb8")

    def test_decoder_theorems(self):
        path = ROOT / "prover/theories/maps/decoding.thy"
        self.assertEqual(path.read_bytes(), subprocess.check_output(
            ["python3", "-IB", "hol/mkdecode.py", "--maps"], cwd=ROOT))


class Measurement(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.bench = runpy.run_path(str(ROOT / "benchmarks/remap/compare.py"))
        cls.base = fixture["directory"](cls)
        cls.system = json.loads(EVIDENCE.read_bytes())["remap"]
        cls.records = {k: fixture["comparison"](cls.base / k, cls.bench, cls.system, cls.bench["COUNTS"], k)
                       for k in cls.bench["NATIVE"]}

    def validate(self, name):
        data = self.records[name]
        require = self.bench["require"]
        require(data["passed"] is True and data["config"] == self.bench["common"]["settings"](False)
                and data["suite"]["native"] == name, "incomplete comparison")
        for lane, key in (("previous", "baseline"), ("pel", "code")):
            require(data["receipts"][lane]["body_sha256"] == self.system[key], "different measured code")
        self.bench["validate"](self.base / name, data)

    def test_complete(self):
        a, b = self.records.values()
        for name in self.records:
            self.validate(name)
        for key in ("harness", "inputs", "config"):
            self.assertEqual(a[key], b[key])
        for key in ("cpu", "cc", "rustc", "tools", "checkers", "cflags", "rustflags"):
            self.assertEqual(a["host"][key], b["host"][key])
        for lane in self.bench["PROVED"]:
            self.assertEqual(a["images"][lane]["functions"], b["images"][lane]["functions"])
        for lane in ("c", "rust"):
            self.assertNotEqual(a["builds"][lane]["first"]["object_sha256"],
                                b["builds"][lane]["first"]["object_sha256"])

    def test_changed_evidence(self):
        wrong = "0"*64
        changes = {
            "inputs files benchmarks/remap/informed.rs": wrong,
            "inputs policies previous": wrong,
            "inputs sources pel upper.pel": wrong,
            "host cflags": [],
            "host checkers check.py": wrong,
            "passed": False,
            "config quick": True,
            "suite native": "ordinary",
            "suite widths clip": 1,
            "suite layouts 0 0": 33,
            "suite facts previous": "1",
            "suite modes pel": "lean",
            "rounds 0 0 order": [],
            "rounds 0 0 rows pel calibrated": 0,
            "rounds 0 0 rows rust runs 0 0": 1,
            "rounds 0 0 rows previous runs 0 1": 0,
            "rounds 0 0 rows c runs 0 3": "invalid",
            "receipts pel exports remap_upper function_sha256": wrong,
            "receipts previous body_sha256 remap_clip": wrong,
            "receipts pel linked 0 sha256": wrong,
            "receipts previous exports remap_upper checked_theorems": [],
            "receipts pel exports remap_clip stack_bytes": 96,
            "builds pel clean 0 status": 1,
            "builds previous unchanged 0 project_proofs reused": 13,
            "builds pel first project_proofs regenerated": 13,
            "origins pel upper given": ["external"],
            "origins previous clip stack": 96,
            "images pel listing_sha256": wrong,
            "crosscheck replay": "",
            "summary overall": {},
        }
        replacements(self, self.records["informed"], changes, lambda: self.validate("informed"))


if __name__ == "__main__":
    unittest.main()
