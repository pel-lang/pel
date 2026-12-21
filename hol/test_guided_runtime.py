import json
from pathlib import Path
import runpy
import unittest


ROOT = Path(__file__).resolve().parents[1]
fixture = runpy.run_path(str(ROOT / "hol/comparison_fixture.py"))
FACTS = runpy.run_path(str(ROOT / "benchmarks/factbench.py"))
replace = runpy.run_path(str(ROOT / "hol/test_guidance.py"))["replacements"]
require = FACTS["require"]
WRONG = "f" * 64


def full(data):
    require(data["passed"] is True and data["config"] == FACTS["common"]["settings"](False),
            "missing full performance comparison")


def driver(name):
    return runpy.run_path(str(ROOT / "benchmarks" / name / "compare.py"))


class GuidedRuntime(unittest.TestCase):
    def check(self, name, native=None):
        suite = driver(name)
        path = fixture["directory"](self)
        evidence = json.loads((ROOT / "hol/fixtures" / (name + ".json")).read_bytes())
        tested = evidence["narrow" if name == "conversions" else name]

        counts = {"conversions": (98, 98), "samples": (98, 112), "decisions": (112, 128)}
        anchors = tested if native else {"code": tested["code"]}
        data = fixture["comparison"](path, suite, anchors, counts[name], *([native] if native else []))

        def validate():
            full(data)
            require(data["suite"].get("native") == native and data["receipts"]["pel"]["body_sha256"] == tested["code"],
                    "different machine code or native lane")
            if name == "decisions":
                require(data["receipts"]["previous"]["body_sha256"] == tested["baseline"], "different control image")
            suite["validate"](path, data)

        validate()
        symbol = next(iter(tested["code"]))
        replace(self, data, {
            "config quick": True,
            "inputs policies pel": WRONG,
            "suite modes pel": "unchecked",
            "receipts pel body_sha256 " + symbol: WRONG,
            "host cflags": [],
            "rounds 0 0 order": [],
            "rounds 0 0 rows pel calibrated": 0,
        }, validate)
        return data

    def test_signed_conversions(self):
        self.check("conversions")

    def test_signed_layouts(self):
        self.check("samples")

    def test_decisions_native_contracts(self):
        a, b = [self.check("decisions", mode) for mode in ("ordinary", "informed")]
        for field in ("harness", "inputs", "config"):
            self.assertEqual(a[field], b[field])
        for key in ("cpu", "cc", "rustc", "tools", "checkers", "cflags", "rustflags"):
            self.assertEqual(a["host"][key], b["host"][key])
        for lane in FACTS["PROVED"]:
            self.assertEqual(a["images"][lane]["functions"], b["images"][lane]["functions"])
        for lane in ("c", "rust"):
            self.assertNotEqual(a["builds"][lane]["first"]["object_sha256"],
                                b["builds"][lane]["first"]["object_sha256"])


class CopyRuntime(unittest.TestCase):
    def check(self, variant, name):
        suite = driver("forward")
        path = fixture["directory"](self)
        record = json.loads(suite["record"](variant).read_bytes())[suite["PHASES"][variant]][name]
        data = fixture["switches"](path, suite, record, name, variant)

        def validate():
            full(data)
            suite["validate"](path, data, name, variant)

        validate()
        symbol = next(iter(data["receipts"]["pel"]["exports"]))
        replace(self, data, {
            "config builds": 1,
            "config rounds": 1,
            "suite facts pel": "0",
            "inputs policies previous": WRONG,
            "rounds 0 0 order": [],
            "rounds 0 0 rows c calibrated": 0,
            "receipts pel exports " + symbol + " function_sha256": WRONG,
        }, validate)
        return data

    def compare(self, name, first, second):
        a = self.check(first, name)
        b = self.check(second, name)
        for field in ("harness", "config"):
            self.assertEqual(a[field], b[field])
        for lane in ("c", "rust"):
            self.assertEqual(a["images"][lane]["functions"], b["images"][lane]["functions"])
        self.assertEqual(a["receipts"]["pel"]["body_sha256"], b["receipts"]["previous"]["body_sha256"])

    def test_reserve(self):
        self.check("forward", "reserve")

    def test_rows(self):
        self.compare("rows", "forward", "transfer")

    def test_entries(self):
        self.compare("entries", "transfer", "auto")


if __name__ == "__main__":
    unittest.main()
