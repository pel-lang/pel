import json
from pathlib import Path
import runpy
import unittest


ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(str(ROOT / "hol/rangecheck.py"))
RT = runpy.run_path(str(ROOT / "hol/roundtrip.py"))
replace = runpy.run_path(str(ROOT / "hol/test_guidance.py"))["replacements"]


class ReturnedRange(unittest.TestCase):
    def read(self, name, edits=()):
        text = (ROOT / f"examples/slicefns/{name}.pel").read_text()
        for old, new in edits:
            self.assertIn(old, text)
            text = text.replace(old, new)
        return RT["read_source"]([text])[0][name]

    def test_source_permission_and_bounds(self):
        for name, origin, access in [("before", 0, "ref"), ("window", 1, "mut"), ("fit", 1, "ref"), ("crop", 0, "ref")]:
            with self.subTest(name=name):
                header = self.read(name)
                slot = f"pel__loan_{origin}_{access}"
                size = ("idx", ("var", slot), ("num", 0))
                offset = ("var", "part")
                self.assertEqual(header["result"], ("part", "usize"))
                self.assertEqual(header["params"][-1], (slot, "& mut [ u64 ]"))
                self.assertEqual(header["requires"][-1], ("bin", "==", ("len", ("var", slot)), ("num", 1)))
                self.assertEqual(header["ensures"][-1],
                                 ("bin", "<=", ("bin", "+", offset, size), ("len", ("var", "s"))))
                self.assertIn(repr(size), repr(header["ensures"][:-1]))
        for name, old, new in [
                ("fit", "'b [A]", "'a [A]"),
                ("fit", "part: &'a [B]", "part: &'c [B]"),
                ("fit", "part: &'a [B]", "part: &'a [A]"),
                ("window", "s: &'a mut", "s: &'a"),
                ("window", "requires start", "requires part.len()"),
                ("slot", "s: &'a mut", "s: &'a"),
                ("take", "Result<&'a [T]", "Result<&'b [T]"),
                ("take", "[T], usize>", "[T], u8>"),
                ("take", "part.offset()", "part.value()"),
                ("take", "part.is_ok()", "s.is_ok()"),
                ("crop", "part.len() == 0", "part == 0"),
                ("crop", "i: usize", "pel__loan_0_ref: usize")]:
            with self.subTest(edit=new):
                try:
                    header = self.read(name, [(old, new)])
                except RT["No"]:
                    continue
                self.assertIn("error", header)

    def test_fallible_range(self):
        for name, access in [("take", "ref"), ("slot", "mut")]:
            with self.subTest(name=name):
                header = self.read(name)
                slot = "pel__loan_0_try" + access
                payload = "pel__outcome_payload"
                zero, one = ("num", 0), ("num", 1)
                size = ("idx", ("var", slot), zero)
                tag = ("idx", ("var", payload), zero)
                code = ("idx", ("var", payload), one)
                ok = ("bin", "==", tag, zero)
                offset = ("var", "part")
                inside = ("bin", "<=", ("bin", "+", offset, size), ("len", ("var", "s")))
                self.assertEqual(header["result"], ("part", "usize"))
                self.assertEqual(header["params"][-2:], [(payload, "& mut [ u64 ]"), (slot, "& mut [ u64 ]")])
                self.assertEqual(header["requires"][-2:], [
                    ("bin", "==", ("len", ("var", slot)), one),
                    ("bin", "==", ("len", ("var", payload)), ("num", 2)),
                ])
                self.assertEqual(header["ensures"][-5:], [
                    ("bin", "==>", ok, inside),
                    ("bin", "==>", ("not", ok), ("bin", "==", size, zero)),
                    ("bin", "<=", tag, one),
                    ("bin", "==>", ok, ("bin", "==", code, zero)),
                    ("bin", "==>", ("not", ok), ("bin", "==", offset, zero)),
                ])

    def test_export_coverage(self):
        manifest = json.loads((ROOT / "examples/rangelib/pel.lib.json").read_bytes())
        policy = json.loads((ROOT / "hol/clients/rangelib.policy").read_bytes())
        names = [manifest["name"] + "_" + name for name in manifest["exports"]]
        self.assertEqual(names, list(policy["exports"]))
        self.assertEqual(set(names), CHECK["SPECS"].keys())
        self.assertEqual(set(names), CHECK["CALLS"].keys())
        self.assertEqual({k: v["result"] for k, v in policy["exports"].items() if "result" in v}, CHECK["PAIRS"])

    def verify(self):
        return CHECK["release_rangelib"](ROOT, self.data, self.data["receiver_log"])

    def test_receipt(self):
        self.data = json.loads((ROOT / "experiments/devloop/rangelib-m110.json").read_bytes())
        summary = self.verify()
        self.assertEqual((summary["exports"], summary["rejections"]), (9, 32))
        bad = "0" * 64
        replace(self, self.data, {
            "rangelib verified functions rangelib_lookup proofs program": bad,
            "rangelib verified functions rangelib_replace proofs before__pel_u8_body": bad,
            "rangelib verified functions rangelib_replace proofs window__pel_u8_body": bad,
            "rangelib verified functions rangelib_first proofs fit__pel_u8_u64_face": bad,
            "rangelib verified functions rangelib_peek proofs take__pel_u64_body": bad,
            "rangelib verified functions rangelib_store proofs slot__pel_u64_body": bad,
            "rangelib verified exports rangelib_change64 stack_bytes": 0,
            "rangelib verified proof_sets py": bad,
            "rangelib packages slicefns before.pel": bad,
            "rangelib packages slicefns take.pel": bad,
            "rangelib packages slicefns slot.pel": bad,
            "rangelib failed_obligations nested": bad,
            "rangelib failed_obligations peek_value": bad,
            "rangelib failed_obligations store_value": bad,
            "receiver_log": "",
        }, self.verify)


if __name__ == "__main__":
    unittest.main()
