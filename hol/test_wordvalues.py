import json
from pathlib import Path
import runpy
import unittest


ROOT = Path(__file__).resolve().parents[1]
LIB = runpy.run_path(str(ROOT / "hol/library.py"))
CHECK = runpy.run_path(str(ROOT / "hol/wordvaluescheck.py"))
ROUND = runpy.run_path(str(ROOT / "hol/roundtrip.py"))
replace = runpy.run_path(str(ROOT / "hol/test_guidance.py"))["replacements"]


class WordValues(unittest.TestCase):
    def verify(self):
        return CHECK["release_wordvalues"](ROOT, self.data, self.data["receiver_log"])

    def test_replay(self):
        self.data = json.loads((ROOT / "experiments/devloop/wordvalues-m111.json").read_bytes())
        report = self.verify()
        self.assertEqual((report["exports"], report["rejections"]), (5, 17))
        self.assertEqual(report["callbacks"]["Read"], ["readbe", "readle"])
        bad = "0" * 64
        replace(self, self.data, {
            "wordvalues functions wordvalues_readbe proofs values": bad,
            "wordvalues functions wordvalues_writele proofs xprogram": bad,
            "wordvalues functions wordvalues_fits proofs program": bad,
            "wordvalues bindings wordvalues.h": bad,
            "wordvalues bindings wordvalues.rs": bad,
            "wordvalues linked 2 sha256": bad,
            "wordvalues code wordvalues_writebe": bad,
            "wordvalues values_sha256": bad,
            "wordvalues clients rs": bad,
            "wordvalues translations": 0,
            "linux_receivers 0 linked": 7,
        }, self.verify)
        self.data["commands"] = [c for c in self.data["commands"] if c["name"] != "wordvalues reject selector"]
        with self.assertRaises(ValueError):
            self.verify()

    def test_source_signatures(self):
        _, exports, files, *_, values = LIB["library_inputs"](ROOT / "examples/wordvalues")
        self.assertEqual(values["types"]["Reply"], [{"name": "value", "type": "u32"}, {"name": "status", "type": "u32"}])
        self.assertEqual(values["functions"]["writebe"]["parameters"], ["&mut [u8]", "Window", "usize"])
        self.assertIsNone(LIB["value_interface"](files, exports, None))
        with self.assertRaisesRegex(ValueError, "incompatible callback signatures"):
            LIB["value_interface"](files, exports, {"callbacks": {"Mixed": ["readle", "writele"]}})
        broken = dict(files)
        broken["args.peli"] = broken["args.peli"].replace(b"start: usize", b"start: u32")
        with self.assertRaisesRegex(ValueError, "value inputs use word fields"):
            LIB["value_interface"](broken, exports, {})

    def test_variant_payload_keeps_its_type_and_scope(self):
        ctx = dict(after=True, types={"s": "Shape", "item": "Leaf"}, depth=0, mut={"item"},
                   structs={"Point": [("x", "u32")], "Rect": [("lo", "Point")], "Leaf": [("x", "u32")]},
                   enums={"Shape": [("Box", ["Rect"]), ("Dot", ["Point"])]})

        def read(body):
            parser = ROUND["Hol"](ROUND["hlex"](body))
            return ROUND["back"](parser.term(), ctx)

        case = r"spec_Shape_case v_s (\v_item. spec_Point_x (spec_Rect_lo v_item)) (\v_item. spec_Point_x v_item)"
        tree = read(case)
        self.assertEqual(tree[2][0][2], ("var", "_1_0.lo.x"))
        self.assertEqual(tree[2][1][2], ("var", "_1_0.x"))
        self.assertNotEqual(read(case.replace("Point_x", "Leaf_x")), tree)
        self.assertNotEqual(read(case.replace("Rect_lo", "Leaf_lo")), tree)
        self.assertEqual(read("spec_Leaf_x v_item"), ("old", "item.x"))
        self.assertEqual(ctx["types"], {"s": "Shape", "item": "Leaf"})
        outer = r"spec_Shape_case v_s (\v_item. " + case + r") (\v_item. spec_Point_x v_item)"
        self.assertEqual(read(outer)[2][0][2][2][0][2], ("var", "_2_0.lo.x"))

    def test_result_reconstruction(self):
        fields = [("value", "u32"), ("status", "u32")]
        structs = {"Reply": fields, "Other": fields, "Wrapper": [("reply", "Reply")]}
        ctx = dict(after=True, result=("r", "Reply"), structs=structs, enums={}, types={"r": "Reply"}, mut=set())
        x = ("id", "v_r")

        def call(name, *args):
            return ("app", ("id", name), list(args))

        def decode(lo, hi, reverse=False):
            parts = [call("MOD", x, ("num", 1 << lo)), call("DIV", x, ("num", 1 << hi))]
            return call("dec_Reply", *(parts[::-1] if reverse else parts))

        want = ("var", "r.status")
        for lo, hi, rev in ((32, 32, False), (16, 32, False), (32, 16, False), (32, 32, True)):
            actual = ROUND["back"](call("spec_Reply_status", decode(lo, hi, rev)), ctx)
            self.assertEqual(actual == want, lo == hi == 32 and not rev)
        self.assertNotEqual(ROUND["back"](call("spec_Other_status", decode(32, 32)), ctx), want)
        self.assertIsNone(ROUND["packed"]("r", "Wrapper", ctx))
        ctx["after"] = False
        self.assertNotEqual(ROUND["back"](call("spec_Reply_status", decode(32, 32)), ctx), want)


if __name__ == "__main__":
    unittest.main()
