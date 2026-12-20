import copy
import json
from pathlib import Path
import runpy
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(str(ROOT / "hol/stackargscheck.py"))
RT = runpy.run_path(str(ROOT / "hol/roundtrip.py"))
replace = runpy.run_path(str(ROOT / "hol/test_guidance.py"))["replacements"]


class InternalCalls(unittest.TestCase):
    def verify(self):
        return CHECK["release_stackargs"](ROOT, self.data, self.data["receiver_log"])

    def test_mixed_width_repeated_and_owner_calls(self):
        self.data = json.loads((ROOT / "experiments/devloop/stackargs-m111.json").read_bytes())
        report = self.verify()
        self.assertEqual((report["exports"], report["rejections"]), (7, 23))
        bad = "0" * 64
        replace(self, self.data, {
            "stackargs verified functions stackargs_choose8 proofs gather_at__pel_u8_body": bad,
            "stackargs verified functions stackargs_choose64 proofs append__pel_u64_facts": bad,
            "stackargs verified functions stackargs_place8 proofs place_pair__pel_u8_body": bad,
            "stackargs verified functions stackargs_roundtrip proofs weighted_body": bad,
            "stackargs verified linked 1 sha256": bad,
            "stackargs verified code stackargs_flags": bad,
            "stackargs packages checked get_at.pel": bad,
            "stackargs packages fallible append.pel": bad,
            "linux_receivers 0 linked": 3,
        }, self.verify)
        self.data["commands"] = [c for c in self.data["commands"] if c["name"] != "stackargs reject second"]
        with self.assertRaises(ValueError):
            self.verify()


class Layout(unittest.TestCase):
    def header(self):
        source = (ROOT / "examples/stackargs/weigh_flags.pel").read_text()
        return RT["header"](RT["Source"](RT["lex"](source)[3:], {}, {}))

    def test_bounds_and_quantifier(self):
        f = self.header()
        g, h = ("var", "g"), ("var", "h")
        f["ensures"].append(("quant", True, "g", ("num", 0), g, ("bin", "<", g, h)))
        self.assertTrue(RT["argument_block"]("weigh_flags", f))
        name = "pel__arguments_words"
        self.assertEqual(f["params"], [(p, "usize") for p in "abcdef"] + [(name, "& [ u64 ]")])
        def word(i):
            return ("idx", ("var", name), ("num", i))
        self.assertEqual(f["requires"][-4], ("bin", "==", ("len", ("var", name)), ("num", 3)))
        for i, n in enumerate((256, 65536, 4294967296)):
            self.assertEqual(f["requires"][-3+i], ("bin", "<", word(i), ("num", n)))
        self.assertEqual(f["ensures"][-1], ("quant", True, "g", ("num", 0),
                         ("cast", word(0), "u8"), ("bin", "<", g, ("cast", word(1), "u16"))))
        self.assertFalse(RT["argument_block"]("weigh_flags", f))

    def test_layout_must_match_both_registers_and_access_mode(self):
        f = self.header()
        self.assertTrue(RT["argument_block"]("weigh_flags", f))
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "weigh_flags_shape.thy"
            layout = "define pel_weigh_flags_pieces x = (Pcons (Wro (r 6) (r 7) s_pel__arguments_words) Pend);"
            path.write_text(layout)
            RT["instance_layout"](d, "weigh_flags", f)
            for before, after in (("Wro", "Wmu"), ("Wro", "Ro"), ("r 6", "r 5"), ("r 7", "r 6"), ("words", "other")):
                path.write_text(layout.replace(before, after))
                with self.assertRaises(RT["No"]):
                    RT["instance_layout"](d, "weigh_flags", f)

    def test_unchanged_calls(self):
        for name, kinds, slots in (("main", (), 9), ("f", ("trust",), 9), ("f", (), 8), ("f", (), 263)):
            f = self.header()
            f.update(kinds=kinds, params=[("p"+str(i), "usize") for i in range(slots)])
            original = copy.deepcopy(f)
            self.assertFalse(RT["argument_block"](name, f))
            self.assertEqual(f, original)


if __name__ == "__main__":
    unittest.main()
