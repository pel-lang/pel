import copy
import json
from pathlib import Path
import runpy
import unittest


ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(str(ROOT / "hol/lendcheck.py"))
RT = runpy.run_path(str(ROOT / "hol/roundtrip.py"))
replace = runpy.run_path(str(ROOT / "hol/test_guidance.py"))["replacements"]


class SliceBoundary(unittest.TestCase):
    def translated(self, name, inputs, reads, base, size, stride):
        source = (ROOT / f"examples/lendlib/{name}.pel").read_text()
        head = RT["read_source"]([source])[0][name]
        template = (ROOT / "pel/src/pairentry.thy").read_text()
        program = "theorem program_machine_code: stack R W r 32 proof\n" + template
        returned = rf"a + sq_at u 0 <= r {size} /\ k 1 = sq_at u 0 /\ k 0 = r {base} + {stride} * a"
        for key, value in dict(FRAME="64", INPUTS=inputs, READS=" " + reads, BOUND_VALUE="", COUNT="1", RETURNS=returned).items():
            program = program.replace("@" + key + "@", value)
        return program, head

    def span(self, base, wide):
        width, limit = ("8 * ", 1 << 60) if wide else ("", 1 << 63)
        size = f"{width}r {base + 1}"
        return (rf"/\ r {base} + {size} < WORD /\ r {base + 1} < {limit} /\ "
                rf"(!x. r {base} <= x /\ x < r {base} + {size} ==> R x /\ ~(r 31 <= x + 64 /\ x < r 31))")

    def test_mutable_source(self):
        byte = r"(sq_of (r {}) (view r h {}))"
        word = r"(sq_of (r {}) (\i. load 8 h (r {} + 8 * i)))"
        own = lambda base, wide: self.span(base, wide).replace("R x /\\ ~", "R x /\\ W x /\\ ~")
        apart = r"/\ (!i j. i < r 3 ==> j < 8 * r 1 ==> ~(r 2 + i = r 0 + j))"
        cases = [("span", "(r 0) " + byte.format(2, 1) + " (r 3)", own(1, False), 1, 1, "h1 (r 1 + i)", "r 2"),
                 ("room", word.format(1, 0) + " (r 2)", own(0, True), 0, 8, "load 8 h1 (r 0 + 8 * i)", "8 * r 1"),
                 ("stamp", word.format(1, 0) + " " + byte.format(3, 2) + " (r 4) (r 5)",
                  self.span(0, True) + " " + own(2, False) + " " + apart, 2, 1, "h1 (r 2 + i)", "r 3")]
        template = (ROOT / "pel/src/mutpair.thy").read_text()
        for name, inputs, reads, base, stride, cell, size in cases:
            source = (ROOT / f"examples/lendlib/{name}.pel").read_text()
            head = RT["read_source"]([source])[0][name]
            program = "theorem program_machine_code: stack R W r 32 proof\n" + template
            returned = rf"a + sq_at u 0 <= r {base + 1} /\ k 1 = sq_at u 0 /\ k 0 = r {base} + {stride} * a"
            for key, value in dict(FRAME="64", INPUTS=inputs, READS=" " + reads, BOUND_VALUE="", COUNT="1", RETURNS=returned,
                                   SIZE=str(base + 1), CELL1=cell, SRC=rf"r {base} <= x /\ x < r {base} + {size}").items():
                program = program.replace("@" + key + "@", value)
            check = RT["result_entry"]
            check(program, head)
            edits = [("R x /\\ W x /\\ ~", "R x /\\ ~"),
                     (f"sq_len t = r {base + 1} /\\", ""),
                     (f"(!i. i < r {base + 1} ==> {cell} = sq_at t i) /\\", ""),
                     (f"{cell} = sq_at t i", f"{cell.replace('h1', 'h')} = sq_at t i"),
                     (f" /\\ ~(r {base} <= x /\\ x < r {base} + {size}) ==> h1 x = h x", " ==> h1 x = h x"),
                     (f"x < r {base} + {size}) ==> h1 x", f"x < r {base}) ==> h1 x"),
                     ("(?v t u a.", "(?v u t a."),
                     (f"k 0 = r {base} + {stride} * a", f"k 0 = r {base} + {9 - stride} * a")]
            if name == "stamp":
                edits += [(" " + apart, ""), ("j < 8 * r 1 ==>", "j < r 1 ==>")]
            for old, new in edits:
                with self.subTest(name=name, edit=old):
                    mutated = program.replace(old, new)
                    self.assertNotEqual(mutated, program)
                    with self.assertRaises(RT["No"]):
                        check(mutated, head)
            for param in ((head["params"][-1][0].replace("_mut", "_ref"), "&mut [u64]"), ("pel__loan_3_mut", "&mut [u64]")):
                wrong = copy.deepcopy(head)
                wrong["params"][-1] = param
                with self.subTest(name=name, slot=param), self.assertRaises(RT["No"]):
                    check(program, wrong)

    def test_pointer_source_and_stride(self):
        byte = r"(sq_of (r {}) (view r h {}))"
        word = r"(sq_of (r {}) (\i. load 8 h (r {} + 8 * i)))"
        cases = [("tail", byte.format(1, 0) + " (r 2)", self.span(0, False), 0, 1, 1),
                 ("words", word.format(1, 0) + " (r 2)", self.span(0, True), 0, 1, 8),
                 ("field", "(r 0) " + byte.format(2, 1) + " (r 3)", self.span(1, False), 1, 2, 1),
                 ("clip", word.format(1, 0) + " " + byte.format(3, 2) + " (r 4)",
                  self.span(0, True) + " " + self.span(2, False), 2, 3, 1)]
        for name, inputs, reads, base, size, stride in cases:
            program, head = self.translated(name, inputs, reads, base, size, stride)
            check = RT["result_entry"]
            check(program, head)
            for old, new in [
                    ("theorem duo_machine_code:", "theorem other_entry:"),
                    (f"k 0 = r {base} + {stride} * a", f"k 0 = r {base} + {9 - stride} * a"),
                    (f"k 0 = r {base} +", f"k 0 = r {base + 1} +"),
                    (f"k 0 = r {base} + {stride} * a", "k 0 = a"),
                    ("k 1 = sq_at u 0", "k 1 = a"),
                    (f"<= r {size}", f"<= r {size} + 1"),
                    (f"a + sq_at u 0 <= r {size} /\\", ""),
                    ("sq_len u = 1", "sq_len u = 2"),
                    ("sq_len v = 1", "sq_len v = 0"),
                    ("W p (p + duo_size)", "R p (p + duo_size)"),
                    ("x + 64", "x + 48")]:
                with self.subTest(name=name, edit=old):
                    mutated = program.replace(old, new)
                    self.assertNotEqual(mutated, program)
                    with self.assertRaises(RT["No"]):
                        check(mutated, head)
            for param in (("pel__loan_4_ref", "&mut [u64]"), ("pel__outcome_payload", "&mut [u64]"),
                          (head["params"][-1][0], "&[u64]"), ("user", "&mut [u64]")):
                wrong = copy.deepcopy(head)
                wrong["params"][-1] = param
                with self.subTest(name=name, slot=param), self.assertRaises(RT["No"]):
                    check(program, wrong)

    def test_approved_signature(self):
        result = CHECK["F"]["slice_result"]
        self.assertEqual(CHECK["PAIRS"]["lendlib_field"], "&[u8] (from argument 2, pointer, length)")
        self.assertEqual(CHECK["PAIRS"]["lendlib_words"], "&[u64] (from argument 1, pointer, length)")
        for params, output in [(["usize", "&mut [u64]"], "pel__loan_0_ref"), (["&[u8]", "&mut [u64]"], "pel__loan_1_ref"),
                               (["&[u8]", "&mut [u64]"], "pel__loan_0_mut"), (["&[u8]", "&mut [u64]"], "pel__outcome_payload"),
                               (["&mut [u8]", "&mut [u64]"], "pel__loan_0_ref")]:
            with self.subTest(output=output), self.assertRaises(ValueError):
                result(params, output)

    def verify(self):
        return CHECK["release_lendlib"](ROOT, self.data, self.data["receiver_log"])

    def test_receipt(self):
        self.data = json.loads((ROOT / "experiments/devloop/lendlib-m111.json").read_bytes())
        summary = self.verify()
        self.assertEqual((summary["exports"], summary["rejections"]), (10, 42))
        bad = "0" * 64
        replace(self, self.data, {
            "lendlib verified functions lendlib_words proofs program": bad,
            "lendlib verified functions lendlib_field proofs before__pel_u8_body": bad,
            "lendlib verified functions lendlib_field proofs crop__pel_u8_body": bad,
            "lendlib verified exports lendlib_clip stack_bytes": 0,
            "lendlib verified proof_sets go": bad,
            "lendlib packages slicefns crop.pel": bad,
            "lendlib failed_obligations start": bad,
            "lendlib rejected source": bad,
            "lendlib verified functions lendlib_stamp proofs program": bad,
            "lendlib verified exports lendlib_room stack_bytes": 0,
            "lendlib failed_obligations spill": bad,
            "lendlib rejected owner": bad,
            "receiver_log": "",
        }, self.verify)


if __name__ == "__main__":
    unittest.main()
