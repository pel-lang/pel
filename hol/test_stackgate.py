import copy
import json
from pathlib import Path
import runpy
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(str(ROOT / "hol/stackgatecheck.py"))
RT = runpy.run_path(str(ROOT / "hol/roundtrip.py"))
replace = runpy.run_path(str(ROOT / "hol/test_guidance.py"))["replacements"]


class StackArguments(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.root = Path(work.name)
        self.script = self.root / "program.thy"
        self.template = (ROOT / "pel/src/stackentry.thy").read_text()

    def signature(self, n):
        signature = dict(params=[("a" + str(i), "usize") for i in range(n)], result=("r", "usize"),
                         kinds=["pub"], requires=[], ensures=[], extra=[], measure=None)
        program = self.template.replace("@NEED@", "16").replace("@FRAME@", "48")
        self.script.write_text(program.replace("@COUNT@", str(n - 6)).replace("@TAIL@", str(n - 8)))
        return signature

    def test_register_boundary_and_last_word(self):
        for n in (9, 10, 12, 16, 20, 262):
            f = self.signature(n)
            self.assertTrue(RT["stack_entry"](self.root, f))
            f["ensures"] = [("var", "a" + str(i)) for i in range(n)]
            self.assertTrue(RT["argument_block"]("main", f, native=True))
            self.assertEqual(f["params"][-1], ("pel__arguments_words", "& [ u64 ]"))
            for i, arg in enumerate(f["ensures"]):
                expected = ("var", "a" + str(i)) if i < 6 else (
                    "idx", ("var", "pel__arguments_words"), ("num", i - 6))
                self.assertEqual(arg, expected)
            self.assertEqual(f["requires"], [("bin", "==", ("len", ("var", "pel__arguments_words")), ("num", n - 6))])
        for n in (8, 263):
            with self.assertRaises(RT["No"]):
                RT["stack_entry"](self.root, self.signature(n))

    def test_wrong_layout_and_permissions(self):
        header = self.signature(12)
        program = self.script.read_text()
        for old, new in (
            ("sq_of 6", "sq_of 5"), ("then r 6", "then r 7"), ("then r 7", "then r 6"),
            ("load 8 h", "load 4 h"), ("DIFF i 2", "DIFF i 1"), ("8 * DIFF", "4 * DIFF"),
            ("r 31 + 8 * 4", "r 31 + 8 * 3"), ("==> R x)", "==> W x)"),
            ("theorem stackgate_machine_code:", "theorem program_machine_code:"),
            ("(stackgate_args r h) (k 0)", "(stackgate_args k h) (k 0)"),
        ):
            with self.subTest(old=old):
                self.assertIn(old, program)
                self.script.write_text(program.replace(old, new))
                with self.assertRaises(RT["No"]):
                    RT["stack_entry"](self.root, header)
        self.script.write_text(program)
        for width in ("i32", "u32", "u64", "& [ u64 ]", "& mut [ u8 ]"):
            f = copy.deepcopy(header)
            f["params"][7] = ("a7", width)
            with self.assertRaises(RT["No"]):
                RT["stack_entry"](self.root, f)

    def verify(self):
        return CHECK["release_stackgate"](ROOT, self.data, self.data["receiver_log"])

    def test_retained_library(self):
        self.data = json.loads((ROOT / "experiments/devloop/stackgate-m111.json").read_bytes())
        report = self.verify()
        self.assertEqual((report["exports"], report["rejections"]), (5, 19))
        bad = "0" * 64
        replace(self, self.data, {
            "stackgate verified functions stackgate_border proofs main_face": bad,
            "stackgate verified functions stackgate_exchange proofs stripe_body": bad,
            "stackgate verified functions stackgate_offset proofs adjust_body": bad,
            "stackgate verified exports stackgate_stripe stack_bytes": 0,
            "stackgate verified linked 1 sha256": bad,
            "stackgate verified proof_sets py": bad,
            "stackgate rejected more": bad,
            "receiver_log": "",
        }, self.verify)


if __name__ == "__main__":
    unittest.main()
