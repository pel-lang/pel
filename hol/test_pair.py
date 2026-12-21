import copy
import json
from pathlib import Path
import runpy
import unittest


ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(str(ROOT / "hol/paircheck.py"))
RT = runpy.run_path(str(ROOT / "hol/roundtrip.py"))
replace = runpy.run_path(str(ROOT / "hol/test_guidance.py"))["replacements"]


class ResultBoundary(unittest.TestCase):
    def translated(self, width, bound):
        source = (ROOT / "examples/pairlib/checked_add.pel").read_text()
        head = RT["read_source"]([source.replace("Result<usize,", f"Result<{width},")])[0]["checked_add"]
        template = (ROOT / "pel/src/pairentry.thy").read_text()
        program = "theorem program_machine_code: stack R W r 32 proof\n" + template
        for key, value in dict(FRAME="64", INPUTS="(r 0) (r 1) (r 2)", READS="", BOUND_VALUE=bound, COUNT="2",
                                RETURNS=r"k 1 <= 1 /\ k 1 = sq_at u 0 /\ k 0 = (if sq_at u 0 = 0 then a else sq_at u 1)").items():
            program = program.replace("@" + key + "@", value)
        return program, head

    def test_width_and_outcome(self):
        for ty, limit in (("usize", ""), ("u8", "256"), ("u16", "65536"), ("u32", "4294967296"), ("u64", "WORD")):
            bound = rf" /\ a < {limit}" if limit else ""
            program, head = self.translated(ty, bound)
            check = RT["result_entry"]
            check(program, head)
            for old, new in [
                    ("theorem duo_machine_code:", "theorem other_entry:"),
                    ("k 1 = sq_at u 0", "k 1 = sq_at u 1"),
                    ("k 1 <= 1", "k 1 <= 2"),
                    ("then a else sq_at u 1", "then sq_at u 1 else a"),
                    ("x + 64", "x + 48"),
                    ("W p (p + duo_size)", "R p (p + duo_size)"),
                    ("pel_main_requires (r 0)", "pel_main_requires (r 1)"),
                    ("pel_main_ensures (r 0)", "pel_main_ensures (r 1)"),
                    ("sq_len u = 2", "sq_len u = 1"),
                    ("sq_len v = 2", "sq_len v = 3"),
                    ("v u a" + bound + " /\\", "v u a" + ("" if bound else r" /\ a < 65536") + " /\\")]:
                with self.subTest(ty=ty, edit=old):
                    mutated = program.replace(old, new)
                    self.assertNotEqual(mutated, program)
                    with self.assertRaises(RT["No"]):
                        check(mutated, head)
            for i, param in ((2, ("arg", "u64")), (3, ("user", "&mut [u64]")), (3, ("pel__outcome_payload", "&[u64]"))):
                wrong = copy.deepcopy(head)
                wrong["params"][i] = param
                with self.assertRaises(RT["No"]):
                    check(program, wrong)

    def verify(self):
        return CHECK["release_pairlib"](ROOT, self.data, self.data["receiver_log"])

    def test_receipt(self):
        self.data = json.loads((ROOT / "experiments/devloop/pairlib-m111.json").read_bytes())
        summary = self.verify()
        self.assertEqual((summary["exports"], summary["rejections"]), (6, 25))
        bad = "0" * 64
        replace(self, self.data, {
            "pairlib verified functions pairlib_lookup proofs program": bad,
            "pairlib verified functions pairlib_extent proofs try_number__pel_u32_body": bad,
            "pairlib verified functions pairlib_read_or proofs read_be32_body": bad,
            "pairlib verified exports pairlib_checked_add stack_bytes": 0,
            "pairlib verified proof_sets go": bad,
            "pairlib packages integers take_be32.pel": bad,
            "pairlib rejected narrow": bad,
            "receiver_log": "",
        }, self.verify)


if __name__ == "__main__":
    unittest.main()
