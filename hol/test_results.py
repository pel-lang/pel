import json
from pathlib import Path
import runpy
import unittest


ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(str(ROOT / "hol/resultscheck.py"))
SOURCE = runpy.run_path(str(ROOT / "hol/roundtrip.py"))
replace = runpy.run_path(str(ROOT / "hol/test_guidance.py"))["replacements"]


class ResultContract(unittest.TestCase):
    text = "(x: usize) -> (r: Result<u8, usize>) ensures r.is_ok(), r.error() == x, r.value() == 0 {"

    def parse(self, source):
        return SOURCE["header"](SOURCE["Source"](SOURCE["lex"](source), {}, {}))

    def test_header_has_distinct_success_code_and_value(self):
        for width in ("u8", "u16", "u32", "u64", "usize"):
            with self.subTest(width=width):
                data = self.parse(self.text.replace("u8", width))
                self.assertEqual(data["result"], ("r", width))
                slot = ("var", "pel__outcome_payload")
                zero, one = ("num", 0), ("num", 1)
                tag, code = ("idx", slot, zero), ("idx", slot, one)
                ok = ("bin", "==", tag, zero)
                value = ("bin", "==", ("var", "r"), zero)
                self.assertEqual(data["params"], [("x", "usize"), (slot[1], "& mut [ u64 ]")])
                self.assertEqual(data["requires"], [("bin", "==", ("len", slot), ("num", 2))])
                self.assertEqual(data["ensures"], [
                    ok, ("bin", "==", code, ("var", "x")), value,
                    ("bin", "<=", tag, one), ("bin", "==>", ok, ("bin", "==", code, zero)),
                    ("bin", "==>", ("not", ok), value),
                ])

    def test_generic_headers_require_a_concrete_supported_instance(self):
        headers = "<T>" + self.text.replace("u8,", "T,")
        self.assertEqual(self.parse(headers)["result"], ("r", "T"))
        parser = SOURCE["Source"]
        for width in ("u8", "u16", "u32", "u64", "usize"):
            source = parser(SOURCE["lex"](headers), {}, {}, {"T": width})
            self.assertEqual(SOURCE["header"](source)["result"], ("r", width))
        with self.assertRaises(SOURCE["No"]):
            SOURCE["header"](parser(SOURCE["lex"](headers), {}, {}, {"T": "i32"}))
        with self.assertRaises(SOURCE["No"]):
            self.parse(headers[3:])

    def test_maximum_tracks_the_resolved_payload_type(self):
        src = "<T>(x: usize) -> (r: Result<T, usize>) ensures x <= T::max() ==> r.is_ok() {"
        for bits, width in ((8, "u8"), (16, "u16"), (32, "u32"), (64, "u64"), (64, "usize")):
            p = SOURCE["Source"](SOURCE["lex"](src), {}, {}, {"T": width})
            parsed = SOURCE["header"](p)
            self.assertEqual(parsed["ensures"][0][2], ("bin", "<=", ("var", "x"), ("num", (1 << bits) - 1)))
        for call in ("T::max(x)", "T::maximum()", "T::max(0)"):
            p = SOURCE["Source"](SOURCE["lex"](src.replace("T::max()", call)), {}, {}, {"T": "u16"})
            with self.assertRaises(SOURCE["No"]):
                SOURCE["header"](p)

    def test_observation_belongs_to_the_result(self):
        for a, b in [
            ("u8,", "bool,"), ("usize>", "u8>"), ("r: Result", "x: Result"),
            ("x: usize", "pel__outcome_payload: usize"), ("x: usize", "x: own [u8]"),
            ("r.is_ok()", "x.is_ok()"), ("r.value()", "r"), ("r.value()", "x.value()"),
            ("r.error()", "r.error(1)"), ("ensures", "requires"),
        ]:
            with self.subTest(change=b), self.assertRaises(SOURCE["No"]):
                self.parse(self.text.replace(a, b))


class ResultEvidence(unittest.TestCase):
    def verify(self):
        return CHECK["release_results"](ROOT, self.data, self.data["receiver_log"])

    def test_partial_failure_and_cleanup(self):
        self.data = json.loads((ROOT / "experiments/devloop/results-m110.json").read_bytes())
        report = self.verify()
        self.assertEqual((report["exports"], report["rejections"]), (6, 26))
        bad = "0" * 64
        replace(self, self.data, {
            "results verified functions results_fetch64 proofs get_at__pel_u64_body": bad,
            "results verified functions results_replace8 proofs put_at__pel_u8_facts": bad,
            "results verified functions results_lease64 proofs dispose_body": bad,
            "results verified functions results_lease8 proofs try_claim_body": bad,
            "results verified linked 1 sha256": bad,
            "results verified code results_fetch8": bad,
            "results packages checked copy_at.pel": bad,
            "results packages scopedvalues leased_get.pel": bad,
            "results packages lease dispose.pel": bad,
            "linux_receivers 0 linked": 3,
        }, self.verify)
        self.data["commands"] = [c for c in self.data["commands"] if c["name"] != "results reject leak"]
        with self.assertRaises(ValueError):
            self.verify()


if __name__ == "__main__":
    unittest.main()
