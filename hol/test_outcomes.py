import json
from pathlib import Path
import runpy
import unittest


ROOT = Path(__file__).resolve().parents[1]
ROUNDTRIP = runpy.run_path(str(ROOT / "hol/roundtrip.py"))
replace = runpy.run_path(str(ROOT / "hol/test_guidance.py"))["replacements"]
BAD = "0" * 64


class Signature(unittest.TestCase):
    source = "(b: own [u8], x: usize) -> (r: Result<own b, usize>) ensures r.is_ok(), r.error() == x {"

    def parse(self, text):
        return ROUNDTRIP["header"](ROUNDTRIP["Source"](ROUNDTRIP["lex"](text), {}, {}))

    def test_separate_status_and_code(self):
        data = self.parse(self.source)
        self.assertEqual(data["result"], ("pel__give_b", "usize"))
        slot = ("var", "pel__outcome_status")
        zero, one = ("num", 0), ("num", 1)
        tag, code = ("idx", slot, zero), ("idx", slot, one)
        ok = ("bin", "==", tag, zero)
        self.assertEqual(data["params"][-1], (slot[1], "& mut [ u64 ]"))
        self.assertEqual(data["requires"][0], ("bin", "==", ("len", slot), ("num", 2)))
        self.assertEqual(data["ensures"][:4], [
            ok, ("bin", "==", code, ("var", "x")), ("bin", "<=", tag, one),
            ("bin", "==>", ok, ("bin", "==", code, zero)),
        ])

    def test_reject_wrong_owner_and_reserved_slots(self):
        for a, b in [
            ("own b,", "own x,"),
            ("own [u8]", "&mut own [u8]"),
            ("x: usize", "pel__outcome_slot_1: usize"),
            ("r: Result", "x: Result"),
            ("r.error()", "b.error()"),
            ("r.is_ok()", "r.is_ok(1)"),
            ("usize>", "u8>"),
        ]:
            with self.subTest(change=b), self.assertRaises(ROUNDTRIP["No"]):
                self.parse(self.source.replace(a, b))


class Evidence(unittest.TestCase):
    def setUp(self):
        self.files = {}
        for name in ("outcomes", "scoped"):
            self.files[name] = json.loads((ROOT / f"experiments/devloop/{name}-m110.json").read_bytes())

    def verify(self, name):
        source = "outcome" if name == "outcomes" else name
        check = runpy.run_path(str(ROOT / "hol" / (source + "check.py")))["release_" + name]
        data = self.files[name]
        return check(ROOT, data, data["receiver_log"])

    def test_checked_packages(self):
        for name, count, denied in [("outcomes", 3, 19), ("scoped", 4, 15)]:
            result = self.verify(name)
            self.assertEqual((result["exports"], result["rejections"]), (count, denied))
        self.assertEqual(self.files["outcomes"]["outcomes"]["package"], self.files["scoped"]["scoped"]["package"])

    def test_reused_proof_and_images(self):
        replace(self, self.files["outcomes"], {
            "outcomes package update.pel": BAD,
            "outcomes verified functions outcomes_save8 proofs update__pel_u8_body": BAD,
            "outcomes verified functions outcomes_offer64 proofs append__pel_u64_body": BAD,
            "outcomes verified code outcomes_change8": BAD,
            "outcomes verified linked 1 sha256": BAD,
        }, lambda: self.verify("outcomes"))
        replace(self, self.files["scoped"], {
            "scoped package update.pel": BAD,
            "scoped verified functions scoped_dispatch proofs update__pel_u8_body": BAD,
            "scoped verified linked 0 sha256": BAD,
            "scoped invalid loop": "wrong diagnostic",
            "scoped images rejected skip_length": BAD,
        }, lambda: self.verify("scoped"))

    def test_rejections_and_clients(self):
        for name in self.files:
            data = self.files[name]
            i = next(i for i, c in enumerate(data["commands"]) if c.get("rejection"))
            j = next(j for j, g in enumerate(data["linux_receivers"]) if g["phase"] == name)
            replace(self, data, {
                f"commands {i} rejection": "unrelated",
                f"commands {i} status": 0,
                f"linux_receivers {j} exports": 0,
                f"linux_receivers {j} images 0": BAD,
                "receiver_log": "",
            }, lambda: self.verify(name))


if __name__ == "__main__":
    unittest.main()
