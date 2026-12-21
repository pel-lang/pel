import json
from pathlib import Path
import runpy
import unittest


ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(str(ROOT / "hol/dispatchcheck.py"))
replace = runpy.run_path(str(ROOT / "hol/test_guidance.py"))["replacements"]


class Dispatch(unittest.TestCase):
    def verify(self):
        return CHECK["release_dispatch"](ROOT, self.data, self.data["receiver_log"])

    def test_selector_and_contract_evidence(self):
        self.data = json.loads((ROOT / "experiments/devloop/dispatch-m111.json").read_bytes())
        report = self.verify()
        self.assertEqual((report["exports"], report["rejections"]), (2, 10))
        bad = "0" * 64
        replace(self, self.data, {
            "dispatch verified functions dispatch_classify proofs same_body": bad,
            "dispatch verified functions dispatch_save8 proofs replace_at__pel_u8_body": bad,
            "dispatch verified linked 2 sha256": bad,
            "dispatch verified code dispatch_classify": bad,
            "dispatch package update.pel": bad,
            "linux_receivers 0 linked": 3,
        }, self.verify)
        self.data["commands"] = [c for c in self.data["commands"] if c["name"] != "dispatch reject dispatch_save8-selector"]
        with self.assertRaises(ValueError):
            self.verify()

    def test_reject_wrong_register_or_route_count(self):
        code = b"".join(word.to_bytes(4, "little") for word in
                        [0xd2800008, 0xd63f03a0, 0xd2800028, 0xd63f03a0, 0xb4000068, 0xd1000508, 0x14000002])
        changes = dict(CHECK["mutations"](code, 2))
        self.assertEqual(set(changes), {"argument", "selector", "decrement"})
        for other in [*changes.values(), code[:-1], code[:-4], code[:8] + code]:
            with self.assertRaises(ValueError):
                CHECK["routes"](other, 2)


if __name__ == "__main__":
    unittest.main()
