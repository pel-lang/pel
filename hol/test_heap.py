import json
from pathlib import Path
import runpy
import unittest


ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(str(ROOT / "hol/heapcheck.py"))
byte_argument = runpy.run_path(str(ROOT / "hol/roundtrip.py"))["byte_argument"]
replace = runpy.run_path(str(ROOT / "hol/test_guidance.py"))["replacements"]


class Heap(unittest.TestCase):
    def verify(self):
        return CHECK["release_heap"](ROOT, self.data, self.data["receiver_log"])

    def test_ledger_and_clients(self):
        self.data = json.loads((ROOT / "experiments/devloop/heap-m112.json").read_bytes())
        report = self.verify()
        self.assertEqual((report["exports"], report["rejections"]), (11, 20))
        bad = "0" * 64
        replace(self, self.data, {
            "heap verified functions heap_release proofs inspect_body": bad,
            "heap verified functions heap_allocate proofs vocab_ledger": bad,
            "heap verified functions heap_resize64 proofs renew_body": bad,
            "heap verified linked 2 sha256": bad,
            "heap verified code heap_resize8": bad,
            "heap packages firstfit find_run.pel": bad,
            "heap packages blocks ledger.peli": bad,
            "linux_receivers 0 linked": 3,
        }, self.verify)
        self.data["commands"] = [c for c in self.data["commands"] if c["name"] != "heap reject stale"]
        with self.assertRaises(ValueError):
            self.verify()

    def test_byte_argument(self):
        params = [("tags", "&[u64]"), ("data", "&mut [u8]")]
        req = ("bin", "<=", ("var", "a"), ("var", "b"))
        guard = ("bin", "<", ("var", "x"), ("num", 256))
        fns = {"main": dict(params=params + [("x", "usize")], requires=[req, guard]),
               "put": dict(params=params + [("x", "u8")], requires=[req])}
        claim = "(v_a <= v_b)"
        both = claim + " /\\ (v_x < 256)"
        found = {"main": {"requires": ("args", both)}, "put": {"requires": ("args", claim)}}
        split = " (!i j. i < 8 * r 1 ==> j < r 3 ==> ~(r 0 + i = r 2 + j)) /\\"
        marker = " r 4 < 256 /\\"
        logical = split + "\n    pel_main_call "
        shape = marker + logical, logical

        def valid(code, source=logical):
            return byte_argument(found, fns, "put", (code + "\n  " + claim + ";", source + "\n  " + both + ";"), shape)

        self.assertTrue(valid(marker + logical))
        self.assertTrue(valid(split + marker + "\n    pel_main_call "))
        for invalid in [logical, marker * 2 + logical, marker.replace("4", "5") + logical,
                        marker.replace("256", "255") + logical, marker + logical.replace("r 2", "r 0")]:
            self.assertFalse(valid(invalid))
        for other in [split.replace("==>", "<=>"), " extra /\\", split.replace("8 *", "16 *")]:
            self.assertFalse(valid(marker + other + logical, other + logical))
        fns["main"]["requires"][1] = req
        self.assertFalse(valid(marker + logical))


if __name__ == "__main__":
    unittest.main()
