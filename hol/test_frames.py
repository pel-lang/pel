from copy import deepcopy
import hashlib
import json
from pathlib import Path
import runpy
import unittest

HERE = Path(__file__).resolve().parents[1] / "benchmarks/access"
frame = runpy.run_path(str(HERE / "frames.py"))


class FrameChecks(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.suite, _, cls.inputs = frame["inputs"]("copies")
        cls.old, cls.new = (
            json.loads(frame["policy"](cls.suite, lane).read_bytes()) for lane in frame["PROVED"]
        )

    def test_batch_checks_unchanged_and_reduced_stack_bounds(self):
        suite, _, stored = frame["inputs"]("batch")
        self.assertEqual(suite["modes"], {"before": "bulk", "after": "copies"})
        self.assertEqual(frame["policy"](suite, "pel").name, "batch-copies.policy")
        old, new = (json.loads(frame["policy"](suite, key).read_bytes()) for key in frame["PROVED"])
        self.assertEqual(frame["claims"](suite, old, new), stored["stack"])
        for stem, before, after in (("push_all", 240, 192), ("window", 240, 240), ("join", 352, 352),
                                    ("gather", 352, 352), ("grow_batch", 368, 368), ("replace_tail", 368, 368)):
            for suffix in ("8", "64"):
                name = stem + suffix
                self.assertEqual(stored["stack"][name], {"previous": before, "pel": after})
                for field, value in (("contract_sha256", "1" * 64), ("stack_bytes", 1)):
                    bad = deepcopy(new)
                    bad["exports"]["batch_" + name][field] = value
                    with self.subTest(name=name, field=field), self.assertRaises(ValueError):
                        frame["claims"](suite, old, bad)


    def test_reserve_checks_unchanged_and_reduced_stack_bounds(self):
        suite, _, stored = frame["inputs"]("reserve")
        self.assertEqual(suite["modes"], {"before": "bulk", "after": "copies"})
        self.assertEqual(frame["policy"](suite, "pel").name, "reserve-copies.policy")
        old, new = (json.loads(frame["policy"](suite, key).read_bytes()) for key in frame["PROVED"])
        self.assertEqual(frame["claims"](suite, old, new), stored["stack"])
        for stem, before, after in (("extend", 240, 192), ("append", 256, 256), ("insert", 432, 432), ("reserve", 416, 416)):
            for suffix in ("8", "64"):
                name = stem + suffix
                self.assertEqual(stored["stack"][name], {"previous": before, "pel": after})
                for field, value in (("contract_sha256", "1" * 64), ("stack_bytes", 1)):
                    bad = deepcopy(new)
                    bad["exports"]["reserve_" + name][field] = value
                    with self.subTest(name=name, field=field), self.assertRaises(ValueError):
                        frame["claims"](suite, old, bad)

    def test_register_homes_keep_contracts_and_reduce_stack_bounds(self):
        expected = {
            "registers": ("reserve", (("append", 256, 192), ("extend", 240, 192), ("insert", 432, 336), ("reserve", 416, 320))),
            "registers_batch": ("batch", (("push_all", 240, 192), ("window", 240, 192), ("join", 352, 256), ("gather", 352, 256),
                                          ("grow_batch", 368, 272), ("replace_tail", 368, 272))),
            "registers_sequence": ("sequence", (("append", 240, 192), ("fill", 224, 192), ("replace", 240, 192), ("strip", 240, 192))),
        }
        for family, (library, bounds) in expected.items():
            suite, _, stored = frame["inputs"](family)
            self.assertEqual(suite["modes"], {"before": "bulk", "after": "registers"})
            self.assertEqual(frame["policy"](suite, "pel").name, library + "-registers.policy")
            old, new = (json.loads(frame["policy"](suite, key).read_bytes()) for key in frame["PROVED"])
            self.assertEqual(frame["claims"](suite, old, new), stored["stack"])
            self.assertEqual(len(stored["stack"]), 2 * len(bounds))
            for stem, before, after in bounds:
                for suffix in ("8", "64"):
                    name = stem + suffix
                    self.assertEqual(stored["stack"][name], {"previous": before, "pel": after})
                    for field, value in (("contract_sha256", "1" * 64), ("stack_bytes", before)):
                        bad = deepcopy(new)
                        bad["exports"][library + "_" + name][field] = value
                        with self.subTest(family=family, name=name, field=field), self.assertRaises(ValueError):
                            frame["claims"](suite, old, bad)

    def test_exact_bounds_and_contracts(self):
        claim = frame["claims"]
        bounds = claim(self.suite, self.old, self.new)
        self.assertEqual(bounds, self.inputs["stack"])
        self.assertTrue(all(x["pel"] < x["previous"] for x in bounds.values()))
        name = next(iter(self.suite["widths"]))
        symbol = self.suite["library"] + "_" + name
        for field, value in (
            ("stack_bytes", True), ("stack_bytes", -16), ("stack_bytes", 31),
            ("stack_bytes", bounds[name]["previous"]), ("contract_sha256", "0" * 64),
            ("output", "other"), ("parameters", []),
        ):
            altered = deepcopy(self.new)
            altered["exports"][symbol][field] = value
            with self.subTest(field=field, value=value), self.assertRaises(ValueError):
                claim(self.suite, self.old, altered)
        for key in ("program_machine_code", "program_sized"):
            altered = deepcopy(self.new)
            hashes = altered["exports"][symbol]["theorem_sha256"]
            hashes[key] = self.old["exports"][symbol]["theorem_sha256"][key] if key == "program_machine_code" else "1" * 64
            with self.subTest(key=key), self.assertRaises(ValueError):
                claim(self.suite, self.old, altered)
        with self.assertRaisesRegex(ValueError, "unstable stack control"):
            claim(dict(self.suite, stable=[name]), self.old, self.new)

    def test_only_frame_terms_are_compared_modulo_stack_size(self):
        def text(n):
            return (f"theorem program_machine_code: stack R W r {n} /\\ "
                    f"(r 31 <= x + {n} /\\ x < r 31) /\\ "
                    f"(r 31 <= r 4 + i + {n} /\\ r 4 + i < r 31) /\\ r 0 < 240\nproof\nqed\n")

        norm = frame["normalized"]
        original = norm(text(240), 240)
        self.assertEqual(original, norm(text(192), 192))
        self.assertNotEqual(original, norm(text(192).replace("x + 192", "x + 240"), 192))
        self.assertNotEqual(original, norm(text(192).replace("r 4 + i", "r 5 + i"), 192))
        self.assertNotEqual(original, norm(text(192).replace("r 0 < 240", "r 0 < 192"), 192))
        for invalid in (text(240), text(192) * 2, text(192).replace("proof", "bad")):
            with self.assertRaises(ValueError):
                norm(invalid, 192)

    def test_replay_receipt_binds_every_export(self):
        receipt = {k: self.new[k] for k in ("abi", "name", "format")}
        receipt.update(verified=True, exports={})
        for symbol, p in self.new["exports"].items():
            digest = hashlib.sha256((json.dumps(p, indent=2, ensure_ascii=False) + "\n").encode()).hexdigest()
            receipt["exports"][symbol] = dict(verified=True, target=p["format"], stack_bytes=p["stack_bytes"],
                                               checked_theorems=list(p["theorem_sha256"]), policy_sha256=digest)
        check = frame["check_policy"]
        check(self.suite, "pel", receipt)
        with self.assertRaises(ValueError):
            check(self.suite, "previous", receipt)
        for key, value in (("policy_sha256", "2" * 64), ("checked_theorems", ["program_machine_code"]),
                           ("stack_bytes", 0), ("target", "unknown"), ("verified", 1)):
            altered = deepcopy(receipt)
            next(iter(altered["exports"].values()))[key] = value
            with self.subTest(key=key), self.assertRaises(ValueError):
                check(self.suite, "pel", altered)
        for key, value in (("name", "other"), ("verified", 1), ("abi", "other"), ("exports", {})):
            with self.subTest(key=key), self.assertRaises(ValueError):
                check(self.suite, "pel", dict(receipt, **{key: value}))


if __name__ == "__main__":
    unittest.main()
