import contextlib
from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "core"))
from author import counts
from verify import Prover, Rejected, Unplaced, Worker, basis


def words(*data):
    return b"".join(w.to_bytes(4, "little") for w in data)


class CountOperands(unittest.TestCase):
    def test_demand(self):
        self.assertEqual(counts.test(True, 24, 4), "(count_block T 24 4)")
        self.assertEqual(counts.test(False, 24, 4), "(count_block F 24 4)")
        for args in (
            (True, -8, 4),
            (True, 1, 4),
            (True, 32768, 4),
            (True, 0, 8),
            (False, -1, 4),
            (False, 1 << 64, 4),
            (False, 0, 0),
            (False, 0, 6),
            (False, 0, 20),
            (0, 0, 4),
        ):
            with self.subTest(args=args), self.assertRaises(Rejected):
                counts.test(*args)
        with self.assertRaises(Rejected):
            counts.point("truncated", False, 0x12345678, words(0xD28ACF01))

    def test_machine_proofs(self):
        with (
            tempfile.TemporaryDirectory() as tmp,
            contextlib.closing(
                Worker(ROOT / "target/release/pel-prover", "--worker")
            ) as worker,
        ):
            prover = Prover(worker, Path(tmp))
            model = basis(prover, ROOT / "prover/theories")
            units = ("regions", "replies", "mappings", "page_size", "stages", "counts")
            sources = [(ROOT / f"core/proof/{u}.thy").read_bytes() for u in units]
            rules, _ = prover.build("rules", model, sources)
            samples = [
                (True, 0, words(0xF94003E1)),
                (True, 32760, words(0xF97FFFE1)),
                (False, 0, words(0xD2800001)),
                (False, 1 << 60, words(0xB24403E1)),
                (False, 0xAAAAAAAAAAAAAAAA, words(0xB201F3E1)),
                (False, 0x1234000000000000, words(0xD2800001, 0xF2E24681)),
                (False, 0x1234000055557777, words(0xD28EEEE1, 0xF2AAAAA1, 0xF2E24681)),
                (
                    False,
                    0xFFFFFFFFFFFFFFFF,
                    words(0xD29FFFE1, 0xF2BFFFE1, 0xF2DFFFE1, 0xF2FFFFE1),
                ),
            ]
            for i, args in enumerate(samples):
                name = f"operand{i}"
                script = counts.point(name, *args).encode()
                prover.build(name, [*model, rules], [script], name + "_checked")
            for args in (
                (True, 32, words(0xF9400FE1)),
                (True, 24, words(0xF9400FE0)),
                (False, 24, words(0xF9400FE1)),
                (False, 1 << 59, words(0xB24403E1)),
                (False, 0x1234000000000000, words(0xD2800001, 0xF2C24681)),
                (False, 0x1234000000000000, words(0xD2800001, 0xF2E246A1)),
            ):
                script = counts.point("stale", *args).encode()
                with self.subTest(args=args), self.assertRaises(Unplaced):
                    prover.build("stale", [*model, rules], [script], "stale_checked")


if __name__ == "__main__":
    unittest.main()
