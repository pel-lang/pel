from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from author import window, window_piece
from verify import ROOT, Compiler, Prover, Rejected, Unplaced, Worker, basis

BIN = ROOT / "target/release"
ADD = bytes.fromhex("00 04 00 91")
MASK = bytes.fromhex("60 6a 60 b8 00 d8 02 92")
LOAD = bytes.fromhex("00 00 40 b9")
BUMP = b"fn bump(x:usize) -> usize stack 0 requires x < 100 ensures result == x + 1;"
HEAD = b"""fn get(data:&[u8], pos:usize) -> usize stack 0
    requires pos <= data.len(), data.len() - pos >= 4
    ensures result == (data[pos: le u32] & 0xdfdfdfdfdfdfdfdf);"""
FIRST = b"""fn get(data:&[u8]) -> usize stack 0
    requires data.len() >= 4 ensures result == data[0: le u32];"""
TOGETHER = rb"""
theorem together:
  head_sliced head_containing /\ load_sliced load_containing /\ sliced containing
proof
  split { apply head_checked_slice }
  split { apply load_checked_slice } { apply checked_slice }
qed
"""


class WindowPieces(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.store = Path(tmp.name)
        cls.compiler = Compiler(BIN / "pel-core", cls.store)
        worker = Worker(BIN / "pel-prover", "--worker")
        cls.addClassCleanup(worker.close)
        cls.prover = Prover(worker, cls.store)
        model = basis(cls.prover, ROOT / "prover/theories")
        site = window.Site("bump", (0,), len(ADD), (0,), (0,), ADD, {})
        source, submit = site.statement(cls.compiler, BUMP)
        policy, _ = cls.prover.build("policy", model[:3], [source])
        cls.parts = [*model, policy, *submit(cls.prover, model, policy, cls.store)]
        for prefix, image, inputs, text in (
            ("head_", MASK, (19, None, 0), HEAD),
            ("load_", LOAD, (0, None), FIRST),
        ):
            parts = window_piece.derive(cls.compiler, cls.prover, cls.parts, prefix, image, inputs, 0, text)
            cls.parts.extend(parts)

    def test_shared_context(self):
        self.assertEqual((self.store / "body.bin").read_bytes(), ADD)
        joined, _ = self.prover.build("joint", self.parts, [TOGETHER], "together")
        proofs = [p.path for p in self.parts] + [joined.path]
        images = {"head_containing": MASK, "load_containing": LOAD, "containing": ADD}
        outputs = [arg for name in images for arg in (name, self.store / name)]
        report = subprocess.check_output([sys.executable, "-IB", ROOT / "hol/check.py", *proofs, *outputs])
        self.assertIn(
            rb"together: ((head_sliced head_containing) /\ ((load_sliced load_containing) /\ (sliced containing)))",
            report.splitlines(),
        )
        for name, image in images.items():
            self.assertEqual((self.store / name).read_bytes(), image)

    def test_different_fact(self):
        swapped = TOGETHER.replace(b"apply head_checked_slice", b"apply load_checked_slice")
        with self.assertRaisesRegex(Unplaced, "does not match"):
            self.prover.build("swapped", self.parts, [swapped], "together")

    def test_rejected_parts(self):
        for prefix, image, text, reason in (
            ("", LOAD, FIRST, "invalid window prefix"),
            ("a.b", LOAD, FIRST, "invalid window prefix"),
            ("load_", LOAD, FIRST, "already exists"),
            ("bad_", LOAD, FIRST.replace(b"data[0: le u32]", b"0"), "false when"),
            ("altered_", bytes.fromhex("00 00 40 39"), FIRST, "false when"),
        ):
            with self.subTest(prefix=prefix), self.assertRaisesRegex(Rejected, reason):
                window_piece.derive(
                    self.compiler, self.prover, self.parts, prefix, image, (0, None), 0, text
                )


if __name__ == "__main__":
    unittest.main()
