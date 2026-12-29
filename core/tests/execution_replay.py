from contextlib import closing
from dataclasses import replace
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from author.execution import Execution
from verify import OUTPUT, ROOT, Rejected, Worker, check_again, child, digest


BIN = ROOT / "target/release"
CHECKER = ROOT / "hol/check.py"
HALF = "fn half(n: usize) -> usize { return n / 2; }\n"
GROUP = HALF + """
fn through(n: usize) -> usize stack 64 {
    let q = half(n);
    return q;
}
fn bump(n: usize) -> usize { return n.wrapping_add(1); }
fn keep(n: usize) -> usize { return n; }
fn flip(n: usize) -> usize { return n ^ 3; }
"""


class ExecutionReplay(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.work = Path(temp.name)

    def command(self, *args, status=0):
        result = subprocess.run(
            [ROOT / "bin/pel", *args, "--execution", "--python", "--json"],
            cwd=self.work, capture_output=True, timeout=240,
        )
        self.assertEqual(result.returncode, status, (result.stdout, result.stderr))
        report = json.loads(result.stdout)
        self.assertEqual(report["scope"], "executions")
        self.assertEqual(report["accepted"], status == 0)
        return report["definitions"]

    def test_only_the_model_is_shared(self):
        src = self.work / "library.pel"
        src.write_text(GROUP)
        names = ("half", "through", "bump", "keep", "flip")
        made = self.command("check", src, *names, "--out", "proof")
        self.assertEqual([r["symbol"] for r in made], list(names))
        self.assertEqual([r["receipt"]["PythonModelHits"] for r in made], [0, 5, 5, 5, 5])
        for r in made:
            self.assertTrue(r["receipt"]["Python"])
            self.assertEqual(r["receipt"]["Input"], r["selected"])

        symbols = self.work / "proof/symbols"
        src.write_text(GROUP.replace("return q;", "let lost = 9 / n; return q;"))
        (symbols / "bump/candidate.holproof").write_bytes((symbols / "half/candidate.holproof").read_bytes())
        (symbols / "keep/body.bin").write_bytes((symbols / "flip/body.bin").read_bytes())
        seen = self.command("verify", "proof", src, *names, status=1)
        self.assertEqual([r["accepted"] for r in seen], [True, False, False, False, True])
        self.assertIn("does not prove this contract", seen[1]["reason"])
        self.assertIn("submitted bytes differ", seen[3]["reason"])
        for refused in seen[1:4]:
            self.assertNotIn("receipt", refused)
        for i, hits in ((0, 0), (4, 5)):
            receipt = seen[i]["receipt"]
            self.assertEqual(receipt["PythonModelHits"], hits)
            for key in ("Input", "Image", "Source", "Reference", "Demands", "Candidate", "Delivery", "Steps"):
                self.assertEqual(receipt[key], made[i]["receipt"][key])

    def test_worker_pins_roles_and_clears_failed_replays(self):
        with Execution(BIN, ROOT / "prover/theories", CHECKER, group=True, cache=None) as session:
            source = HALF.encode()
            image, = session.compiler.render(("body.bin",), "compile", source, OUTPUT)
            binary = self.work / "body.bin"
            binary.write_bytes(image)
            base = session.base

            def replay(proofs, worker=session.python):
                return check_again(CHECKER, proofs, binary, digest(image), worker=worker)

            with closing(Worker(
                sys.executable, "-IB", ROOT / "core/check/replay.py", CHECKER, "--serve",
                *(p.sha for p in base), env=child(BIN),
            )) as other:
                with self.assertRaisesRegex(Rejected, "wrong proof count"):
                    replay([*base, *base], other)
            with self.assertRaisesRegex(Rejected, "wrong proof count"):
                replay([*base, *base, *base[:2]])
            with self.assertRaisesRegex(Rejected, "wrong replay model"):
                replay([*reversed(base), *base[:3], replace(base[0], piece=True), *base[3:]])

            bundle = self.work / "proof"
            first = session.check(source, image, bundle)
            self.assertEqual(first["PythonModelHits"], 0)
            folder = self.work / "receive"
            folder.mkdir()
            proofs = session.submission(bundle, folder, source, None, None, None, (), False)
            self.assertEqual(replay(proofs), 5)
            changed = self.work / "changed.holproof"
            changed.write_bytes(b"changed\n")
            bad = list(proofs)
            bad[4] = replace(bad[4], path=changed)
            with self.assertRaisesRegex(Rejected, "changed proof"):
                replay(bad)
            self.assertEqual(replay(proofs), 0)
            self.assertEqual(replay(proofs), 5)
            other_image = bytes([image[0] ^ 1]) + image[1:]
            binary.write_bytes(other_image)
            with self.assertRaisesRegex(Rejected, "a different image"):
                check_again(CHECKER, proofs, binary, digest(other_image), worker=session.python)


if __name__ == "__main__":
    unittest.main()
