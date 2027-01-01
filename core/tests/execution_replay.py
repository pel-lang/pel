from contextlib import closing
from dataclasses import replace
import json
from pathlib import Path
import select
import signal
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import Mock, patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from author.execution import Execution
from author.watch import Dependencies
from verify import OUTPUT, ROOT, Rejected, Session, Worker, basis, check_again, child, digest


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


SPARSE = """fn route(room: &mut [u8], x: usize) -> usize
    requires room.len() >= 2
{
    room[0] = 7;
    room[1] = 8;
    if x == 91 { return 5; }
    if x == 18 { return 6; }
    if x == 49 { return 5; }
    if x == 82 { return 7; }
    if x == 31 { return 16; }
    if x == 3 { return 8; }
    return 5;
}
fn choose(x: usize, other: usize) -> usize {
    if x == 15 { return other; }
    if x == 29 { return 5; }
    if x == 92 || x == 67 { return 3; }
    if x == 27 { return 11; }
    if x == 13 { return x; }
    return 100;
}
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

    def test_watch_discards_changed_model_and_pins_tools(self):
        tools = [self.work / name for name in ("pel-core", "pel-prover", "pel-receive", "check.py")]
        model = self.work / "arm.thy"
        for path in [*tools, model]:
            path.write_bytes(b"first")
        with patch("author.watch.theory_paths", return_value=[("arm", [model])]):
            inputs = Dependencies(self.work, tools[-1])
        before = inputs.revision()
        original = inputs.confirm(before)
        model.unlink()
        with self.assertRaises(Rejected):
            inputs.confirm(inputs.revision())
        model.write_bytes(b"other")
        self.assertNotEqual(before, inputs.revision())
        changed = inputs.confirm(inputs.revision())
        self.assertEqual(original(model), b"first")
        model.write_bytes(b"first")
        self.assertEqual(inputs.revision(), before)
        prover = Mock(store=self.work)
        prover.worker.program = tools[1]
        prover.build.side_effect = lambda name, deps, files: (files, False)
        with patch.dict("os.environ", PEL_MODEL="0"):
            self.assertEqual(basis(prover, self.work, ("arm",), read=changed), [[b"other"]])
        copied = self.work / "session-compiler"
        copied.write_bytes(b"other")
        with self.assertRaisesRegex(Rejected, "compiler changed"):
            inputs.confirm_compiler(copied)
        copied.write_bytes(b"first")
        inputs.confirm_compiler(copied)
        for tool in tools:
            replacement = self.work / "new"
            replacement.write_bytes(b"other")
            replacement.replace(tool)
            with self.assertRaisesRegex(Rejected, "changed"):
                inputs.confirm(inputs.revision())
            tool.write_bytes(b"first")
            inputs.confirm(inputs.revision())

    def test_watched_caller_rechecks_import_after_failure(self):
        src = self.work / "main.pel"
        src.write_text("use helpers: half;\npub fn through(n: usize) -> usize stack 64 { return half(n); }\n")
        helper = self.work / "helpers.pel"
        helper.write_text(HALF)
        args = [ROOT / "bin/pel", "check", src, "through", "--execution", "--python", "--watch", "--json"]
        with subprocess.Popen(args, cwd=self.work, start_new_session=True,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT) as watcher:
            def report(body=None):
                if body:
                    staged = self.work / "new"
                    staged.write_text(body)
                    staged.replace(helper)
                self.assertTrue(select.select([watcher.stdout], [], [], 240)[0])
                return json.loads(watcher.stdout.readline())

            try:
                original = report()
                self.assertTrue(original["accepted"], original)
                failed = report(HALF.replace("/ 2", "/ n"))
                self.assertFalse(failed["accepted"])
                self.assertNotIn("receipt", failed)
                changed = report(HALF.replace("/ 2", "/ 4"))
                self.assertTrue(changed["accepted"], changed)
                for result, reused in ((original, 0), (changed, 5)):
                    receipt = result["receipt"]
                    self.assertEqual(receipt["Input"], result["selected"])
                    self.assertTrue(receipt["Python"])
                    self.assertEqual(receipt["PythonModelHits"], reused)
                for key in ("Input", "Reference", "Image"):
                    self.assertNotEqual(original["receipt"][key], changed["receipt"][key])
            finally:
                watcher.send_signal(signal.SIGINT)
                try:
                    watcher.wait(timeout=15)
                except subprocess.TimeoutExpired:
                    watcher.kill()
                    raise

    def test_sparse_dispatch_checks_omitted_tests_and_order(self):
        src = self.work / "route.pel"
        src.write_text(SPARSE)
        made = self.command("check", src, "route", "choose", "--out", "proof")
        seen = self.command("verify", "proof", src, "route", "choose")
        self.assertTrue(all(r["receipt"]["Python"] for r in seen))
        self.assertEqual([r["reference"] for r in seen], [r["reference"] for r in made])
        first = "    if x == 18 { return 6; }\n"
        second = "    if x == 49 { return 5; }\n"
        src.write_text(SPARSE.replace(first + second, second + first))
        stale = self.command("verify", "proof", src, "route", "choose", status=1)
        self.assertIn("does not prove this contract", stale[0]["reason"])
        self.assertTrue(stale[1]["accepted"])
        fresh = self.command("check", src, "route", "choose")
        self.assertEqual(made[0]["receipt"]["Image"], fresh[0]["receipt"]["Image"])
        self.assertNotEqual(made[0]["reference"], fresh[0]["reference"])

    def test_reciprocal_range_uses_the_ordered_difference(self):
        source = b"""fn groups(start: usize, stop: usize) -> usize
    requires start <= stop, stop <= 512
    ensures result == (stop - start) / 10
{
    return (stop - start) / 10;
}
"""
        with patch.dict("os.environ", PEL_SCALE="1"), Execution(
            BIN, ROOT / "prover/theories", CHECKER, group=True, cache=None
        ) as session:
            image, instructions = session.compiler.render(("body.bin", "body.txt"), "compile", source, OUTPUT)
            self.assertIn(b"Dp3 1 6 0", instructions)
            self.assertTrue(session.check(source, image, self.work / "groups")["Python"])
            unordered = source.replace(b"start <= stop, ", b"")
            unchecked, _ = session.compiler.render(("body.bin", "body.txt"), "compile", unordered, OUTPUT)
            with self.assertRaisesRegex(Rejected, "cannot prove subtraction"):
                session.check(unordered, unchecked)

    def test_bounded_arithmetic_preserves_the_original_evaluations(self):
        source = b"""fn blend(dst: &mut [u8], left: &[u8], right: &[u8]) -> usize
    requires left.len() <= dst.len(), left.len() <= right.len()
    ensures result == left.len(),
        forall j in 0..result: dst[j] == (left[j] * 7 + right[j] * 3) / 10,
        forall j in result..dst.len(): dst[j] == old(dst[j])
{
    for i in 0..left.len() {
        dst[i] = (left[i] * 7 + right[i] * 3) / 10;
    }
    return left.len();
}
"""
        with patch.dict("os.environ", PEL_SCALE="1", PEL_LANE_SCALE="0"), Execution(
            BIN, ROOT / "prover/theories", CHECKER, group=True, cache=None
        ) as session:
            def build(src):
                return session.compiler.render(("body.bin", "body.txt"), "compile", src, OUTPUT)

            image, instructions = build(source)
            self.assertIn(b"Dp3 1 0 0", instructions)
            self.assertIn(b"Dp3 1 6 0", instructions)
            self.assertNotIn(b"Udiv", instructions)
            proof = self.work / "blend"
            self.assertTrue(session.check(source, image, proof)["Python"])
            edits = [
                source.replace(b", left.len() <= right.len()", b""),
                source.replace(b"for i", b"let ignored = 1 / left.len(); for i"),
            ]
            for changed in edits:
                self.assertEqual(build(changed)[0], image)
                with self.assertRaisesRegex(Rejected, "does not prove this contract"):
                    session.receive(changed, proof, image=image)
                with self.assertRaisesRegex(Rejected, "cannot prove"):
                    session.check(changed, image)

    def test_lane_division_widens_before_adding_and_keeps_the_scalar_tail(self):
        source = b"""fn rotate(dst: &mut [u8], offsets: &[u16], start: usize) -> usize
    requires offsets.len() <= dst.len(), start < 7
    ensures result == offsets.len(),
        forall j in 0..result: dst[j] == (offsets[j] + start) % 7,
        forall j in result..dst.len(): dst[j] == old(dst[j])
{
    for i in 0..offsets.len() {
        dst[i] = (offsets[i] + start) % 7;
    }
    return offsets.len();
}
"""
        with patch.dict("os.environ", PEL_SCALE="0", PEL_LANE_SCALE="1"), Execution(
            BIN, ROOT / "prover/theories", CHECKER, group=True, cache=None
        ) as session:
            def build(src, *flags):
                return session.compiler.render(("body.bin", "body.txt"), *flags, "compile", src, OUTPUT)

            image, instructions = build(source)
            self.assertIn(b"Wlong 0 1 12 2 ", instructions)
            self.assertIn(b"Wlong 1 1 12 2 ", instructions)
            self.assertIn(b"Udiv", instructions)
            for kind in ("vectors", "range", "order", "readable", "writable"):
                scalar, steps = build(source, "--without", kind)
                self.assertNotEqual(scalar, image)
                self.assertNotIn(b"Wlong ", steps)
            proof = self.work / "rotate"
            self.assertTrue(session.check(source, image, proof)["Python"])
            with self.assertRaisesRegex(Rejected, "submitted bytes differ"):
                session.receive(source, proof, image=scalar)
            bad = source.replace(b"offsets[i] + start", b"((offsets[i] + start) & 65535)")
            with self.assertRaisesRegex(Rejected, "does not prove this contract"):
                session.receive(bad, proof, image=image)
            with self.assertRaises(Rejected):
                session.check(bad, build(bad)[0])

    def test_direct_and_interface_proofs_keep_separate_workers(self):
        source = b"fn half(n: usize) -> usize ensures result == n / 2 { return n / 2; }"
        page = b"fn half(n: usize) -> usize stack 0 ensures result == n / 2;"
        with Session(BIN, ROOT / "prover/theories", CHECKER, group=True, cache=None) as session:
            seen = {}
            for policy, hits in ((None, 0), (page, 0), (None, 5), (page, 5)):
                receipt = session.check(source, interface=policy)
                self.assertTrue(receipt["OK"] and receipt["Python"])
                self.assertEqual(receipt["PythonModelHits"], hits)
                self.assertEqual(receipt["Files"], 10 if policy is None else 12)
                self.assertEqual(receipt["Steps"], seen.setdefault(policy, receipt["Steps"]))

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
