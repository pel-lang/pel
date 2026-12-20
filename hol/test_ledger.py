from pathlib import Path
import runpy
import tempfile
import unittest
from unittest.mock import patch


HERE = Path(__file__).resolve().parent
release = runpy.run_path(str(HERE / "release.py"))
shared_source = release["shared_source"]
step_tools = release["step_tools"]
ledger_key = release["ledger_key"]
resume_files = release["resume_files"]


class Ledger(unittest.TestCase):
    old = "aa  hol/release.py\nbb  hol/toolbench.py\ncc  pel/src/lib.rs\n"

    def test_a_step_tool_changes_only_its_step(self):
        new = self.old.replace("bb  hol/toolbench.py", "dd  hol/toolbench.py")
        self.assertEqual(shared_source(self.old), shared_source(new))
        self.assertNotEqual(step_tools(self.old, "toolbench"), step_tools(new, "toolbench"))
        self.assertEqual(step_tools(new, "rust"), [])
        self.assertEqual(step_tools(new, "toolbench"), [("hol/toolbench.py", "dd")])
        key = lambda listing, name: ledger_key(dict(base=shared_source(listing), name=name, tools=step_tools(listing, name)))
        self.assertEqual(key(self.old, "rust"), key(new, "rust"))
        self.assertNotEqual(key(self.old, "toolbench"), key(new, "toolbench"))

    def test_any_other_change_is_a_new_release(self):
        for new in (self.old.replace("cc  pel", "ce  pel"), self.old.replace("aa  hol/release.py", "ab  hol/release.py"),
                    self.old + "ee  hol/extra.py\n", self.old.replace("cc  pel/src/lib.rs\n", ""),
                    self.old.replace("bb  hol/toolbench.py\n", "")):
            self.assertNotEqual(shared_source(self.old), shared_source(new))

    def test_every_step_tool_is_read_by_its_steps_only(self):
        for path, steps in release["STEP_TOOLS"].items():
            name = Path(path).name
            readers = [p.name for p in sorted(HERE.glob("*")) if p.is_file() and p.suffix in (".py", ".sh")
                       and p.name not in (name, "test_ledger.py") and name in p.read_text(errors="replace")]
            self.assertEqual(readers, ["release.py"], path)
            self.assertTrue(steps)


class Resume(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        root = Path(temp.name).resolve()
        self.out, self.work = root / "output", root / "work"
        self.out.mkdir()
        self.build = self.work / "build"
        self.build.mkdir(parents=True)
        (self.out / "source.sha256").write_text(Ledger.old)
        (self.out / "passed.log").write_text("ok")
        self.roots = (self.out, self.work, self.build)
        self.ledger = dict(keep=release["entries"](*self.roots), relocated=None,
                           steps={"passed": dict(log=release["sha"](self.out / "passed.log"), artifacts={})})
        (self.work / "ledger.json").write_text("record")
        for root in self.roots:
            (root / "partial").write_text(root.name)

    def check_untouched(self):
        for root in self.roots:
            self.assertEqual((root / "partial").read_text(), root.name)
        self.assertEqual((self.out / "source.sha256").read_text(), Ledger.old)
        self.assertFalse(list(self.work.glob("stopped-*")))

    def test_changed_inputs_or_locations_leave_files_in_place(self):
        for change, source in (({}, Ledger.old.replace("cc", "dd")), ({"keep": {}}, Ledger.old),
                               ({"relocated": str(self.out)}, Ledger.old)):
            with self.assertRaises(SystemExit):
                resume_files(self.out, self.work, self.ledger | change, source)
            self.check_untouched()
        (self.out / "SHA256SUMS").write_text("complete")
        with self.assertRaises(SystemExit):
            resume_files(self.out, self.work, self.ledger, Ledger.old)
        self.check_untouched()

    def test_resume_keeps_evidence_and_preserves_unfinished_files(self):
        files = Ledger.old.replace("bb", "dd")
        with patch.dict(resume_files.__globals__, snapshot=lambda work: files):
            resume_files(self.out, self.work, self.ledger, files)
        saved, = self.work.glob("stopped-*")
        for root in self.roots:
            self.assertFalse((root / "partial").exists())
            self.assertEqual((saved / root.name / "partial").read_text(), root.name)
        self.assertEqual((self.work / "ledger.json").read_text(), "record")
        self.assertEqual((self.out / "passed.log").read_text(), "ok")
        self.assertEqual(self.ledger["keep"], release["entries"](*self.roots))

    def test_changed_log_is_rejected_before_moving_outputs(self):
        (self.out / "passed.log").write_text("different")
        with self.assertRaisesRegex(SystemExit, "log for passed changed"):
            resume_files(self.out, self.work, self.ledger, Ledger.old)
        self.check_untouched()

    def test_changed_artifacts_are_rejected_before_moving_outputs(self):
        installation = self.out / "pel-tools"
        share = installation / "share"
        share.mkdir(parents=True)
        library = share / "library"
        library.write_text("original")
        archive = self.out / "package"
        archive.write_text("release")
        self.ledger["steps"]["passed"]["artifacts"] = {
            str(item): release["artifact_key"](item) for item in (installation, archive)}
        for item in (library, archive):
            original = item.read_bytes()
            item.write_bytes(b"changed")
            with self.assertRaisesRegex(SystemExit, "artifact for passed changed"):
                resume_files(self.out, self.work, self.ledger, Ledger.old)
            self.check_untouched()
            item.write_bytes(original)
        library.unlink()
        library.symlink_to(archive)
        with self.assertRaisesRegex(SystemExit, "invalid release artifact"):
            resume_files(self.out, self.work, self.ledger, Ledger.old)
        self.check_untouched()

    def test_unfinished_controls_are_retired_without_touching_the_native_baseline(self):
        stage = self.build / "runbench"
        stage.mkdir()
        (stage / "result.json").write_text("baseline")
        self.ledger["keep"][str(self.build)].append(stage.name)
        controls = self.build / "runcontrol"
        controls.mkdir()
        (controls / "result.json").write_text("incomplete")
        with patch.dict(resume_files.__globals__, snapshot=lambda work: Ledger.old):
            resume_files(self.out, self.work, self.ledger, Ledger.old)
        saved, = self.work.glob("stopped-*")
        self.assertEqual((saved / "build/runcontrol/result.json").read_text(), "incomplete")
        self.assertEqual((stage / "result.json").read_text(), "baseline")
        self.assertFalse(controls.exists())

    def test_changed_measurement_tool_retires_only_its_own_results(self):
        log = self.out / "toolbench.log"
        result = self.out / "toolbench.json"
        directory = self.build / "toolbench"
        directory.mkdir()
        for path in (log, result, directory / "result.json"):
            path.write_text(path.name)
        self.ledger["steps"]["toolbench"] = dict(log=release["sha"](log), artifacts={})
        self.ledger["keep"] = release["entries"](*self.roots)
        new = Ledger.old.replace("bb", "dd")
        with patch.dict(resume_files.__globals__, snapshot=lambda work: new):
            self.assertEqual(resume_files(self.out, self.work, self.ledger, new), ["toolbench"])
        self.assertEqual(set(self.ledger["steps"]), {"passed"})
        self.assertEqual((self.out / "passed.log").read_text(), "ok")
        saved, = self.work.glob("stopped-*")
        for path in (log, result, directory / "result.json"):
            self.assertFalse(path.exists())
            self.assertEqual(next(saved.rglob(path.name)).read_text(), path.name)


if __name__ == "__main__":
    unittest.main()
