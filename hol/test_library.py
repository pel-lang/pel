import json
import os
from pathlib import Path
import runpy
from tempfile import TemporaryDirectory
import unittest


library = runpy.run_path(str(Path(__file__).with_name("library.py")))
stage = library["stage"]
retained_build = library["retained_build"]


class StagedApproval(unittest.TestCase):
    def setUp(self):
        temporary = TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.work = Path(temporary.name)
        self.files = {"main.pel": b"first", "main.law": b"law"}
        self.app = stage(self.work, "test", self.files)
        self.lock = self.app / "approved.lock"
        self.text = self.app / "approved.text"
        self.lock.write_bytes(b"locked")
        self.text.write_bytes(b"approved")
        digest = library["digest"](self.lock.read_bytes())
        mode = "main-and-trusted"
        self.review = dict(schema="pel-review-1", mode=mode, previous_mode=mode, changes=0,
                           previous_lock_sha256=digest, proposed_lock_sha256=digest, items=[dict(change="same")],
                           missing_facts=[], assumptions=[])
        self.report = dict(approval=mode, updated_facts=[], lock_sha256=digest)
        self.calls = []

    def call(self, tool, action, app, *args, approved=False):
        self.assertEqual(app, self.app)
        self.assertEqual(tool, "pel")
        self.calls.append((action, args, approved))
        return json.dumps({"review": self.review, "build": None, "report": self.report}[action])

    def test_unchanged_still_builds_and_checks_approval(self):
        self.assertEqual(stage(self.work, "test", self.files, retain=True), self.app)
        self.assertEqual(retained_build(self.app, "pel", self.call), self.report)
        self.assertEqual(self.calls, [
            ("review", ("--main", "--json"), False),
            ("build", (), True),
            ("report", ("--json",), True),
        ])

    def test_never_retain_by_default(self):
        stage(self.work, "test", self.files)
        self.assertFalse(self.lock.exists())
        self.assertFalse(self.text.exists())

    def test_changed_source(self):
        stage(self.work, "test", {**self.files, "main.law": b"new"}, retain=True)
        self.assertFalse(self.lock.exists())
        self.assertFalse(self.text.exists())

    def test_missing_file(self):
        self.text.unlink()
        self.assertIsNone(retained_build(self.app, "pel", self.call))
        self.assertFalse(self.calls)

    def test_external_links(self):
        user = self.work / "approved.lock"
        user.write_bytes(b"original")
        for retain in (False, True):
            for link in (os.symlink, os.link):
                with self.subTest(retain=retain, kind=link.__name__):
                    self.lock.unlink()
                    link(user, self.lock)
                    with self.assertRaisesRegex(ValueError, "unexpected file"):
                        stage(self.work, "test", self.files, retain=retain)
                    self.assertEqual(user.read_bytes(), b"original")

    def test_scope_and_proposal(self):
        original = self.review
        for change in [dict(schema="bad"), dict(mode="all"), dict(previous_mode="all"),
                       dict(previous_lock_sha256="other"), dict(proposed_lock_sha256="other"),
                       dict(previous_lock_sha256="other", proposed_lock_sha256="other"),
                       dict(items=[]), dict(items=[dict(change="added")]), dict(changes=1),
                       dict(missing_facts=["bound"]), dict(assumptions=["trusted"])]:
            with self.subTest(change=change):
                self.review = dict(original, **change)
                self.calls.clear()
                self.assertIsNone(retained_build(self.app, "pel", self.call))
                self.assertEqual(len(self.calls), 1)

    def test_changed_report(self):
        original = self.report
        for change in [dict(approval="all"), dict(updated_facts=["time"]), dict(lock_sha256="other")]:
            with self.subTest(change=change):
                self.report = dict(original, **change)
                self.assertIsNone(retained_build(self.app, "pel", self.call))

    def test_failed_command(self):
        for failed in ("review", "build", "report"):
            def run(tool, action, *args, **kwargs):
                if failed == action:
                    raise ValueError(action)
                return self.call(tool, action, *args, **kwargs)

            self.assertIsNone(retained_build(self.app, "pel", run))


class PhaseStorage(unittest.TestCase):
    def test_only_temporary_phase_directories_unused_by_linux_are_retired(self):
        suite = runpy.run_path(str(Path(__file__).with_name("systems.py")))["Suite"]
        with TemporaryDirectory() as tmp:
            item = suite.__new__(suite)
            root = Path(tmp)
            item.work = root / "phase"
            kit = item.work / "library/kit"
            guest = item.work / "target/linux/app"
            linked = item.work / "clients/arm/client"
            unused = item.work / "library/build"
            outside = root / "source"
            for folder in (kit / "proofs", guest.parent, linked.parent, unused, outside):
                folder.mkdir(parents=True)
            (unused / "release").touch()
            (kit / "proofs/body").touch()
            (outside / "file").touch()
            (unused / "source").symlink_to(outside, target_is_directory=True)
            guest.touch()
            linked.touch()
            item.guests = [("case", guest, b"", b"", False)]
            item.receivers = [(kit, item.work / "policy", {"linked": [{"path": str(linked)}]})]
            item.services = item.atomics = item.regions = item.builds = []
            item.finish_phase()
            self.assertFalse(unused.exists())
            for path in (kit / "proofs/body", guest, linked, outside / "file"):
                self.assertTrue(path.is_file(), path)


if __name__ == "__main__":
    unittest.main()
