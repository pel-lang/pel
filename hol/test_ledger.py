import json
import os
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


class TimingWindow(unittest.TestCase):
    def setUp(self):
        self.ledger = dict(runs=2, steps={"systems": {"run": 2}, "budget": {"run": 1}})
        self.result = dict(passed=False)
        self.saved = []

    def start(self, name, limit):
        release["timing_window"](name, limit, self.ledger, self.result, lambda: self.saved.append(self.result.copy()))

    def test_only_new_measurements_consume_the_window(self):
        self.start("devloop", 1)
        self.ledger["steps"]["devloop"] = {"run": 2}
        self.start("cachecheck", 1)
        self.start("modulebench", None)
        self.assertFalse(self.saved)
        with self.assertRaises(SystemExit) as pause:
            self.start("modulebench", 1)
        self.assertEqual(pause.exception.code, 75)
        self.assertEqual(self.saved, [dict(passed=False, paused_before="modulebench")])
        self.assertNotIn("modulebench", self.ledger["steps"])
        self.ledger["runs"] += 1
        self.start("modulebench", 1)

    def test_noisy_and_confirmation_trials_each_need_a_window(self):
        for name in ("access-bulk-noisy", "access-bulk-confirm"):
            self.ledger["steps"][name] = {"run": self.ledger["runs"]}
            with self.assertRaises(SystemExit) as pause:
                self.start("access-bulk", 1)
            self.assertEqual(pause.exception.code, 75)
            self.ledger["runs"] += 1
        self.start("access-bulk", 1)
        self.assertEqual(len(self.saved), 2)

    def test_zero_stops_at_each_timing_boundary(self):
        for name in ("budget", "confirm-mapped", "devloop", "modulebench", "snapshotbench", "runbench",
                     "runcontrol", "access-inline", "access-inline-confirm", "editcheck", "toolbench", "scale"):
            with self.subTest(name=name), self.assertRaises(SystemExit) as pause:
                self.start(name, 0)
            self.assertEqual(pause.exception.code, 75)
            self.assertEqual(self.saved[-1], dict(passed=False, paused_before=name))

    def test_reuse_retains_the_preflight_samples(self):
        load = release["restore_load"]
        idle = dict(limit=3, paused=1, groups={"devloop": [0.52, 0.24]})
        load(HERE.parent, "devloop", dict(idle=idle), 3, self.result)
        self.assertEqual(self.result["development_idle"], {"devloop": idle})
        for step in ({}, dict(idle=dict(idle, limit=4)), dict(idle=dict(idle, groups={"devloop": [0.51, 0.28]}))):
            with self.assertRaises((SystemExit, ValueError)):
                load(HERE.parent, "devloop", step, 3, self.result)


class Space(unittest.TestCase):
    @patch.dict(os.environ, PEL_DISK_GB="15")
    def test_resume_reserves_space_for_unfinished_suites(self):
        check = release["check_space"]
        complete = {"proofs", "milestones", "systems"}
        with patch.dict(check.__globals__, free_gb=lambda path: 31):
            check(HERE, complete, None)
            for steps in (set(), {"rust", "install"}, *(complete - {name} for name in complete)):
                with self.subTest(steps=steps), self.assertRaisesRegex(SystemExit, "24 GB above"):
                    check(HERE, steps, None)

    @patch.dict(os.environ, PEL_DISK_GB="20")
    def test_explicit_headroom_keeps_the_configured_stop_line(self):
        check = release["check_space"]
        with patch.dict(check.__globals__, free_gb=lambda path: 26):
            for steps in (set(), {"proofs", "milestones", "systems"}):
                self.assertEqual(check(HERE, steps, 6), 20)
                with self.assertRaisesRegex(SystemExit, "7 GB above the 20 GB"):
                    check(HERE, steps, 7)
                with self.assertRaisesRegex(SystemExit, "nonnegative"):
                    check(HERE, steps, -1)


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

    def test_validation_uses_the_captured_checkout(self):
        source = self.work / "hol/release.py"
        source.parent.mkdir()
        source.write_text("from pathlib import Path\nROOT = Path(__file__).resolve().parents[1]\n")
        files = f"{release['sha'](source)}  hol/release.py\n"
        load = release["snapshot_validator"]
        self.assertEqual(load(self.work, files, "release.py")["ROOT"], self.work)
        source.write_text("raise AssertionError\n")
        with self.assertRaisesRegex(SystemExit, "changed snapshot validator"):
            load(self.work, files, "release.py")
        source.unlink()
        source.symlink_to(HERE / "release.py")
        with self.assertRaisesRegex(SystemExit, "changed snapshot validator"):
            load(self.work, f"{release['sha'](source)}  hol/release.py\n", "release.py")

    def test_required_reports_are_part_of_a_completed_step(self):
        reports = release["stage_reports"]
        self.assertEqual(reports(self.out, self.work, "proofs"), (self.build / "cpu.thy",))
        self.assertEqual(set(reports(self.out, self.work, "milestones")),
                         {self.out / (name + ".json") for name in ("trial", "revisions", "batch", "producers")})
        for name in ("modulebench", "snapshotbench", "toolbench", "confirm-heap"):
            self.assertEqual(reports(self.out, self.work, name), (self.build / name / "result.json",))
        for name in ("runbench", "runcontrol"):
            self.assertEqual(reports(self.out, self.work, name), (self.build / name,))
        self.assertEqual(reports(self.out, self.work, "runreport"), (self.out / "runtime",))
        self.assertEqual(reports(self.out, self.work, "systems"), (self.out / "systems.json",))
        log = self.out / "systems.log"
        log.write_text("passed")
        report = self.out / "systems.json"
        report.write_text('{"utilities": {}}')
        step = self.ledger["steps"]["systems"] = dict(log=release["sha"](log), artifacts={})
        with self.assertRaisesRegex(SystemExit, "missing report identity"):
            resume_files(self.out, self.work, self.ledger, Ledger.old)
        step["artifacts"][str(report)] = release["artifact_key"](report)
        report.write_text('{"utilities": {"changed": true}}')
        with self.assertRaisesRegex(SystemExit, "artifact for systems changed"):
            resume_files(self.out, self.work, self.ledger, Ledger.old)
        report.unlink()
        with self.assertRaisesRegex(SystemExit, "invalid release artifact"):
            resume_files(self.out, self.work, self.ledger, Ledger.old)
        self.check_untouched()

    def test_retiring_a_noisy_measurement_preserves_its_original_report(self):
        name, new = "access-inline", "access-inline-noisy"
        source, = release["stage_reports"](self.out, self.work, name)
        destination, = release["stage_reports"](self.out, self.work, new)
        source.mkdir()
        (source / "result.json").write_text("slow")
        identity = release["artifact_key"](source)
        step = dict(artifacts={str(source): identity})
        source.rename(destination)
        release["move_reports"](step, self.out, self.work, name, new)
        self.assertEqual(step["artifacts"], {str(destination): identity})
        (destination / "pel.asm").write_text("changed")
        with self.assertRaisesRegex(SystemExit, "changed while moving"):
            release["move_reports"](dict(artifacts={str(source): identity}), self.out, self.work, name, new)

    def test_missing_trial_record_cannot_trigger_a_confirmation(self):
        (self.out / "access-inline-noisy").mkdir()
        with self.assertRaisesRegex(SystemExit, "inconsistent trial record for inline"):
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
        data = directory / "result.json"
        self.ledger["steps"]["toolbench"] = dict(log=release["sha"](log), artifacts={str(data): release["artifact_key"](data)})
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


class AccessWindow(unittest.TestCase):
    def test_noisy_access_needs_two_passing_trials_across_pauses(self):
        for failure in (False, True):
            with self.subTest(failure=failure), tempfile.TemporaryDirectory() as root:
                self.exercise(Path(root).resolve(), failure)

    def exercise(self, root, failure):
        access = release["access_performance"]
        out, work, kit = root / "out", root / "work", root / "kit"
        for path in (out, work / "build", work / "benchmarks/access", kit / "share/pel/benchmarks/access"):
            path.mkdir(parents=True)
        (out / "source.sha256").write_text(Ledger.old)
        base, confirm, noisy = "access-inline", "access-inline-confirm", "access-inline-noisy"
        ledger = dict(runs=0, steps={}, relocated=None)
        fresh, paused = [], []

        def run(name, *command):
            if name in ledger["steps"]:
                return
            result = {}
            release["timing_window"](name, 1, ledger, result, lambda: paused.append(result.copy()))
            fresh.append((name, ledger["runs"]))
            dest = out / name
            dest.mkdir()
            (dest / "result.json").write_text(str(ledger["runs"]))
            (dest / "samples").write_text(name)
            log = out / (name + ".log")
            log.write_text(name)
            keys = {str(dest): release["artifact_key"](dest)}
            ledger["steps"][name] = dict(run=ledger["runs"], log=release["sha"](log), artifacts=keys)

        def retire(name, new):
            step = ledger["steps"].pop(name)
            release["move_reports"](step, out, work, name, new)
            ledger["steps"][new] = step

        def assess(dest, budget):
            trial = int((dest / "result.json").read_text())
            passed = trial > 1 and not (failure and dest.name == confirm)
            return dict(host=dict(checkers={}, tools={}), trial=trial), dict(passed=passed, failures=[] if passed else ["time"])

        def attempt():
            nonlocal ledger
            if ledger["runs"]:
                ledger = json.loads(json.dumps(ledger))
                resume_files(out, work, ledger, Ledger.old)
            ledger["runs"] += 1
            try:
                return access(run, work, out, kit, {}, {}, 0)
            finally:
                ledger["keep"] = release["entries"](out, work, work / "build")

        def pause(before):
            with self.assertRaises(SystemExit) as stop:
                attempt()
            self.assertEqual(stop.exception.code, 75)
            self.assertEqual(paused.pop(), dict(passed=False, paused_before=before))

        run.retire = retire
        report = dict(suites=lambda: ["inline"], inputs=lambda family: ("compare",))
        checks = dict(report=report, assess=assess, release_summary=lambda dest, data, verdict: data["trial"])
        with patch.dict(access.__globals__, ACCESS_SUITES={"inline"}, snapshot=lambda work: Ledger.old), \
                patch.object(runpy, "run_path", return_value=checks):
            pause(confirm)
            self.assertEqual(set(ledger["steps"]), {noisy})
            sample = out / noisy / "samples"
            sample.write_text("different")
            with self.assertRaisesRegex(SystemExit, "artifact for access-inline-noisy changed"):
                attempt()
            sample.write_text(base)
            if failure:
                for _ in range(2):
                    with self.assertRaisesRegex(SystemExit, confirm + " exceeded budget"):
                        attempt()
                self.assertEqual(fresh, [(base, 1), (confirm, 2)])
            else:
                pause(base)
                self.assertEqual(attempt(), {"inline": 3})
                self.assertEqual(fresh, [(base, 1), (confirm, 2), (base, 3)])


class NativeWindow(unittest.TestCase):
    def test_controls_pause_and_immutable_report_reuse(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        root = Path(temp.name).resolve()
        out, work, kit = root / "out", root / "work", root / "kit"
        build, saved = work / "build", out / "runtime"
        build.mkdir(parents=True)
        out.mkdir()
        (out / "source.sha256").write_text(Ledger.old)
        for directory in (work / "hol", kit / "share/pel/hol"):
            directory.mkdir(parents=True)
            for name in ("runbench.py", "runcontrol.py", "runbudget.py", "runreport.py", "runreport.html",
                         "runpair.py", "measure.py", "loopbudget.py", "benchwork.py", "runbench.json"):
                (directory / name).write_text("{}")
        verdict = dict(passed=True, overall=1, warnings=[])
        data = dict(passed=True, scratch={}, host=dict(tools={}, checkers={}),
                    budget=dict(verdict, sha256=release["sha"](work / "hol/runbench.json")),
                    summary=dict(jobs=list(range(38)), builds=1), harness=[], receipts=["client"],
                    images=dict(pel=dict(functions=list(range(12)), kernels_bytes=4)), samples=[],
                    crosscheck=dict(replay=1), supplied=dict(wrong_stack_refused=True, wrong_body_refused=True))
        native = release["native_performance"]
        ledger = dict(runs=0, steps={}, relocated=None)
        fresh, validated, state = [], [], {}

        def run(name, *command):
            if name in ledger["steps"]:
                return
            release["timing_window"](name, 1, ledger, state, lambda: None)
            fresh.append(name)
            if name == "runreport":
                (saved / "index.html").write_text("complete")
            else:
                dest = build / name
                dest.mkdir()
                (dest / "result.json").write_text(json.dumps(data if name == "runbench" else {}))
                (dest / "samples.jsonl").write_text(name)
                if name == "runbench":
                    for item in ("c.o", "rust.o", "bin-pel", "pel.asm"):
                        (dest / item).write_text(item)
                    (dest / "client.kit").mkdir()
                    (dest / "client.kit/policy").write_text("approved")
            log = out / (name + ".log")
            log.write_text(name)
            paths = release["stage_reports"](out, work, name)
            artifacts = {str(p): release["artifact_key"](p) for p in paths}
            ledger["steps"][name] = dict(run=ledger["runs"], artifacts=artifacts, log=release["sha"](log))
            ledger["keep"] = release["entries"](out, work, build)

        def attempt():
            if ledger["runs"]:
                resume_files(out, work, ledger, Ledger.old)
            ledger["runs"] += 1
            return native(run, work, out, kit, {}, {}, reported="runreport" in ledger["steps"])

        def no_copy(*args, **kwargs):
            self.fail(f"rewrote completed evidence: {args}")

        checks = dict(check_live=lambda *a: None, evaluate=lambda *a: verdict,
                      validate=lambda *a: validated.append(ledger["runs"]))
        with patch.dict(native.__globals__, snapshot=lambda work: Ledger.old), patch.object(runpy, "run_path", return_value=checks):
            with self.assertRaises(SystemExit) as stop:
                attempt()
            self.assertEqual((stop.exception.code, state["paused_before"]), (75, "runcontrol"))
            self.assertFalse(saved.exists())
            self.assertEqual(fresh, ["runbench"])
            first = attempt()
            self.assertEqual((saved / "client.kit/policy").read_text(), "approved")
            self.assertEqual((saved / "controls/samples.jsonl").read_text(), "runcontrol")
            with patch.multiple(release["shutil"], copy=no_copy, copyfile=no_copy, copytree=no_copy):
                self.assertEqual(attempt(), first)
                self.assertEqual(validated, [2, 3])
                self.assertEqual(fresh, ["runbench", "runcontrol", "runreport"])
                for path in (saved / "result.json", saved / "controls/result.json"):
                    original = path.read_bytes()
                    path.write_bytes(original + b" ")
                    with self.assertRaisesRegex(SystemExit, "native results changed"):
                        native(run, work, out, kit, {}, {}, reported=True)
                    with self.assertRaisesRegex(SystemExit, "artifact for runreport changed"):
                        attempt()
                    path.write_bytes(original)


if __name__ == "__main__":
    unittest.main()
