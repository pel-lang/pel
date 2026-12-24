import datetime
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).parent))
import command_tree as bundle
import machine
import verification as ci

NOW = datetime.datetime(2026, 1, 2, tzinfo=datetime.timezone.utc)
TREE = "a" * 40
HEAD = "b" * 40
REPO = "owner/project"


def evidence(number=8, tree=TREE):
    run = dict(
        id=number,
        repository=dict(full_name=REPO),
        head_repository=dict(full_name=REPO),
        path=".github/workflows/preview.yml",
        head_commit=dict(tree_id=tree, id=HEAD),
        head_sha=HEAD,
        status="completed",
        conclusion="success",
        event="pull_request",
        created_at="2026-01-01T00:00:00Z",
    )
    jobs = [
        dict(
            name=name,
            run_id=number,
            head_sha=HEAD,
            status="completed",
            conclusion="success",
            steps=[],
        )
        for name in [
            "tree",
            "compiler",
            "programs",
            "preview",
            "linux-installer",
            "programs-second",
            "programs-third",
            "programs-fourth",
            "programs-fifth",
            "programs-sixth",
        ]
    ]
    jobs += [
        dict(jobs[1], name=name, conclusion="skipped", steps=[])
        for name in sorted(ci.SPARE)
    ]
    jobs[0]["steps"].append(dict(name=ci.MATCH, conclusion="success"))
    jobs[3]["steps"] = [
        dict(name=name, conclusion="success") for name in ci.COMMAND_STEPS
    ]
    return run, jobs


OTHER = "c" * 40


def item(path):
    return dict(path=path, type="blob", mode="100644", sha="d" * 40)


def snapshot(tree=OTHER):
    return dict(
        sha=tree,
        truncated=False,
        tree=[
            item(path)
            for path in sorted(
                bundle.WORKSPACE
                | {
                    ".github/workflows/preview.yml",
                    "hol/systems.py",
                    "pel/src/main.rs",
                    "prover/src/main.rs",
                    "lib/test.pel",
                    "Cargo.lock",
                    "core/src/arm.rs",
                    "benchmarks/readers/run.py",
                }
            )
        ],
    )


def selection(*records, data=None):
    def read(endpoint):
        if "/workflows/preview.yml/runs?" in endpoint:
            return dict(workflow_runs=[run for run, _ in records])
        for run, jobs in records:
            if f"/runs/{run['id']}/jobs?" in endpoint:
                return dict(total_count=len(ci.JOBS | ci.SPARE) + 1, jobs=jobs)
        if f"/git/trees/{OTHER}?recursive=1" in endpoint:
            return snapshot() if data is None else data
        raise AssertionError(endpoint)

    return ci.verified(REPO, TREE, 10, NOW, bundle.prior(snapshot(), OTHER), read)


def decide(*records):
    return selection(*records)[0]


class Verification(unittest.TestCase):
    def test_complete_only(self):
        run, jobs = evidence()
        self.assertEqual(decide((run, jobs)), 8)
        self.assertIsNone(decide((run, jobs[:-1])))
        for job in jobs:
            for bad in {"success", "failure", "skipped", "cancelled", "timed_out"} - {
                job["conclusion"]
            }:
                with patch.dict(job, conclusion=bad):
                    self.assertIsNone(decide((run, jobs)))
            with patch.dict(job, head_sha="c" * 40):
                self.assertIsNone(decide((run, jobs)))
            with patch.dict(job, run_id=7):
                self.assertIsNone(decide((run, jobs)))
        jobs[1]["name"] = "other"
        self.assertIsNone(decide((run, jobs)))

    def test_exact_checkout(self):
        run, jobs = evidence()
        for change in (
            dict(head_commit=dict(id=HEAD, tree_id="c" * 40)),
            dict(head_commit=None),
            dict(head_repository=dict(full_name="fork/project")),
            dict(event="push"),
            dict(path=".github/workflows/other.yml"),
            dict(created_at="2025-12-26T00:00:00Z"),
            dict(id=10),
        ):
            self.assertIsNone(decide((run | change, jobs)))
        jobs[0]["steps"][0]["conclusion"] = "skipped"
        self.assertIsNone(decide((run, jobs)))
        jobs[0]["steps"].clear()
        self.assertIsNone(decide((run, jobs)))

    def test_no_chain_of_skips_or_older_success_after_failure(self):
        latest, jobs = evidence(9)
        for job in jobs[1:]:
            job["conclusion"] = "skipped"
        self.assertIsNone(decide((latest, jobs)))
        self.assertEqual(decide((latest, jobs), evidence()), 8)
        latest["conclusion"] = "failure"
        self.assertIsNone(decide((latest, jobs), evidence()))

    def test_a_job_without_a_runner_has_no_result(self):
        for conclusion in ("failure", "cancelled"):
            for tree, older, expected in (
                (TREE, evidence(7), (7, 7)),
                (OTHER, evidence(7, OTHER), (None, 7)),
            ):
                run, jobs = evidence(9, tree)
                run["conclusion"] = conclusion
                jobs[3].update(conclusion="cancelled", steps=[])
                jobs[4]["conclusion"] = "skipped"
                self.assertEqual(selection((run, jobs)), (None, None))
                self.assertEqual(selection((run, jobs), older), expected)
                started = [dict(name="Set up job", conclusion="success")]
                for index, change in (
                    (3, dict(steps=started)),
                    (3, dict(conclusion="failure")),
                    (3, dict(conclusion="timed_out")),
                    (3, dict(conclusion="skipped")),
                    (1, dict(conclusion="failure")),
                    (2, dict(conclusion="cancelled", steps=started)),
                    (0, dict(conclusion="cancelled", steps=[])),
                    (1, dict(status="in_progress")),
                    (1, dict(head_sha="c" * 40)),
                ):
                    with (
                        self.subTest(index=index, change=change),
                        patch.dict(jobs[index], change),
                    ):
                        self.assertEqual(selection((run, jobs), older), (None, None))
                with patch.dict(run, conclusion="timed_out"):
                    self.assertEqual(selection((run, jobs), older), (None, None))

    def test_the_spare_machine_confirms_no_tree(self):
        run, jobs = evidence(9)
        run["conclusion"] = "cancelled"
        checks = {job["name"]: job for job in jobs}
        steps = checks["preview"]["steps"]
        checks["preview"].update(conclusion="cancelled", steps=[])
        checks["machine"].update(conclusion="success")
        checks["preview-15"].update(conclusion="success", steps=steps)
        self.assertEqual(selection((run, jobs)), (None, None))
        self.assertEqual(selection((run, jobs), evidence(7)), (7, 7))
        checks["preview-15"]["conclusion"] = "failure"
        self.assertEqual(selection((run, jobs), evidence(7)), (None, None))

    def test_the_spare_machine_starts_only_without_a_first_one(self):
        absent = dict(
            name="preview", status="completed", conclusion="cancelled", steps=[]
        )
        other = dict(absent, name="programs")
        self.assertTrue(machine.missing([other, absent]))
        self.assertFalse(machine.missing([other]))
        self.assertFalse(machine.missing([absent, absent]))
        for change in (
            dict(steps=[dict(name="Set up job", conclusion="success")]),
            dict(status="queued", conclusion=None),
            dict(conclusion="failure"),
            dict(conclusion="timed_out"),
            dict(conclusion="skipped"),
            dict(conclusion="success"),
        ):
            with self.subTest(change=change):
                self.assertFalse(machine.missing([other, absent | change]))

    def test_both_machines_run_the_same_steps(self):
        workflow = (Path(__file__).parent / "workflows/preview.yml").read_text()
        jobs = dict(
            re.findall(
                r"^  ([\w-]+):\n((?:    .*\n|\n)+)",
                workflow.split("\njobs:\n")[1],
                re.M,
            )
        )
        self.assertEqual(jobs.keys(), ci.JOBS | ci.SPARE | {"tree"})
        self.assertIn("    runs-on: macos-26\n", jobs["preview"])
        self.assertIn("    steps: &preview\n", jobs["preview"])
        self.assertIn("    runs-on: macos-15\n", jobs["preview-15"])
        self.assertTrue(jobs["preview-15"].endswith("    steps: *preview\n"))
        self.assertIn("needs.machine.outputs.missing == 'true'", jobs["preview-15"])
        self.assertIn(
            "    if: ${{ !cancelled() && "
            '!contains(fromJSON(\'["success", "skipped"]\'), needs.preview.result) }}\n',
            jobs["machine"],
        )

    def test_only_isolated_programs_can_be_reused(self):
        full = evidence(7, OTHER)
        self.assertEqual(selection(full), (None, 7))
        partial = evidence(8)
        for s in partial[1][3]["steps"]:
            s["conclusion"] = "skipped"
        self.assertEqual(selection(partial), (None, None))
        self.assertEqual(selection(partial, full), (8, 7))
        self.assertEqual(selection(partial, (full[0], [])), (None, None))
        later = evidence(9)
        for job in later[1][1:]:
            job["conclusion"] = "skipped"
        self.assertEqual(selection(later, partial, full), (8, 7))
        self.assertEqual(selection(later, partial), (None, None))
        for step in full[1][3]["steps"]:
            for status in ("cancelled", "failure", "skipped", "timed_out"):
                with patch.dict(step, conclusion=status):
                    self.assertEqual(selection(partial, full), (None, None))
        with patch.dict(full[0], conclusion="failure"):
            self.assertEqual(selection(partial, full, evidence(5, OTHER)), (None, None))
        with patch.dict(full[0], created_at="2025-12-26T00:00:00Z"):
            self.assertEqual(selection(partial, full), (None, None))

    def test_command_history_needs_a_matching_checkout(self):
        run, jobs = evidence(7, OTHER)
        for change in (
            dict(head_repository=dict(full_name="other/project")),
            dict(status="in_progress"),
            dict(event="push"),
            dict(id=10),
            dict(path=".github/workflows/other.yml"),
            dict(head_sha=TREE),
        ):
            self.assertEqual(selection((run | change, jobs)), (None, None))
        for name in (
            "tree",
            "preview",
            "programs",
            "programs-second",
            "programs-third",
            "programs-fourth",
            "programs-fifth",
            "programs-sixth",
            "compiler",
            "linux-installer",
        ):
            with patch.dict(
                next(j for j in jobs if j["name"] == name), conclusion="failure"
            ):
                self.assertEqual(selection((run, jobs)), (None, None))
        jobs[0]["steps"].clear()
        self.assertEqual(selection((run, jobs)), (None, None))

    def test_input_changes_and_incomplete_listings(self):
        data = snapshot()
        record = evidence(tree=OTHER)
        for entry in data["tree"]:
            separate = {"core/src/arm.rs", "benchmarks/readers/run.py"}
            expected = (None, 8 if entry["path"] in separate else None)
            for key, value in (("mode", "100755"), ("sha", HEAD)):
                with patch.dict(entry, {key: value}):
                    self.assertEqual(selection(record, data=data), expected)
        data["tree"].append(item("hol/new.pel"))
        self.assertEqual(selection(record, data=data), (None, None))
        data["tree"].pop()
        for change in (
            dict(sha=TREE),
            dict(truncated=True),
            dict(tree=[]),
            dict(tree=data["tree"] + [item("Cargo.lock")]),
        ):
            with self.assertRaises(ValueError):
                selection(record, data=data | change)
        data["tree"].reverse()
        self.assertEqual(selection(record, data=data), (None, 8))

    def test_unrelated_trees_cannot_authorize_all_jobs(self):
        cached = evidence(9, OTHER)
        partial = evidence(8, OTHER)
        for step in partial[1][3]["steps"]:
            step["conclusion"] = "skipped"
        self.assertEqual(selection(partial), (None, None))
        self.assertEqual(selection(partial, cached), (None, 9))
        self.assertEqual(selection(cached, evidence(7)), (7, 7))
        with patch.dict(cached[1][3], steps=cached[1][3]["steps"][:-1]):
            self.assertEqual(selection(cached), (None, None))
        failed = evidence(6)
        failed[0]["conclusion"] = "failure"
        self.assertEqual(selection(cached, failed, evidence(5)), (None, None))

    def test_workflow_runs_each_command_suite_in_isolation(self):
        workflow = (Path(__file__).parent / "workflows/preview.yml").read_text()
        for i, label in enumerate(ci.COMMAND_STEPS):
            self.assertEqual(workflow.count("- name: " + label), 1)
            step = workflow.split("- name: " + label)[1].split("\n      - ")[0]
            self.assertIn("if: needs.tree.outputs.commands != 'true'", step)
            if i == 0:
                self.assertIn(
                    '.github/command_tree.py "$RUNNER_TEMP/commands" "$INPUTS"', step
                )
                self.assertIn('cd "$RUNNER_TEMP/commands"', step)
            else:
                self.assertIn("working-directory: ${{ runner.temp }}/commands", step)
        self.assertEqual(
            workflow.count("if: needs.tree.outputs.commands"), len(ci.COMMAND_STEPS)
        )

    def test_isolated_checkout(self):
        files = bundle.listing()
        identity = bundle.identity(files)
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory) / "commands"
            with self.assertRaises(ValueError):
                bundle.checkout(root, "broken")
            self.assertFalse(root.exists())
            bundle.checkout(root, identity)
            actual = {
                p.relative_to(root).as_posix() for p in root.rglob("*") if p.is_file()
            }
            self.assertEqual(actual, {p for p, *_ in files})
            self.assertTrue(bundle.WORKSPACE <= actual)
            self.assertIn("hol/bytecheck.py", actual)
            self.assertEqual(
                (root / "hol/bytecheck.py").read_bytes(),
                subprocess.check_output(["git", "show", "HEAD:hol/bytecheck.py"]),
            )
            self.assertEqual(
                {p for p in actual if (root / p).stat().st_mode & 0o100},
                {p for p, mode, *_ in files if mode == "100755"},
            )
            self.assertNotIn("core/verify.py", actual)
            self.assertNotIn("benchmarks/readers/run.py", actual)
            with self.assertRaises(FileExistsError):
                bundle.checkout(root, identity)

    def test_live_checkout(self):
        head = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
        tree = subprocess.check_output(
            ["git", "rev-parse", "HEAD^{tree}"], text=True
        ).strip()
        self.assertTrue(ci.same_tree(head, tree))
        self.assertFalse(ci.same_tree(head, TREE))
        self.assertFalse(ci.same_tree("not a revision", tree))
        self.assertFalse(ci.same_tree("0" * 40, tree))

    def test_dispatch_and_missing_history(self):
        with tempfile.TemporaryDirectory() as d:
            out = Path(d) / "output"
            env = dict(
                GITHUB_SHA=subprocess.check_output(
                    ["git", "rev-parse", "HEAD"], text=True
                ).strip(),
                GITHUB_OUTPUT=str(out),
                GITHUB_STEP_SUMMARY=str(Path(d) / "summary"),
                GITHUB_RUN_ATTEMPT="1",
                GITHUB_RUN_ID="9",
                GITHUB_REPOSITORY=REPO,
                GITHUB_SERVER_URL="https://github.com",
                GITHUB_EVENT_NAME="workflow_dispatch",
            )
            with patch.dict(os.environ, env), patch.object(ci, "verified") as lookup:
                ci.main()
                lookup.assert_not_called()
                subprocess.run([sys.executable, "-IB", ci.__file__], check=True)
                self.assertIn("verified=false", out.read_text())
                os.environ["GITHUB_EVENT_NAME"] = "push"
                lookup.side_effect = OSError()
                ci.main()
                self.assertTrue(out.read_text().endswith("verified=false\n"))
                lookup.side_effect = None
                lookup.return_value = (None, 6)
                ci.main()
                self.assertTrue(
                    out.read_text().endswith("commands=true\nverified=false\n")
                )
                lookup.return_value = (7, 7)
                ci.main()
                self.assertTrue(out.read_text().endswith("verified=true\n"))
                os.environ["GITHUB_RUN_ATTEMPT"] = "2"
                ci.main()
                self.assertTrue(out.read_text().endswith("verified=false\n"))
                os.environ["GITHUB_SHA"] = HEAD
                with self.assertRaises(ValueError):
                    ci.main()


if __name__ == "__main__":
    unittest.main()
