import datetime
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).parent))
import verification as ci

NOW = datetime.datetime(2026, 1, 2, tzinfo=datetime.timezone.utc)
TREE = "a" * 40
HEAD = "b" * 40
REPO = "owner/project"


def evidence(number=8):
    run = dict(
        id=number,
        repository=dict(full_name=REPO),
        head_repository=dict(full_name=REPO),
        path=".github/workflows/preview.yml",
        head_commit=dict(tree_id=TREE, id=HEAD),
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
        for name in ["tree", "compiler", "programs", "preview", "linux-installer"]
    ]
    jobs[0]["steps"].append(dict(name=ci.MATCH, conclusion="success"))
    return run, jobs


def decide(*records):
    def read(endpoint):
        if "/workflows/preview.yml/runs?" in endpoint:
            return dict(workflow_runs=[run for run, _ in records])
        for run, jobs in records:
            if f"/runs/{run['id']}/jobs?" in endpoint:
                return dict(total_count=5, jobs=jobs)
        raise AssertionError(endpoint)

    return ci.verified(REPO, TREE, 10, NOW, read)


class Verification(unittest.TestCase):
    def test_complete_only(self):
        run, jobs = evidence()
        self.assertEqual(decide((run, jobs)), 8)
        self.assertIsNone(decide((run, jobs[:-1])))
        for job in jobs:
            for bad in ("failure", "skipped", "cancelled", "timed_out"):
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
                self.assertIn("verified=false", out.read_text())
                os.environ["GITHUB_EVENT_NAME"] = "push"
                lookup.side_effect = OSError()
                ci.main()
                self.assertTrue(out.read_text().endswith("verified=false\n"))
                lookup.side_effect = None
                lookup.return_value = 7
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
