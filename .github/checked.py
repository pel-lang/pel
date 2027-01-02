import json
import os
import re
import subprocess
from datetime import datetime
from pathlib import Path


def api(path):
    endpoint = f"repos/{os.environ['GITHUB_REPOSITORY']}/{path}"
    return json.loads(subprocess.check_output(["gh", "api", endpoint], timeout=7))


def stamp(value):
    return datetime.strptime(value, "%Y-%m-%dT%H:%M:%SZ")


def successful(record):
    return record["status"] == "completed" and record["conclusion"] == "success"


def matches(commit, tree, parents):
    data = api(f"git/commits/{commit}")
    return (data["sha"] == commit and data["tree"]["sha"] == tree
            and [p["sha"] for p in data["parents"]] == parents)


def linear_review(commits, base, head, tree):
    if not commits or commits[-1]["commit"]["tree"]["sha"] != tree:
        return False
    parent = base
    seen = {base}
    for commit in commits:
        sha = commit["sha"]
        if (not re.fullmatch("[0-9a-f]{40}", sha) or sha in seen
                or [p["sha"] for p in commit["parents"]] != [parent]):
            return False
        seen.add(sha)
        parent = sha
    return parent == head


def prior_check():
    event = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_bytes())
    repo = os.environ["GITHUB_REPOSITORY"]

    def local(repository):
        return repository["id"] == event["repository"]["id"] and repository["full_name"] == repo

    sha = os.environ["GITHUB_SHA"]
    base = event["before"]
    if (event["ref"] != "refs/heads/main" or event["forced"] is not False or event["after"] != sha
            or event["repository"]["full_name"] != repo or not re.fullmatch("[0-9a-f]{40}", base)):
        return None

    current = int(os.environ["GITHUB_RUN_ID"])
    push = api(f"actions/runs/{current}")
    if (push["id"] != current or push["event"] != "push" or push["run_attempt"] != 1
            or push["head_sha"] != sha or push["head_commit"]["id"] != sha
            or push["path"] != ".github/workflows/check.yml" or not local(push["repository"])):
        return None

    tree = push["head_commit"]["tree_id"]
    checkout = subprocess.check_output(["git", "rev-parse", "HEAD", "HEAD^{tree}"], text=True, timeout=7)
    if checkout.splitlines() != [sha, tree]:
        return None
    if not re.fullmatch("[0-9a-f]{40}", tree) or not matches(sha, tree, [base]):
        return None
    pr, = api(f"commits/{sha}/pulls")
    head = pr["head"]["sha"]
    if (pr["state"] != "closed" or pr["merge_commit_sha"] != sha or pr["base"]["ref"] != "main"
            or pr["base"]["sha"] != base or not local(pr["base"]["repo"]) or not local(pr["head"]["repo"])
            or head == sha
            or not re.fullmatch("[0-9a-f]{40}", head)):
        return None

    number = int(pr["number"])
    commits = api(f"pulls/{number}/commits?per_page=100")
    if not linear_review(commits, base, head, tree):
        return None

    workflow = int(push["workflow_id"])
    runs = api(f"actions/workflows/{workflow}/runs?event=pull_request&head_sha={head}")
    run, = runs["workflow_runs"]
    if (runs["total_count"] != 1 or not successful(run) or run["event"] != "pull_request"
            or run["workflow_id"] != workflow or run["path"] != push["path"]
            or not local(run["repository"]) or not local(run["head_repository"])
            or run["head_sha"] != head or run["head_commit"]["id"] != head
            or run["head_commit"]["tree_id"] != tree):
        return None

    recorded = re.fullmatch(f"PR {number} on {base} at ([0-9a-f]{{40}})", run["display_title"])
    if not recorded or not matches(recorded[1], tree, [base, head]):
        return None

    previous, attempt = int(run["id"]), int(run["run_attempt"])
    finished, merged = stamp(run["updated_at"]), stamp(pr["merged_at"])
    jobs = api(f"actions/runs/{previous}/attempts/{attempt}/jobs")
    job, = jobs["jobs"]
    if (jobs["total_count"] != 1 or not successful(job) or job["name"] != "check"
            or job["run_id"] != previous or job["run_attempt"] != attempt or job["head_sha"] != head
            or job["labels"] != ["ubuntu-24.04-arm"]
            or not stamp(job["completed_at"]) <= finished <= merged <= stamp(push["created_at"])):
        return None
    passed = {s["name"] for s in job["steps"] if successful(s)}
    if (not any(name.startswith("Run actions/checkout@") for name in passed)
            or "Build and test the compiler, the prover and the checker" not in passed
            or "Run Pel programs and check a linked component" not in passed):
        return None

    return previous


if __name__ == "__main__":
    if previous := prior_check():
        print(previous)
