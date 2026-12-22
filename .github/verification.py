import datetime
import json
import os
from pathlib import Path
import re
import subprocess


JOBS = {"compiler", "programs", "preview", "linux-installer"}
MATCH = "Confirm the pull request and checkout have the same tree"


def api(endpoint):
    raw = subprocess.check_output(["gh", "api", endpoint], timeout=15)
    return json.loads(raw)


def verified(repo, tree, current, now, read=api):
    prefix = f"repos/{repo}/actions"
    recent = read(f"{prefix}/workflows/preview.yml/runs?event=pull_request&per_page=30")
    for run in recent["workflow_runs"]:
        number = run["id"]
        if number == current or (run.get("head_commit") or {}).get("tree_id") != tree:
            continue
        if (
            run["event"] != "pull_request"
            or run["path"] != ".github/workflows/preview.yml"
            or run["repository"]["full_name"] != repo
            or (run.get("head_repository") or {}).get("full_name") != repo
        ):
            continue
        age = now - datetime.datetime.fromisoformat(
            run["created_at"].replace("Z", "+00:00")
        )
        if (
            type(number) is not int
            or not datetime.timedelta(0) <= age < datetime.timedelta(days=7)
            or run["head_sha"] != run["head_commit"]["id"]
            or run["status"] != "completed"
            or run["conclusion"] != "success"
        ):
            return None
        data = read(f"{prefix}/runs/{number}/jobs?filter=latest&per_page=100")
        jobs = data["jobs"]
        if len(jobs) != data["total_count"] or len(jobs) != len(JOBS) + 1:
            return None
        if any(
            job["run_id"] != number
            or job["head_sha"] != run["head_sha"]
            or job["status"] != "completed"
            for job in jobs
        ):
            return None
        checks = {job["name"]: job for job in jobs}
        if (
            checks.keys() != JOBS | {"tree"}
            or checks["tree"]["conclusion"] != "success"
        ):
            return None
        results = {checks[name]["conclusion"] for name in JOBS}
        if results == {"skipped"}:
            continue
        if results == {"success"} and any(
            step["name"] == MATCH and step["conclusion"] == "success"
            for step in checks["tree"]["steps"]
        ):
            return number
        return None
    return None


def same_tree(head, tree):
    if not re.fullmatch("[0-9a-f]{40}", head):
        return False
    other = subprocess.run(
        ["git", "rev-parse", "--verify", "--quiet", head + "^{tree}"],
        capture_output=True,
        text=True,
    )
    return other.returncode == 0 and other.stdout.strip() == tree


def main():
    env = os.environ
    repo = env["GITHUB_REPOSITORY"]
    commit = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
    if commit != env["GITHUB_SHA"]:
        raise ValueError("checkout does not match the requested commit")
    tree = subprocess.check_output(
        ["git", "rev-parse", "HEAD^{tree}"], text=True
    ).strip()
    event = env["GITHUB_EVENT_NAME"]
    match = event == "pull_request" and same_tree(env["PR_HEAD"], tree)
    prior = None
    if event in ("push", "pull_request") and env["GITHUB_RUN_ATTEMPT"] == "1":
        try:
            prior = verified(
                repo,
                tree,
                int(env["GITHUB_RUN_ID"]),
                datetime.datetime.now(datetime.timezone.utc),
            )
        except (
            OSError,
            subprocess.SubprocessError,
            KeyError,
            ValueError,
            TypeError,
            AttributeError,
        ) as error:
            print(
                f"Could not confirm a previous run ({type(error).__name__}). Running the full checks."
            )
    with Path(env["GITHUB_OUTPUT"]).open("a") as output:
        print("match=" + str(match).lower(), file=output)
        print("verified=" + str(prior is not None).lower(), file=output)
    with Path(env["GITHUB_STEP_SUMMARY"]).open("a") as summary:
        if prior is None:
            print(f"Running the full checks on tree `{tree}`.", file=summary)
        else:
            url = f"{env['GITHUB_SERVER_URL']}/{repo}/actions/runs/{prior}"
            print(
                f"Tree `{tree}` passed all four checks in [run {prior}]({url}). The preview is available there.",
                file=summary,
            )


if __name__ == "__main__":
    main()
