import datetime
import json
import os
from pathlib import Path
import re
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).parent))
import command_tree


JOBS = {
    "compiler",
    "programs",
    "programs-second",
    "programs-third",
    "programs-fourth",
    "programs-fifth",
    "programs-sixth",
    "preview",
    "linux-installer",
}
SPARE = {"machine", "preview-15"}
MATCH = "Confirm the pull request and checkout have the same tree"


COMMAND_STEPS = (
    "Build tools in the command checkout",
    "Replay Linux command proofs against the final images",
    "Check short writes and independent stream proofs",
    "Check buffered transfers and intermediate observations",
    "Check byte storage, borrowing and the linked command",
)


def api(endpoint):
    raw = subprocess.check_output(["gh", "api", endpoint], timeout=15)
    return json.loads(raw)


def unstarted(jobs):
    waiting = [job for job in jobs if job["conclusion"] != "success"]
    return any(job["conclusion"] == "cancelled" for job in waiting) and all(
        job["conclusion"] in ("cancelled", "skipped") and not job["steps"]
        for job in waiting
    )


def checked(run, prefix, read):
    number = run["id"]
    if run["status"] != "completed" or run["conclusion"] not in (
        "success",
        "failure",
        "cancelled",
    ):
        return None
    data = read(f"{prefix}/actions/runs/{number}/jobs?filter=latest&per_page=100")
    jobs = data["jobs"]
    if len(jobs) != data["total_count"] or len(jobs) != len(JOBS | SPARE) + 1:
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
        checks.keys() != JOBS | SPARE | {"tree"}
        or checks["tree"]["conclusion"] != "success"
    ):
        return None
    if run["conclusion"] != "success":
        return "unstarted" if unstarted(jobs) else None
    if any(checks[name]["conclusion"] != "skipped" for name in SPARE):
        return None
    results = {checks[name]["conclusion"] for name in JOBS}
    if results == {"skipped"}:
        return "skipped"
    if results != {"success"} or not any(
        step["name"] == MATCH and step["conclusion"] == "success"
        for step in checks["tree"]["steps"]
    ):
        return None
    steps = [s for s in checks["preview"]["steps"] if s["name"] in COMMAND_STEPS]
    if tuple(s["name"] for s in steps) != COMMAND_STEPS:
        return None
    if all(s["conclusion"] == "success" for s in steps):
        return "complete"
    if all(s["conclusion"] == "skipped" for s in steps):
        return "partial"
    return None


def verified(repo, tree, current, now, inputs, read=api):
    prefix = f"repos/{repo}"
    recent = read(
        f"{prefix}/actions/workflows/preview.yml/runs?event=pull_request&per_page=30"
    )
    exact = None
    candidates = []
    for run in recent["workflow_runs"]:
        number = run["id"]
        commit = run.get("head_commit") or {}
        previous = commit.get("tree_id", "")
        if (
            number == current
            or type(number) is not int
            or not re.fullmatch("[0-9a-f]{40}", previous)
            or run["event"] != "pull_request"
            or run["path"] != ".github/workflows/preview.yml"
            or run["repository"]["full_name"] != repo
            or (run.get("head_repository") or {}).get("full_name") != repo
        ):
            continue
        age = now - datetime.datetime.fromisoformat(
            run["created_at"].replace("Z", "+00:00")
        )
        if (
            not datetime.timedelta(0) <= age < datetime.timedelta(days=7)
            or run["head_sha"] != commit["id"]
        ):
            if tree == previous:
                return None, None
            continue
        if previous != tree:
            if run["status"] == "completed":
                candidates.append((run, previous))
            continue
        state = checked(run, prefix, read)
        if state is None:
            return None, None
        if state == "complete":
            return number, number
        if state == "partial" and exact is None:
            exact = number

    trees = {}
    for run, previous in candidates[:6]:
        if previous not in trees:
            entries = read(f"{prefix}/git/trees/{previous}?recursive=1")
            trees[previous] = command_tree.prior(entries, previous)
        if trees[previous] != inputs:
            continue
        state = checked(run, prefix, read)
        if state is None:
            break
        if state == "complete":
            return exact, run["id"]
    return None, None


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
    inputs = command_tree.identity(command_tree.listing())
    prior = commands = None
    if event in ("push", "pull_request") and env["GITHUB_RUN_ATTEMPT"] == "1":
        try:
            prior, commands = verified(
                repo,
                tree,
                int(env["GITHUB_RUN_ID"]),
                datetime.datetime.now(datetime.timezone.utc),
                inputs,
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
        print("inputs=" + inputs, file=output)
        print("commands=" + str(commands is not None).lower(), file=output)
        print("verified=" + str(prior is not None).lower(), file=output)
    with Path(env["GITHUB_STEP_SUMMARY"]).open("a") as summary:
        runs = f"{env['GITHUB_SERVER_URL']}/{repo}/actions/runs"
        if prior is not None:
            print(
                f"Tree `{tree}` passed all jobs in [run {prior}]({runs}/{prior}). The preview is available there.",
                file=summary,
            )
        elif commands is None:
            print(f"Running the full checks on tree `{tree}`.", file=summary)
        else:
            print(
                f"Checking tree `{tree}` and building new preview artifacts.",
                file=summary,
            )
        if commands is not None:
            print(
                f"Command inputs `{inputs}` were verified in [run {commands}]({runs}/{commands}).",
                file=summary,
            )


if __name__ == "__main__":
    main()
