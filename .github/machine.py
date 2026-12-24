import json
import os
from pathlib import Path
import subprocess


def missing(jobs):
    found = [job for job in jobs if job["name"] == "preview"]
    return (
        len(found) == 1
        and found[0]["status"] == "completed"
        and found[0]["conclusion"] == "cancelled"
        and not found[0]["steps"]
    )


def main():
    env = os.environ
    raw = subprocess.check_output(
        [
            "gh",
            "api",
            f"repos/{env['GITHUB_REPOSITORY']}/actions/runs/{env['GITHUB_RUN_ID']}"
            f"/attempts/{env['GITHUB_RUN_ATTEMPT']}/jobs?per_page=100",
        ],
        timeout=30,
    )
    absent = missing(json.loads(raw)["jobs"])
    with Path(env["GITHUB_OUTPUT"]).open("a") as output:
        print("missing=" + str(absent).lower(), file=output)
    if absent:
        with Path(env["GITHUB_STEP_SUMMARY"]).open("a") as summary:
            print(
                "GitHub had no macOS 26 machine, so `preview` ran no step. "
                "`preview-15` runs the same steps on macOS 15.",
                file=summary,
            )


if __name__ == "__main__":
    main()
