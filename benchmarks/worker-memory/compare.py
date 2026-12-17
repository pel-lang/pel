import argparse
import hashlib
import json
from pathlib import Path
import runpy


ROOT = Path(__file__).resolve().parents[2]
RECORD = ROOT / "experiments/devloop/worker-m88"
CHECK = runpy.run_path(str(ROOT / "hol/editbudget.py"))
require = CHECK["require"]


def validate(data, limits):
    assessed = CHECK["assess"](data, json.loads(limits))
    require(data["budget"] == dict(assessed, sha256=hashlib.sha256(limits).hexdigest())
            and data["passed"] is assessed["passed"], "worker budget disagrees with raw measurements")
    if assessed["failures"]:
        require(data["error"] == "edit regression\n" + "\n".join(assessed["failures"])
                and all(" peak_mib " in reason for reason in assessed["failures"]), "other worker regression")
    return assessed["checks"]


def compare(before, after, limits):
    base, candidate = (validate(report, limits) for report in (before, after))
    require(after["passed"] and before["tools"]["pel"] != after["tools"]["pel"]
            and dict(before["tools"], pel=after["tools"]["pel"]) == after["tools"]
            and before["replay_tools"] == after["replay_tools"] and before["invalidation"] == after["invalidation"],
            "different replay, prover or invalidation settings")
    results = {}
    for project in CHECK["FIXTURES"]:
        left, right = before["trials"][project], after["trials"][project]
        for key in ("target", "compiler", "files", "jobs", "cpu", "os", "python", "harness", "cache", "kept_proofs"):
            require(left[key] == right[key], "different " + key + " for " + project)
        a, b = left["phases"], right["phases"]
        require(list(a) == list(b), "different request order")
        for name, old in a.items():
            new = b[name]
            require(old.keys() == new.keys()
                    and all(old[k] == new[k] for k in old.keys() - {"profile", "process", "generated_s"}),
                    "changed request evidence for " + project + "/" + name)
        results[project] = dict(requests=len(a), before=base[project]["values"], after=candidate[project]["values"])
    return results


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("before", type=Path, nargs="?", default=RECORD / "control.json")
    parser.add_argument("after", type=Path, nargs="?", default=RECORD / "after.json")
    parser.add_argument("--budget", type=Path, default=ROOT / "hol/edit.json")
    args = parser.parse_args()
    print(json.dumps(compare(json.loads(args.before.read_bytes()), json.loads(args.after.read_bytes()),
                             args.budget.read_bytes()), indent=2))


if __name__ == "__main__":
    main()
