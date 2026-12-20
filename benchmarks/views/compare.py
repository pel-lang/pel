import argparse
import hashlib
import json
import os
from pathlib import Path
import runpy
import sys


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
COMMON = HERE.parent / "contractbench.py"
RECORD = ROOT / "experiments/devloop/views-m110.json"
POLICY = ROOT / "hol/clients/views.policy"
shared = runpy.run_path(str(COMMON))
facts = shared["facts"]
require, common, report, PROVED, work, base, layouts = (facts[k] for k in ("require", "common", "report", "PROVED", "work", "base", "layouts"))
SCHEMA = "pel-returned-views-1"
RANGES = {
    "tail(s, at)": "&s[at..s.len()]",
    "tail(s, start)": "&s[start..s.len()]",
    "prefix(rest, count)": "&rest[0..count]",
    "matching(s, key)": "&s[0..key.len()]",
    "target(s, at, count)": "&mut s[at..at + count]",
    "prefix(block, 1)": "&block[0..1]",
    "target(s, at, 1)": "&mut s[at..at + 1]",
    "let high = target(s, at + 1, 1)": "let next: usize = at + 1;\n    let high = &mut s[next..next + 1]",
    "words(s, at, s.len())": "&mut s[at..s.len()]",
    "words(rest, 0, 1)": "&mut rest[0..1]",
}


def sources(direct):
    root = ROOT / "examples/views"
    pkg = root.parent / "borrows"
    files = {f.name: f.read_bytes() for f in [root / "pel.toml", root / "pel.lib.json", *sorted(root.glob("*.pel"))]}
    if direct:
        for old, new in RANGES.items():
            require(any(old.encode() in v for v in files.values()), "missing explicit range " + old)
            files = {k: v.replace(old.encode(), new.encode()) for k, v in files.items()}
    files.update({"../borrows/" + f.name: f.read_bytes() for f in [pkg / "pel.pkg.json", pkg / "parts.peli"]})
    return files


def suite(direct):
    widths = dict(extract=1, length=0, limit=1, patch=2, put16=2, replace=16)
    return dict(library="views", widths=widths, modes=dict.fromkeys(PROVED, "guided"), direct=direct,
                facts=dict(previous="memory", pel="auto"), stable=["limit", "patch", "put16", "replace"],
                layouts=[[1, index] for index in range(4)])


def inputs(direct):
    result = facts["inventory"](__file__, sources(False), POLICY, HERE, "views", [COMMON, RECORD])
    result["sources"]["previous"] = {k: hashlib.sha256(v).hexdigest() for k, v in sources(direct).items()}
    return result


class Comparison(facts["Comparison"]):
    def sources(self, lane, app):
        (app.parent / "borrows").mkdir(exist_ok=True)
        self.files = sources(self.suite["direct"] and lane == "previous")
        return super().sources(lane, app)


def interfaces(data):
    stored = json.loads(RECORD.read_bytes())["views"]
    policy = json.loads(POLICY.read_bytes())
    require(policy["name"] == "views" and policy["abi"] == "arm64-registers-1"
            and policy["exports"].keys() == {"views_" + op for op in data["suite"]["widths"]}, "wrong views ABI")
    for lane in PROVED:
        proof = stored["control"] if lane == "previous" else stored["steps"][0]["inventory"]
        receipt = data["receipts"][lane]
        require(receipt["verified"] is True and receipt["exports"].keys() == proof.keys() == policy["exports"].keys()
                and all(receipt[field] == policy[field] for field in ("format", "name", "abi")), "unexpected views receipt")
        count = sum(len(item["proofs"]) for item in proof.values())
        for name, rule in policy["exports"].items():
            entry = receipt["exports"][name]
            origin = data["origins"][lane][name.removeprefix("views_")]
            require(set(entry["checked_theorems"]) == rule["theorem_sha256"].keys()
                    and entry["stack_bytes"] == origin["stack"] == rule["stack_bytes"] and not origin["given"]
                    and entry["function_sha256"] == origin["code"] == proof[name]["code"]
                    and origin["bytes"] == proof[name]["bytes"], "different view machine for " + name)
        builds = data["builds"][lane]
        require(count > 0 and all(row["project_proofs"] == dict(regenerated=count, reused=0)
                                  for row in [builds["first"], *builds["clean"]])
                and all(row["project_proofs"] == dict(regenerated=0, reused=count) for row in builds["unchanged"]),
                "wrong view proof reuse")


def validate(output, data, direct=True):
    shared["validate"](output, data, SCHEMA, suite(direct), inputs(direct), interfaces)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("--bin", type=Path, required=True)
    parser.add_argument("--same-source", action="store_true")
    parser.add_argument("--quick", action="store_true")
    parser.add_argument("--keep-work", action="store_true")
    args, idle = work["options"](parser)
    args.output, args.bin = args.output.resolve(), args.bin.resolve()
    require(sys.platform == "darwin" and os.uname().machine == "arm64", "requires ARM64 macOS")
    args.output.mkdir(parents=True)
    direct = not args.same_source
    config = common["settings"](args.quick)
    data = dict(schema=SCHEMA, passed=False, config=config, suite=suite(direct), inputs=inputs(direct))
    path = args.output / "result.json"
    with base["partial_result"](path, data, idle):
        with work["workspace"](args.output, data, not args.keep_work) as scratch:
            run = Comparison(args, scratch, data, HERE, sources(False), POLICY)
            run.run(config["builds"], args.quick, idle)
            layouts["samples"](run, data, idle)
        idle.record(data)
        data["summary"] = report["summarize"](data)
        validate(args.output, data, direct)
        data["passed"] = True
        base["write"](path, data)
        print(data["summary"]["overall"]["all"], flush=True)


if __name__ == "__main__":
    main()
