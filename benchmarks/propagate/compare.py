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
RECORD = ROOT / "experiments/devloop/propagate-m110.json"
POLICY = ROOT / "hol/clients/propagate.policy"
shared = runpy.run_path(str(COMMON))
facts = shared["facts"]
require, common, report, PROVED, work, base, layouts = (facts[k] for k in ("require", "common", "report", "PROVED", "work", "base", "layouts"))
SCHEMA = "pel-propagate-1"
CONTROL = HERE / "control.policy"
MATCH = HERE / "control/append_pair.pel"


def sources(previous):
    root = ROOT / "examples/propagate"
    files = {f.name: f.read_bytes() for f in [root / "pel.toml", root / "pel.lib.json", *sorted(root.glob("*.pel"))]}
    for family in ("attempts", "fallible"):
        folder = root.parent / family
        for item in (folder / "pel.pkg.json", *sorted(folder.glob("*.pel"))):
            path = MATCH if previous and item.name == MATCH.name else item
            files["../" + family + "/" + item.name] = path.read_bytes()
    return files


def suite():
    return dict(library="propagate", widths=dict(consume=2, pair64=16, pair8=2), modes=dict.fromkeys(PROVED, "guided"),
                facts=dict.fromkeys(PROVED, "auto"), stable=["consume"], layouts=[[1, index] for index in range(4)])


def inputs():
    result = facts["inventory"](__file__, sources(False), POLICY, HERE, "propagate", [COMMON, RECORD, CONTROL, MATCH])
    result["sources"]["previous"] = {k: hashlib.sha256(v).hexdigest() for k, v in sources(True).items()}
    result["policies"]["previous"] = facts["sha"](CONTROL)
    return result


class Comparison(facts["Comparison"]):
    def sources(self, lane, app):
        for family in ("attempts", "fallible"):
            (app.parent / family).mkdir(exist_ok=True)
        self.files = sources(lane == "previous")
        return super().sources(lane, app)

    def policy(self, lane):
        return CONTROL if lane == "previous" else self.approval


def interfaces(data):
    stored = json.loads(RECORD.read_bytes())["propagate"]["verified"]
    proof = stored["functions"]
    count = sum(len(item["proofs"]) for item in proof.values())
    policy = json.loads(POLICY.read_bytes())
    require(policy["name"] == "propagate" and policy["abi"] == "arm64-registers-1"
            and policy["exports"].keys() == {"propagate_" + op for op in data["suite"]["widths"]}, "wrong result ABI")
    for lane, path in (("previous", CONTROL), ("pel", POLICY)):
        selected = json.loads(path.read_bytes())
        receipt = data["receipts"][lane]
        require(receipt["verified"] is True and receipt["exports"].keys() == proof.keys() == selected["exports"].keys()
                == policy["exports"].keys() and all(receipt[k] == policy[k] == selected[k] for k in ("format", "name", "abi")),
                "unexpected propagation receipt")
        for name, rule in selected["exports"].items():
            op = name.removeprefix("propagate_")
            entry = receipt["exports"][name]
            origin = data["origins"][lane][op]
            require(all(rule[k] == policy["exports"][name][k] for k in
                        ("parameters", "output", "contract_sha256", "model_sha256", "axioms", "definitions_sha256"))
                    and set(entry["checked_theorems"]) == rule["theorem_sha256"].keys()
                    and entry["stack_bytes"] == origin["stack"] == rule["stack_bytes"] and not origin["given"]
                    and entry["function_sha256"] == origin["code"], "different contract for " + name)
            if lane == "pel":
                require(origin["bytes"] == proof[name]["bytes"] and stored["code"][name] == origin["code"],
                        "unexpected result machine " + name)
            a, b = (data["receipts"][k]["body_sha256"][name] for k in PROVED)
            require((a == b) == (op in data["suite"]["stable"]), "unexpected change to " + name)
        builds = data["builds"][lane]
        require(count > 0 and all(row["project_proofs"] == dict(regenerated=count, reused=0)
                                  for row in [builds["first"], *builds["clean"]])
                and all(row["project_proofs"] == dict(regenerated=0, reused=count) for row in builds["unchanged"]),
                "wrong result proof reuse")


def validate(output, data):
    shared["validate"](output, data, SCHEMA, suite(), inputs(), interfaces)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("--bin", type=Path, required=True)
    parser.add_argument("--quick", action="store_true")
    parser.add_argument("--keep-work", action="store_true")
    args, idle = work["options"](parser)
    args.output, args.bin = args.output.resolve(), args.bin.resolve()
    require(sys.platform == "darwin" and os.uname().machine == "arm64", "requires ARM64 macOS")
    args.output.mkdir(parents=True)
    config = common["settings"](args.quick)
    data = dict(schema=SCHEMA, passed=False, config=config, suite=suite(), inputs=inputs())
    path = args.output / "result.json"
    with base["partial_result"](path, data, idle):
        with work["workspace"](args.output, data, not args.keep_work) as scratch:
            run = Comparison(args, scratch, data, HERE, sources(False), POLICY)
            run.run(config["builds"], args.quick, idle)
            layouts["samples"](run, data, idle)
        idle.record(data)
        data["summary"] = report["summarize"](data)
        validate(args.output, data)
        data["passed"] = True
        base["write"](path, data)
        print(data["summary"]["overall"]["all"], flush=True)


if __name__ == "__main__":
    main()
