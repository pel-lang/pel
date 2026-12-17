import argparse
import json
from pathlib import Path
import runpy


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
COMMON = HERE.parent / "contractbench.py"
RECORD = ROOT / "experiments/devloop/equations-m109.json"
shared = runpy.run_path(str(COMMON))
facts = shared["facts"]
require, common, report, PROVED = (facts[k] for k in ("require", "common", "report", "PROVED"))
CASES = {"returns": "returns", "compose": "composelib"}
SCHEMA = "pel-equations-1"


def folder(name):
    return HERE if name == "compose" else HERE.parent / "returns"


def policy(name):
    return ROOT / "hol/clients" / (name + ".policy")


def sources(name):
    root = ROOT / "examples" / CASES[name]
    files = {f.name: f.read_bytes() for f in [root / "pel.toml", root / "pel.lib.json",
                                              *sorted(root.glob("*.pel")), *sorted(root.glob("*.peli"))]}
    if name == "compose":
        files["pel.toml"] = files["pel.toml"].rstrip() + b'\npath = "driver"\n'
    return files


def suite(name):
    require(name in CASES, "unknown equation workload")
    exports = json.loads(sources(name)["pel.lib.json"])["exports"]
    return dict(library=name, widths=dict.fromkeys(exports, 0), modes=dict.fromkeys(PROVED, "guided"),
                facts=dict(previous="exports", pel="equation"), stable=["reduce"] if name == "returns" else [],
                layouts=[[1, index] for index in range(4)])


def inputs(name):
    return facts["inventory"](__file__, sources(name), policy(name), folder(name), name, [COMMON, RECORD])


def check_interfaces(data):
    name = data["suite"]["library"]
    stored = json.loads(RECORD.read_bytes())["equations"][name]
    approved = json.loads(policy(name).read_bytes())
    require(approved["name"] == name and approved["abi"] == "arm64-registers-1"
            and approved["exports"].keys() == {name + "_" + op for op in data["suite"]["widths"]}, "wrong exports")
    for lane in PROVED:
        receipt, costs = data["receipts"][lane], data["builds"][lane]
        expected = stored["control"] if lane == "previous" else stored["switches"][0]["inventory"]
        count = sum(len(item["proofs"]) for item in expected.values())
        require(receipt["verified"] is True and receipt["exports"].keys() == approved["exports"].keys() == expected.keys()
                and all(receipt[k] == approved[k] for k in ("format", "abi", "name")), "wrong approval")
        for key, rule in approved["exports"].items():
            entry = receipt["exports"][key]
            origin = data["origins"][lane][key.removeprefix(name + "_")]
            require(set(entry["checked_theorems"]) == rule["theorem_sha256"].keys()
                    and entry["stack_bytes"] == rule["stack_bytes"] == origin["stack"] and not origin["given"]
                    and entry["function_sha256"] == origin["code"] == expected[key]["code"]
                    and origin["bytes"] == expected[key]["bytes"], "different checked code " + key)
        require(count > 0 and all(row["project_proofs"] == dict(regenerated=count, reused=0)
                                  for row in [costs["first"], *costs["clean"]])
                and all(row["project_proofs"] == dict(regenerated=0, reused=count) for row in costs["unchanged"]),
                "unexpected equation proof reuse")


def validate(output, data, name):
    shared["validate"](output, data, SCHEMA, suite(name), inputs(name), check_interfaces)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--library", required=True, choices=tuple(CASES))
    facts["run"](parser, SCHEMA, *(lambda args, f=f: f(args.library) for f in (suite, inputs, folder, sources, policy)),
                 lambda path, data: validate(path, data, data["suite"]["library"]))


if __name__ == "__main__":
    main()
