import argparse
import json
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
shared = runpy.run_path(str(HERE.parent / "contractbench.py"))
facts = shared["facts"]
require, common, report, PROVED = (facts[k] for k in ("require", "common", "report", "PROVED"))
OPERATIONS = ("reduce", "narrow", "bucket", "pair")
SCHEMA = "pel-return-facts-1"


def suite(args=None):
    return dict(library="returns", widths=dict.fromkeys(OPERATIONS, 0), modes={k: "guided" for k in PROVED},
                facts=dict(previous="1", pel="exports"), stable=["reduce"],
                layouts=[[1, index] for index in range(4)])


def policy(args=None):
    return ROOT / "hol/clients/returns.policy"


def sources(args=None):
    root = ROOT / "examples/returns"
    files = [op + suffix for op in OPERATIONS for suffix in (".pel", ".peli")]
    files = {n: (root / n).read_bytes() for n in ["pel.toml", "pel.lib.json", *files]}
    manifest = json.loads(files["pel.lib.json"])
    require(list(OPERATIONS) == manifest["exports"], "incomplete exports")
    return files


def inputs(args=None):
    return facts["inventory"](__file__, sources(), policy(), HERE, "returns", [HERE.parent / "contractbench.py"])


def check_interfaces(data):
    approved = json.loads(policy().read_bytes())
    require(approved["name"] == "returns" and approved["abi"] == "arm64-registers-1"
            and approved["exports"].keys() == {"returns_" + op for op in OPERATIONS}, "unexpected contract")
    counts = {}
    for lane in PROVED:
        receipt = data["receipts"][lane]
        require(receipt["verified"] is True and receipt["exports"].keys() == approved["exports"].keys()
                and all(receipt[k] == approved[k] for k in ("format", "abi", "name")), "different library")
        for op in OPERATIONS:
            key = "returns_" + op
            entry, rule = receipt["exports"][key], approved["exports"][key]
            require(set(entry["checked_theorems"]) == rule["theorem_sha256"].keys()
                    and entry["stack_bytes"] == rule["stack_bytes"] == data["origins"][lane][op]["stack"]
                    and rule["stack_bytes"] % 16 == 0 and bool(rule["stack_bytes"]) == (op != "reduce")
                    and rule["axioms"] == ["eta", "infinity", "select"], "different ABI for " + key)
        costs = data["builds"][lane]
        count = counts[lane] = costs["first"]["project_proofs"]["regenerated"]
        require(type(count) is int and count > 0
                and all(row["project_proofs"] == dict(regenerated=count, reused=0)
                        for row in [costs["first"], *costs["clean"]])
                and all(row["project_proofs"] == dict(regenerated=0, reused=count) for row in costs["unchanged"]),
                "unexpected project reuse")
    require(counts["pel"] == counts["previous"] + 4, "wrong number of public result proofs")
    for name in OPERATIONS:
        key = "returns_" + name
        old, new = (data["receipts"][k]["body_sha256"][key] for k in PROVED)
        require((old == new) == (name in data["suite"]["stable"]), "unexpected result propagation " + key)


def validate(output, data):
    shared["validate"](output, data, SCHEMA, suite(), inputs(), check_interfaces)


def main():
    facts["run"](argparse.ArgumentParser(), SCHEMA, suite, inputs, lambda args: HERE, sources, policy, validate)


if __name__ == "__main__":
    main()
