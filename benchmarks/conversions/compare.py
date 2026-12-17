import argparse
import json
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
bench = runpy.run_path(str(HERE.parent / "factbench.py"))
require = bench["require"]
OPERATIONS = ("extend8", "extend16", "bits8", "bits16", "low8", "low16", "plus8", "minus16",
              "next8", "prev16", "checked8", "checked16", "bump8", "bump16")
SCHEMA = "pel-conversions-1"


def suite(args=None):
    return dict(library="conversions", widths=dict.fromkeys(OPERATIONS, 0),
                modes=dict(previous="lean", pel="guided"), facts=dict(previous="0", pel="0"),
                stable=[], layouts=[[1, index] for index in range(4)])


def policy(args=None):
    return HERE / "arm64.policy"


def sources(args=None):
    root = ROOT / "examples/conversions"
    files = {n: (root / n).read_bytes() for n in ["pel.toml", "pel.lib.json", *(op + ".pel" for op in OPERATIONS)]}
    manifest = json.loads(files["pel.lib.json"])
    require(list(OPERATIONS) == manifest["exports"] and files["pel.toml"].count(b"x86_64 = true\n") == 1,
            "missing conversion ABI")
    files["pel.toml"] = files["pel.toml"].replace(b"x86_64 = true\n", b"")
    return files


def inputs(args=None):
    return bench["inventory"](__file__, sources(), policy(), HERE, "conversions")


def validate(output, data):
    bench["validate"](output, data, SCHEMA, suite(), inputs(), policy(), (98, 98))
    reference = json.loads((ROOT / "hol/clients/conversions.policy").read_bytes())["exports"]
    for key, rule in json.loads(policy().read_bytes())["exports"].items():
        dual = reference[key]
        for field in ("model_sha256", "contract_sha256", "review", "parameters", "result", "axioms"):
            require(rule.get(field) == dual.get(field), "unmatched signed contract " + key)
        require(set(rule["theorem_sha256"]) | {"xprogram_machine_code", "xprogram_sized"} == set(dual["theorem_sha256"]),
                "missing scalar proof " + key)


def main():
    bench["run"](argparse.ArgumentParser(), SCHEMA, suite, inputs, lambda args: HERE, sources, policy, validate)


if __name__ == "__main__":
    main()
