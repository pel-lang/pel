import argparse
import json
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
facts = runpy.run_path(str(HERE.parent / "factbench.py"))
require, common, report, PROVED = (facts[k] for k in ("require", "common", "report", "PROVED"))
OPERATIONS = dict.fromkeys((
    "index", "index_edge", "within", "within_edge", "sorted", "clamped", "equal", "lower",
    "after", "nonzero", "bucket", "bump", "different", "region", "region_edge", "fixed",
), 0)
SCHEMA = "pel-decisions-1"
NATIVE = ("ordinary", "informed")


def suite(native):
    require(native in NATIVE, "unknown native comparison")
    return dict(library="decisions", widths=OPERATIONS, modes={k: "guided" for k in PROVED},
                facts=dict(previous="0", pel="1"), native=native, stable=["index_edge", "within_edge", "region_edge"],
                layouts=[[1, index] for index in range(4)])


def policy(args=None):
    return ROOT / "hol/clients/decisions.policy"


def sources(args=None):
    root = ROOT / "examples/decisions"
    files = {n: (root / n).read_bytes() for n in ["pel.toml", "pel.lib.json", *(op + ".pel" for op in OPERATIONS)]}
    manifest = json.loads(files["pel.lib.json"])
    require(list(OPERATIONS) == manifest["exports"], "incomplete decisions exports")
    return files


def inputs(args=None):
    extra = [HERE / n for n in ("informed.c", "informed.rs", "functions.rs")]
    return facts["inventory"](__file__, sources(), policy(), HERE, "decisions", extra)


def validate(output, data):
    facts["validate"](output, data, SCHEMA, suite(data["suite"]["native"]), inputs(), policy(), (112, 128))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--native", choices=NATIVE, default="informed")
    facts["run"](parser, SCHEMA, lambda args: suite(args.native), inputs, lambda args: HERE, sources, policy, validate)


if __name__ == "__main__":
    main()
