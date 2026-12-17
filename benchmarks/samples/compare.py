import argparse
import json
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
bench = runpy.run_path(str(HERE.parent / "factbench.py"))
SCHEMA = "pel-samples-1"
WIDTHS = {"code": 1, "temp": 2, "delta": 4, "shift": 4, "value": 2, "tick": 4}
OPERATIONS = {op + "_" + name: width for name, width in WIDTHS.items()
              for op in (("get", "set", "wrap") if name in ("code", "temp") else ("get", "set"))}


def suite(args=None):
    return dict(library="samples", widths=OPERATIONS, modes=dict(previous="guided", pel="guided"),
                facts=dict(previous="0", pel="memory"), stable=[], layouts=[[1, i] for i in range(4)])


def sources(args=None):
    folder = ROOT / "examples/samples"
    files = {name: (folder / name).read_bytes()
             for name in ("pel.toml", "pel.lib.json", "storage.peli", *(n + ".pel" for n in OPERATIONS))}
    manifest = json.loads(files["pel.lib.json"])
    bench["require"](OPERATIONS.keys() == manifest["read_windows"].keys() == set(manifest["exports"]),
                     "unexpected signed sample interface")
    return files


def policy(args=None):
    return ROOT / "hol/clients/samples.policy"


def inputs(args=None):
    return bench["inventory"](__file__, sources(), policy(), HERE, "samples")


def validate(output, data):
    bench["validate"](output, data, SCHEMA, suite(), inputs(), policy(), (98, 112))


def main():
    bench["run"](argparse.ArgumentParser(), SCHEMA, suite, inputs, lambda args: HERE, sources, policy, validate)


if __name__ == "__main__":
    main()
