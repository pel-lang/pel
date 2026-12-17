import argparse
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
facts = runpy.run_path(str(HERE.parent / "factbench.py"))
remap = runpy.run_path(str(ROOT / "hol/mapcheck.py"))
require, common, report, PROVED = (facts[k] for k in ("require", "common", "report", "PROVED"))
NATIVE = ("ordinary", "informed")
SCHEMA = "pel-remap-1"
COUNTS = (29, 29)
POLICY = ROOT / "hol/clients/remap.policy"


def suite(native):
    require(native in NATIVE, "wrong native implementation")
    widths = dict.fromkeys(remap["OPS"], 2)
    lengths = (1, 4, 7, 8, 9, 15, 16, 17, 31, 32, 33, 64, 255, 4096, 4097, 1 << 20)
    varied = (7, 8, 15, 16, 31, 64, 4096, 4097, 1 << 20)
    return dict(library="remap", native=native, widths=widths, modes={k: "guided" for k in PROVED},
                facts=dict(previous="scalar", pel="select"), stable=[],
                layouts=[[length, kind] for length in lengths for kind in range(3 if length in varied else 1)])


def project():
    return remap["sources"](ROOT)


def inputs():
    extra = [ROOT / "hol/mapcheck.py", HERE / "informed.c", HERE / "informed.rs"]
    return facts["inventory"](__file__, project(), POLICY, HERE, "remap", extra)


def validate(output, data):
    facts["validate"](output, data, SCHEMA, suite(data["suite"]["native"]), inputs(), POLICY, COUNTS)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--native", choices=NATIVE, required=True)
    facts["run"](parser, SCHEMA, lambda args: suite(args.native), lambda args: inputs(), lambda args: HERE,
                 lambda args: project(), lambda args: POLICY, validate)


if __name__ == "__main__":
    main()
