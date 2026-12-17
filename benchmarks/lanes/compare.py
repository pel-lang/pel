import argparse
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
facts = runpy.run_path(str(HERE.parent / "factbench.py"))
probes = runpy.run_path(str(ROOT / "hol/lanecheck.py"))
require, common, report, PROVED = (facts[k] for k in ("require", "common", "report", "PROVED"))
NATIVE = ("ordinary", "informed")
SCHEMA = "pel-lanes-1"
COUNTS = (28, 28)
POLICY = ROOT / "hol/clients/probes.policy"


def suite(native):
    require(native in NATIVE, "wrong native implementation")
    widths = dict(first_zero=1, common_prefix=2, first_zero_from=1, common_nonzero=2)
    return dict(library="probes", native=native, widths=widths, modes={k: "guided" for k in PROVED},
                facts=dict(previous="scalar", pel="lanes"), stable=[], copies={k: [0, 1] for k in widths},
                layouts=[[length, kind] for length in (15, 16, 31, 128, 4096, 1 << 20) for kind in range(4)])


def project():
    return probes["sources"](ROOT)


def inputs():
    extra = [ROOT / "hol/lanecheck.py", HERE / "informed.c", HERE / "informed.rs"]
    return facts["inventory"](__file__, project(), POLICY, HERE, "probes", extra)


def validate(output, data):
    facts["validate"](output, data, SCHEMA, suite(data["suite"]["native"]), inputs(), POLICY, COUNTS)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--native", choices=NATIVE, required=True)
    facts["run"](parser, SCHEMA, lambda args: suite(args.native), lambda args: inputs(), lambda args: HERE,
                 lambda args: project(), lambda args: POLICY, validate)


if __name__ == "__main__":
    main()
