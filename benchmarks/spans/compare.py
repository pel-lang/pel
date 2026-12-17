import argparse
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
facts = runpy.run_path(str(HERE.parent / "factbench.py"))
spans = runpy.run_path(str(ROOT / "hol/windowcheck.py"))
require, common, report, PROVED = (facts[k] for k in ("require", "common", "report", "PROVED"))
LIBRARIES = tuple(spans["PROJECTS"])
SCHEMA = "pel-span-1"
COUNTS = dict(nested=(42, 48), records=(42, 47))


def suite(name):
    require(name in LIBRARIES, "wrong span library")
    if name == "nested":
        widths = runpy.run_path(str(HERE.parent / "nested/compare.py"))["OPERATIONS"]
    else:
        widths = {op + field: width for field, width in (("stamp", 8), ("sample", 2), ("count", 4))
                  for op in ("read_", "write_")}
    return dict(library=name, widths=widths, modes={k: "guided" for k in PROVED},
                facts=dict(previous="0", pel="1"), stable=[op for op in widths if op not in spans["WIDTHS"][name]],
                layouts=[[1, index] for index in range(4)])


def folder(name):
    return HERE if name == "records" else HERE.parent / "nested"


def policy(name):
    return ROOT / "hol/clients" / (spans["APPROVAL"][name] + ".policy")


def project(name):
    return spans["sources"](ROOT, name)


def inputs(name):
    extra = [ROOT / "hol/windowcheck.py"]
    if name == "nested":
        extra.append(folder(name) / "compare.py")
    return facts["inventory"](__file__, project(name), policy(name), folder(name), name, extra)


def validate(output, data):
    name = data["suite"]["library"]
    facts["validate"](output, data, SCHEMA, suite(name), inputs(name), policy(name), COUNTS[name])


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--library", choices=LIBRARIES, required=True)
    facts["run"](parser, SCHEMA, *(lambda args, f=f: f(args.library) for f in (suite, inputs, folder, project, policy)),
                 validate)


if __name__ == "__main__":
    main()
