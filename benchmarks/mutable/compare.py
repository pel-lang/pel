import argparse
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
base = runpy.run_path(str(HERE.parent / "spans/compare.py"))
facts, common, report, PROVED, require = (base[k] for k in ("facts", "common", "report", "PROVED", "require"))
folder, project, policy, LIBRARIES = (base[k] for k in ("folder", "project", "policy", "LIBRARIES"))
writes = runpy.run_path(str(ROOT / "hol/mutablecheck.py"))
SCHEMA = "pel-mutable-1"
COUNTS = dict(nested=(48, 48), records=(47, 48))


def suite(name):
    data = base["suite"](name)
    merged = {op for op, width in writes["WRITES"][name].items() if width > 1}
    return dict(data, facts=dict(previous="1", pel="memory"), stable=[op for op in data["widths"] if op not in merged])


def inputs(name):
    extra = [ROOT / "hol/windowcheck.py", ROOT / "hol/mutablecheck.py", HERE.parent / "spans/compare.py"]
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
