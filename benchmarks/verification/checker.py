import argparse
import hashlib
import json
from pathlib import Path
import platform
import re
import runpy
import sys


HERE = Path(__file__).resolve().parent
HOL = HERE.parents[1] / "hol"
common = runpy.run_path(str(HERE / "compare.py"))
require, sha, measure = (common[k] for k in ("require", "sha", "measure"))
checks = runpy.run_path(str(HOL / "checkall.py"))


def digest(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def inventory(listing):
    deps = {}
    for line in listing.read_text().splitlines():
        paths = json.loads(line) if line.startswith('["') else line.split()
        require(paths and all(isinstance(p, str) and Path(p).is_absolute() and p.endswith(".holproof")
                              for p in paths), "expected an absolute proof graph")
        name, *uses = paths
        require(name not in deps and uses == checks["deps_of"](name), "different proof dependencies")
        deps[name] = uses
    require(deps and all(d in deps for ns in deps.values() for d in ns), "incomplete proof graph")
    return {p: (sha(Path(p)), Path(p).stat().st_size, ds) for p, ds in deps.items()}


def manifest(files):
    return digest(sorted((Path(p).name, h, n, [files[q][0] for q in ds]) for p, (h, n, ds) in files.items()))


def coverage(files, log):
    got, errors, _ = checks["collect"](log)
    require(got.keys() == files.keys() and not errors, "missing, rejected or duplicate file")
    for path, row in got.items():
        h, n, _ = files[path]
        require(row[1] == n and row[4] == h, "proof file changed")
    records = sorted((Path(p).name, *r[:5], sorted(r[5]), [files[q][0] for q in files[p][2]]) for p, r in got.items())
    return dict(files=len(got), bytes=sum(r[1] for r in got.values()), steps=sum(r[0] for r in got.values()),
                lemmas=sum(r[2] for r in got.values()), theorems=sum(r[3] for r in got.values()),
                report=digest(records))


def receipt(log):
    text = log.read_text()
    require(text.endswith("axioms: eta, infinity, select\n"), "unexpected axiom set")
    normalized = re.sub(r"( sealed kept at most, )[0-9]+[.][0-9]+ s, sha256 ", r"\g<1>sha256 ", text)
    return hashlib.sha256(normalized.encode()).hexdigest()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("listing", type=Path)
    parser.add_argument("--go", type=Path, required=True)
    parser.add_argument("--before", type=Path, required=True)
    parser.add_argument("--after", type=Path, required=True)
    parser.add_argument("--rounds", type=int, default=4)
    args = parser.parse_args()
    if args.rounds <= 0 or args.rounds % 2:
        parser.error("rounds must be positive and even")
    listing = args.listing.resolve(strict=True)
    tools = dict(before=args.before.resolve(strict=True), after=args.after.resolve(strict=True))
    go = args.go.resolve(strict=True)
    py = Path(sys.executable).resolve(strict=True)
    out = args.output.resolve()
    files = inventory(listing)
    out.mkdir(parents=True)
    data = dict(schema="pel-checker-cost-1", host=platform.platform(), python=sys.version, interpreter=sha(py),
                verifiers={k: sha(p) for k, p in tools.items()}, go=sha(go), rounds=args.rounds,
                graph=manifest(files), listing=sha(listing), benchmark=sha(Path(__file__)),
                common=sha(HERE / "compare.py"), runs=[], passed=False)

    def run(tool, log):
        row = measure([*tool, "--graph", listing], cwd=out, env={"PATH": "/no-tools"}, log=log)
        require(row["status"] == 0 and row["samples"] > 0, f"verification failed in {log}")
        stats = coverage(files, log)
        require(data.setdefault("coverage", stats) == stats, "independent replay reports disagree")
        return row

    try:
        data["control"] = run([go], out / "go.log")
        for i in range(args.rounds):
            steps = []
            data["runs"].append(steps)
            for label in list(tools)[::1 if i % 2 == 0 else -1]:
                log = out / f"{i}-{label}.log"
                metrics = run([py, "-I", "-B", tools[label]], log)
                summary = receipt(log)
                require(data.setdefault("receipt", summary) == summary, "different theorem or proof report")
                steps.append(dict(metrics, name=label, receipt=summary))
                print(i, label, *[metrics[k] for k in common["METRICS"]], flush=True)
        require(inventory(listing) == files and sha(listing) == data["listing"]
                and data["verifiers"] == {k: sha(p) for k, p in tools.items()}
                and sha(py) == data["interpreter"] and sha(go) == data["go"], "inputs changed")
        data["summary"] = common["summarize"](data)
        data["passed"] = True
        print(data["summary"])
    finally:
        (out / "result.json").write_text(json.dumps(data, indent=2, allow_nan=False) + "\n")


if __name__ == "__main__":
    main()
