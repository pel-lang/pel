import argparse
from collections import defaultdict
from hashlib import sha256
import json
import math
import os
from pathlib import Path
import platform
import runpy
from statistics import median
import sys

ROOT = Path(__file__).resolve().parents[2]


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


BENCH = runpy.run_path(str(ROOT / "hol/runbench.py"))
HERE = Path(__file__).resolve().parent


def snapshot(tree):
    paths = [
        tree / "target/release" / tool
        for tool in ("pel-core", "pel-prover", "pel-receive")
    ]
    paths += [
        path
        for folder in ("core", "prover/theories")
        for path in (tree / folder).rglob("*")
        if path.is_file()
        and path.suffix in (".pel", ".peli", ".py", ".thy", ".rs", ".go")
    ]
    return {
        str(p.relative_to(tree)): sha256(p.read_bytes()).hexdigest()
        for p in sorted(paths)
    }


def results(data):
    return [
        (row["case"], {k: v for k, v in row["receipt"].items() if not k.endswith("Ms")})
        for row in data["rows"]
    ]


def summary(groups):
    fields = ("wall_s", "cpu_s", "peak_mib")
    resources = {k: median(r[k] for r in groups) for k in fields}
    by_case = defaultdict(list)
    for group in groups:
        for row in group["data"]["rows"]:
            by_case[row["case"]].append(row)
    samples = {}
    for name, rows in by_case.items():
        times = sorted(row["wall_ms"] for row in rows)
        records = [row["receipt"] for row in rows]
        samples[name] = dict(
            count=len(times),
            median_ms=round(median(times), 3),
            p95_ms=round(times[math.ceil(0.95 * len(times)) - 1], 3),
            hits=sum(r["Hits"] for r in records),
            files=sum(r["Files"] for r in records),
            compiler_hits=sum(r["CompilerHits"] for r in records),
            compiler_jobs=sum(r["CompilerJobs"] for r in records),
            replayed=sum(r["Replayed"] for r in records),
            steps=sum(r["Steps"] for r in records),
        )
    return dict(resources=resources, cases=samples)


def main():
    parser = argparse.ArgumentParser(
        description="Measure verified edits in a resident session"
    )
    parser.add_argument("--baseline", type=Path)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--quick", action="store_true")
    args = parser.parse_args()
    dest = args.out.resolve()
    dest.mkdir(parents=True)
    trees = {"current": ROOT}
    if args.baseline:
        trees = {"baseline": args.baseline.resolve(), **trees}
    order = list(trees)
    if not args.quick:
        order += order[::-1]
    count = 3 if args.quick else 24
    snapshots = {k: snapshot(v) for k, v in trees.items()}
    bench = {
        "machine": platform.uname().machine,
        "system": platform.platform(),
        "snapshots": snapshots,
        "count": count,
        "order": order,
        "runs": [],
    }
    idle = BENCH["Idle"](120)
    expected = None
    for index, name in enumerate(order):
        tree = trees[name]
        label = f"{index}-{name}"
        output = dest / (label + ".json")
        require(snapshot(tree) == snapshots[name], "changed build")
        idle.before(label)
        launch = BENCH["measure"](
            [sys.executable, "-IB", HERE / "series.py", tree, str(count), output],
            cwd=tree,
            env=dict(os.environ),
            log=dest / (label + ".txt"),
            timeout=600,
        )
        require(launch["status"] == 0, "failed request series in " + label)
        require(snapshot(tree) == snapshots[name], "changed build")
        data = json.loads(output.read_text())
        require(data["rejected"] == math.ceil(count / 8), "wrong refusal count")
        observed = results(data)
        if expected is None:
            expected = observed
        require(observed == expected, "receipt mismatch in " + label)
        bench["runs"].append(dict(launch, tree=name, data=data))
        print(label, launch["wall_s"], launch["cpu_s"], launch["peak_mib"], flush=True)

    report = {
        key: summary([row for row in bench["runs"] if row["tree"] == key])
        for key in trees
    }
    for row in bench["runs"]:
        del row["data"]
    bench["summary"] = report
    (dest / "summary.json").write_text(json.dumps(idle.record(bench), indent=2) + "\n")


if __name__ == "__main__":
    main()
