import argparse
import hashlib
import json
import math
from pathlib import Path
import runpy
from statistics import median

ROOT = Path(__file__).resolve().parents[2]
metrics = runpy.run_path(str(ROOT / "hol/runbudget.py"))
require = metrics["require"]


def checked(blob):
    record = json.loads(blob)
    require(record["passed"] is True and record["config"]["quick"] is False, "incomplete timing run")
    require(record["summary"] == metrics["summarize"](record), "incorrect run summary")
    return record


def spread(samples):
    result = {}
    for field in ("wall_ns", "cpu_ns"):
        values = [s[field] / s["calls"] for s in samples]
        require(min(values) > 0, "non-positive measurement")
        result[field] = max(values) / min(values)
    return result


def describe(pairs):
    result = {}
    for field in ("wall_ns", "cpu_ns"):
        ratios = sorted(p[field] for p in pairs)
        result[field] = dict(p50=median(ratios), p95=ratios[math.ceil(.95 * len(ratios)) - 1],
                             peak=ratios[-1], over_25_percent=sum(v > 1.25 for v in ratios))
    return result


def compare(blobs):
    hashes = [hashlib.sha256(raw).hexdigest() for raw in blobs]
    require(len(set(hashes)) == len(hashes) >= 2, "need at least two distinct timing runs")
    runs = [checked(raw) for raw in blobs]
    distinct = {json.dumps(run["samples"], sort_keys=True, allow_nan=False) for run in runs}
    require(len(distinct) == len(runs), "duplicate measurements")
    reference = runs[0]
    for run in runs[1:]:
        for key in ("config", "host", "inputs", "images", "harness", "origins"):
            require(reference[key] == run[key], "different " + key)
        require(reference["crosscheck"]["replay"] == run["crosscheck"]["replay"], "different replay")
    groups = {}
    for cases in zip(*(run["samples"] for run in runs), strict=True):
        first = cases[0]
        for lane in first["order"]:
            rows = [case["rows"][lane] for case in cases]
            require(len({row["fingerprint"] for row in rows}) == 1, "different output across runs")
            key = lane + "/" + first["job"]
            groups.setdefault(key, []).append(spread(rows))
    trials = [row for group in groups.values() for row in group]
    conditions = {key: describe(group) for key, group in sorted(groups.items())}
    return dict(schema="pel-repeated-timing-1", runs=hashes, images={k: v["sha256"] for k, v in reference["images"].items()},
                cases=len(trials), overall=describe(trials), conditions=conditions)


def main():
    parser = argparse.ArgumentParser(description="Compare matched trials for identical linked images and inputs.")
    parser.add_argument("results", nargs="+", type=Path)
    parser.add_argument("-o", "--output", type=Path)
    args = parser.parse_args()
    report = compare([p.read_bytes() for p in args.results])
    value = json.dumps(report, allow_nan=False, sort_keys=True, indent=2)
    if args.output is None:
        print(value)
    else:
        with args.output.open("x") as stream:
            print(value, file=stream)


if __name__ == "__main__":
    main()
