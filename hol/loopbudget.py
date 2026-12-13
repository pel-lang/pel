from collections import Counter
import hashlib
import json
import math
import statistics


QUICK = ("bootstrap", "cold", "warm", "whitespace", "edit", "undo", "contract", "invalid",
         "restore", "relocate", "second_consumer")
FULL = ("loop", "arena", "approved", "contract_replay", "restore_replay", "replay", "pack", "verify",
        "roundtrip", "approve", "policy")
COSTS = ("wall_s", "cpu_s", "peak_mib")
HITS = {"unchanged", "kept", "shared"}
MISSES = {"proved", "failed", "timeout", "negative"}


def require(ok, why):
    if not ok:
        raise ValueError(why)


def counts(runs):
    by_status = Counter(r[2] for r in runs)
    n = len(runs)
    hits = sum(by_status[s] for s in HITS)
    require(by_status.keys() <= HITS | MISSES, f"unknown status in {by_status}")
    return dict(count=n, hits=hits, rate=hits / n if n else None, statuses=dict(sorted(by_status.items())),
                searched=sorted(name for name, _, state in runs if state in MISSES))


def check_counts(name, item):
    n, hits, searched, by_status = (item[k] for k in ("count", "hits", "searched", "statuses"))
    require(type(n) is int and type(hits) is int and isinstance(searched, list) and isinstance(by_status, dict)
            and all(isinstance(v, str) and v for v in searched)
            and all(type(v) is int and v > 0 for v in by_status.values())
            and by_status.keys() <= HITS | MISSES and sum(by_status.values()) == n
            and hits == sum(v for k, v in by_status.items() if k in HITS)
            and hits + len(searched) == n and item["rate"] == (hits / n if n else None),
            f"{name} hit accounting differs")


def signature(rows, names):
    workload = {}
    for name in names:
        if name not in rows:
            raise ValueError(f"missing measurement of {name}")
        if name in QUICK or name in ("loop", "arena"):
            require(rows[name].get("sources"), f"no sources for {name}")
            workload[name] = rows[name]["sources"]
    data = json.dumps(workload, sort_keys=True, separators=(",", ":")).encode()
    return hashlib.sha256(data).hexdigest()


def number(value, key, minimum=0):
    require(type(value) in (int, float) and math.isfinite(value) and value >= minimum, f"invalid number in {key}")
    return value


def assess_costs(name, observed, expected, limits, failures):
    info = {}
    for metric in COSTS:
        baseline = number(expected[metric], f"{name}.{metric}", 0.000001)
        factor, allowance = limits[metric]
        limit = number(factor, metric, 1) * baseline + number(allowance, metric)
        value = statistics.median(number(r[metric], f"{name}.{metric}", 0.000001) for r in observed)
        info[metric] = dict(median=value, limit=round(limit, 6), ratio=round(value / baseline, 4))
        if value > limit:
            failures.append(f"{name} {metric} {value:.4f} > {limit:.4f}")
    return info


def check_work(name, info, expected, measurements, failures):
    for metric, values in measurements.items():
        limit = number(expected[metric], f"{name}.{metric}")
        value = max(number(v, metric) for v in values)
        require(type(limit) is int and all(type(v) is int for v in values), f"noninteger {metric} count")
        info[metric] = dict(maximum=value, limit=limit)
        if value > limit:
            failures.append(f"{name} {metric} {value} > {limit}")


def assess(result, budget):
    require(result.get("schema") == "pel-devloop-1" and result.get("strict"), "budget requires strict checks")
    require(budget.get("schema") == "pel-devloop-budget-1", "unknown development loop budget")
    require(result.get("jobs") == budget["jobs"] > 0, "wrong development loop parallelism")
    trials = result["trials"]
    require(trials, "no trials")
    names = QUICK if result["quick"] else QUICK + FULL
    for trial in trials:
        require(signature(trial, QUICK) == budget["inputs"]["quick"], "quick benchmark inputs changed")
        if not result["quick"]:
            require(signature(trial, FULL) == budget["inputs"]["full"], "full benchmark inputs changed")
    reference = budget["reference"]
    require(set(reference) == set(QUICK + FULL), "incomplete development loop budget")
    checks, failures = {}, []
    for name in names:
        expected, observed = reference[name], [t[name] for t in trials]
        require(all(r["status"] == int(name == "invalid") for r in observed), f"{name} exit status changed")
        work = name in QUICK or name in ("loop", "arena", "approved")
        info = checks[name] = assess_costs(name, observed, expected, budget["limits"], failures)
        if work:
            for row in observed:
                for metric in ("proofs", "bodies", "auxiliary"):
                    check_counts(f"{name} {metric}", row[metric])
                    require(metric == "auxiliary" or row[metric]["count"], f"no {metric} for {name}")
                body, proof = row["bodies"], row["proofs"]
                require(all(v <= proof["statuses"].get(k, 0) for k, v in body["statuses"].items()) and
                        body["searched"] == sorted(p[:-5] for p in proof["searched"] if p.endswith("_body")),
                        f"{name} body searches disagree with proofs")
            check_work(name, info, expected, dict(
                provers=[r["prover_processes"] for r in observed],
                misses=[len(r["proofs"]["searched"]) for r in observed],
                auxiliary_misses=[len(r["auxiliary"]["searched"]) for r in observed],
            ), failures)
    return dict(schema=budget["schema"], checks=checks, failures=failures, passed=not failures)


SCALE_BUILD = ("cold", "warm", "edit", "invalid", "restore")
SCALE = (*SCALE_BUILD, "replay", "edit_replay")


def scale_signature(files):
    require(files, "empty scale inputs")
    return hashlib.sha256(json.dumps(files, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def scale_work(row, name):
    work = dict(provers=[row["prover_processes"]])
    for prefix, key in (("proof", "misses"), ("auxiliary", "auxiliary_misses")):
        requests, hits = row[prefix + "_requests"], row[prefix + "_hits"]
        minimum = 0 if prefix == "auxiliary" and name == "invalid" else 1
        require(type(requests) is int and type(hits) is int and requests >= minimum and 0 <= hits <= requests,
                f"bad {prefix} accounting")
        work[key] = [requests - hits]
    return work


def assess_scale(result, budget):
    require(result.get("schema") == "pel-scale-1" and result.get("strict"), "scale budget requires strict checks")
    require(budget.get("schema") == "pel-scale-budget-1", "unknown scale budget")
    require(result["jobs"] == budget["jobs"] > 0, "wrong scale parallelism")
    require(scale_signature(result["sources"]) == budget["inputs"], "scale inputs changed")
    require(set(budget["reference"]) == set(SCALE), "incomplete scale budget")
    checks, failures = {}, []
    for name in SCALE:
        row, expected = result["measurements"][name], budget["reference"][name]
        require(row["status"] == int(name == "invalid"), f"{name} exit status changed")
        info = checks[name] = assess_costs(name, [row], expected, budget["limits"], failures)
        if name in SCALE_BUILD:
            check_work(name, info, expected, scale_work(result["profiles"][name], name), failures)
    return dict(schema=budget["schema"], checks=checks, failures=failures, passed=not failures)


def assess_tools(result, budget):
    require(result.get("schema") == "pel-toolbench-1", "unknown toolchain benchmark")
    require(budget.get("schema") == "pel-toolbench-budget-1", "unknown toolchain budget")
    require(result["jobs"] == budget["jobs"] > 0, "wrong toolchain parallelism")
    profile = budget["profile"]
    trials = result["trials"][profile]
    require(trials, "no toolchain measurements")
    names = ("cold", "warm", "compiler", "prover", "kernel")
    require(set(budget["reference"]) == set(names), "incomplete toolchain budget")
    checks, failures = {}, []
    for name in names:
        expected, rows = budget["reference"][name], [t[name] for t in trials]
        require(all(r["status"] == 0 for r in rows), "failed build in toolchain results")
        checks[name] = assess_costs(name, rows, expected, budget["limits"], failures)
        for r in rows:
            targets = r["targets"]
            require(all(type(v) is bool for v in targets.values()) and r["fresh"] == sum(targets.values())
                    and r["count"] == len(targets) and sorted(targets) == budget["targets"],
                    "invalid Cargo target accounting")
        check_work(name, checks[name], expected, dict(rebuilt=[r["count"] - r["fresh"] for r in rows]), failures)
    usage = max(number(t["kernel"]["target_bytes"], "target_bytes", 1) for t in trials)
    limit = number(budget["max_target_bytes"], "target directory", 1)
    if usage > limit:
        failures.append(f"target directory {usage} > {limit} bytes")
    return dict(schema=budget["schema"], profile=profile, checks=checks, target_bytes=usage,
                failures=failures, passed=not failures)


def main():
    import argparse
    from pathlib import Path

    parser = argparse.ArgumentParser(description="Check recorded measurements against the current resource budgets.")
    parser.add_argument("records", type=Path, nargs="+")
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    kinds = {
        "pel-devloop-1": ("devloop.json", assess),
        "pel-scale-1": ("scale.json", assess_scale),
        "pel-toolbench-1": ("toolbench.json", assess_tools),
    }
    failed = False
    for path in args.records:
        try:
            result = json.loads(path.read_bytes())
            require(isinstance(result, dict) and result.get("passed") is True, "missing or incomplete measurements")
            require(result.get("schema") in kinds, "unknown benchmark")
            config, evaluate = kinds[result["schema"]]
            report = evaluate(result, json.loads((root / config).read_bytes()))
            print(f"{path}  {len(report['checks'])} stages  {'PASS' if report['passed'] else 'FAIL'}")
            for name, values in report["checks"].items():
                costs = "  ".join(f"{values[k]['ratio']:6.2f}x {k}" for k in COSTS)
                print(f"  {name:18} {costs}")
            for failure in report["failures"]:
                print("  " + failure)
            failed |= not report["passed"]
        except (OSError, ValueError, KeyError, TypeError) as err:
            print(f"{path}  FAIL  {err}")
            failed = True
    raise SystemExit(int(failed))


if __name__ == "__main__":
    main()
