from collections import Counter
import hashlib
import json
import math
import re
from pathlib import Path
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


def rebindings(rows):
    kept, changed, seconds = [], [], 0.0
    for row in rows:
        if row[0] != "rebind":
            continue
        require(len(row) == 5 and row[1] and row[4] in ("kept", "changed"), "invalid library check")
        elapsed = float(row[3])
        require(math.isfinite(elapsed) and elapsed >= 0, "invalid library check duration")
        seconds += elapsed
        (kept if row[4] == "kept" else changed).append(row[1])
    return dict(kept=sorted(kept), changed=sorted(changed), wall_sum_s=round(seconds, 6))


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


def signature(rows, names, all_sources=False):
    workload = {}
    for name in names:
        if name not in rows:
            raise ValueError(f"missing measurement of {name}")
        if all_sources or name in QUICK or name in ("loop", "arena"):
            require(rows[name].get("sources"), f"no sources for {name}")
            workload[name] = rows[name]["sources"]
    data = json.dumps(workload, sort_keys=True, separators=(",", ":")).encode()
    return hashlib.sha256(data).hexdigest()


def number(value, key, minimum=0):
    require(type(value) in (int, float) and math.isfinite(value) and value >= minimum, f"invalid number in {key}")
    return value


def assess_costs(name, observed, expected, limits, failures, timing=None):
    info = {}
    for metric in COSTS:
        baseline = number(expected[metric], f"{name}.{metric}", 0.000001)
        factor, allowance = limits[metric]
        limit = number(factor, metric, 1) * baseline + number(allowance, metric)
        value = statistics.median(number(r[metric], f"{name}.{metric}", 0.000001) for r in observed)
        info[metric] = dict(median=value, limit=round(limit, 6), ratio=round(value / baseline, 4))
        if value > limit:
            message = f"{name} {metric} {value:.4f} > {limit:.4f}"
            failures.append(message)
            if timing is not None and metric in ("wall_s", "cpu_s"):
                timing.append(message)
    return info


def check_work(name, info, expected, measurements, failures):
    for metric, values in measurements.items():
        limit = number(expected[metric], f"{name}.{metric}")
        value = max(number(v, metric) for v in values)
        require(type(limit) is int and all(type(v) is int for v in values), f"noninteger {metric} count")
        info[metric] = dict(maximum=value, limit=limit)
        if value > limit:
            failures.append(f"{name} {metric} {value} > {limit}")


def body_name(name):
    if name.endswith("_body"):
        return name[:-5]
    if name.startswith("xunit_") and name.endswith("_x64"):
        return "x86_64/" + name[6:-4]
    return None


def check_build(name, info, expected, observed, failures):
    for row in observed:
        for metric in ("proofs", "bodies", "auxiliary"):
            check_counts(f"{name} {metric}", row[metric])
            require(metric == "auxiliary" or row[metric]["count"], f"no {metric} for {name}")
        body, proof = row["bodies"], row["proofs"]
        require(all(v <= proof["statuses"].get(k, 0) for k, v in body["statuses"].items()) and
                body["searched"] == sorted(b for p in proof["searched"] if (b := body_name(p)) is not None),
                f"{name} body searches disagree with proofs")
    check_work(name, info, expected, dict(
        provers=[r["prover_processes"] for r in observed],
        misses=[len(r["proofs"]["searched"]) for r in observed],
        auxiliary_misses=[len(r["auxiliary"]["searched"]) for r in observed],
    ), failures)


def check_replay(name, summary, mode):
    part = r"(\d+) traces, (\d+) inferences, (\d+) bytes"
    match = re.fullmatch(rf"checked: {part} by check\.go; {part} by check\.py; unchecked: 0", summary or "")
    require(match, f"incomplete replay at {name}")
    values = tuple(map(int, match.groups()))
    go, py = values[:3], values[3:]
    require(all(go) and mode in {"go", "selected", "all"}, f"missing replay at {name}")
    if mode == "go":
        require(not any(py), f"unexpected Python replay at {name}")
    elif mode == "all":
        require(go == py, f"replay coverage differs at {name}")
    else:
        require(all(0 < n <= m for n, m in zip(py, go)), f"invalid Python replay at {name}")


def stable_outputs(trials, names):
    require(trials, "no trials")
    for name in names:
        first = trials[0][name]
        for row in (t[name] for t in trials[1:]):
            for field in ("sources", "status", "code", "proof_bytes", "proof_sha256", "replay", "x86_64_stack_bytes", "x86_64_bytes"):
                require(row.get(field) == first.get(field), f"{name} differs across trials in {field}")


def check_bodies(name, rows, spec, info, failures):
    if "body_searches" not in spec:
        return
    expected = spec["body_searches"][name]
    require(type(expected["count"]) is int and expected["count"] > 0
            and isinstance(expected["allowed"], list)
            and all(isinstance(b, str) and b for b in expected["allowed"]), f"{name} invalid body budget")
    extra = set()
    for row in rows:
        bodies = row["bodies"]
        require(bodies["count"] == expected["count"], f"{name} number of bodies changed")
        extra.update(Counter(bodies["searched"]) - Counter(expected["allowed"]))
        if row["status"] == 0:
            code, size = row.get("code"), row.get("proof_bytes")
            require(isinstance(code, dict) and code and type(size) is int and size > 0
                    and all(isinstance(v, str) and re.fullmatch("[a-f0-9]{64}", v) for v in code.values()),
                    f"{name} missing or invalid build products")
        else:
            require(not any(k in row for k in ("code", "proof_bytes", "proof_sha256")),
                    f"{name} rejected build left products")
    info["body_searches"] = dict(count=expected["count"], allowed=expected["allowed"], unexpected=sorted(extra))
    if extra:
        failures.append(f"{name} unexpected body searches {sorted(extra)}")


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
    stable_outputs(trials, names)
    reference = budget["reference"]
    require(set(reference) == set(QUICK + FULL), "incomplete development loop budget")
    checks, failures = {}, []
    for name in names:
        expected, observed = reference[name], [t[name] for t in trials]
        require(all(r["status"] == int(name == "invalid") for r in observed), f"{name} exit status changed")
        work = name in QUICK or name in ("loop", "arena", "approved")
        info = checks[name] = assess_costs(name, observed, expected, budget["limits"], failures)
        if work:
            check_build(name, info, expected, observed, failures)
            check_bodies(name, observed, budget, info, failures)
        elif name.endswith("replay"):
            for row in observed:
                check_replay(name, row.get("replay"), "selected" if name == "replay" else "go")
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


def scale_bodies(row, functions):
    hits = row["reused_bodies"]
    shared = row["shared_bodies"]
    done = hits + row["proved_bodies"] + row["failed_attempts"]
    require(all(isinstance(n, str) and n for n in done)
            and len(done) == len(set(done)) == functions > 0 and not row["timeouts"]
            and Counter(shared) <= Counter(hits)
            and len(hits) <= row["proof_hits"]
            and functions - len(hits) <= row["proof_requests"] - row["proof_hits"],
            "inconsistent scale body coverage")
    return set(done)


def check_proposals(row, bodies):
    sizes = row.get("proposals", {})
    require(row.get("proposal_methods") == ["native"] and row.get("draft_runs") == 0
            and sizes.keys() == bodies and all(type(size) is int and size > 0 for size in sizes.values()),
            "missing native instruction proposals or unexpected draft runs")


def scale_images(result):
    fields = {"checker", "checker.linux", "program.bin", "program.holproof"}
    phases = ("original", "edited", "shifted")
    keys = ("linked_bytes", "edited_linked_bytes", "shifted_linked_bytes")
    images = result.get("images", {})
    require(set(images) == set(phases), "missing bound images")
    for phase, key in zip(phases, keys):
        data = result.get(phase, {})
        info = images[phase]
        require(set(data) == fields and all(isinstance(v, str) and re.fullmatch(r"[0-9a-f]{64}", v)
                                             for v in data.values()), f"invalid {phase} outputs")
        require(info.get("bytes") == result[key] and data["program.bin"] == info.get("sha256")
                and info.get("other") == result["functions"] - 1
                and all(re.fullmatch(r"[0-9a-f]{64}", info.get(k, "")) for k in ("get", "others_sha256"))
                and set(info.get("offsets", {})) == {"checker", "checker.linux"}
                and all(type(n) is int and n > 0 for n in info["offsets"].values()), f"unbound {phase} image")
    require(all(len({result[p][k] for p in phases}) == 3 for k in fields - {"program.holproof"})
            and result["original"]["program.holproof"] == result["edited"]["program.holproof"]
            and result["original"]["program.holproof"] != result["shifted"]["program.holproof"]
            and len({images[p]["get"] for p in phases}) == 3 and len({images[p]["others_sha256"] for p in phases}) == 1,
            "expected a new machine definition for each edit and a new layout proof only after a shift")


def scale_layout(result):
    groups = result.get("link_groups", {})
    require(len(groups) >= 3 and all(re.fullmatch(r"program_(pack\d+|support)\.holproof", name) for name in groups),
            "expected grouped link proofs")
    size = result.get("linked_bytes")
    require(type(size) is int and size > 0 and size == result.get("edited_linked_bytes")
            and type(result.get("shifted_linked_bytes")) is int and result["shifted_linked_bytes"] > size,
            "expected one equal-size and one larger replacement")
    stages = ("original", "edited", "shifted")
    if result.get("schema") == "pel-scale-3":
        scale_images(result)
    else:
        require(all(set(result.get(key, {})) == {"checker", "checker.linux", "program.holproof"} for key in stages)
                and all(len({result[key][path] for key in stages}) == 3 for path in result["original"]),
                "missing distinct linked outputs")
    for label, key, count in (("edit", "changed_groups", 0), ("shift", "shifted_groups", 1)):
        status = result["profiles"][label]["link_groups"]
        require({n + ".holproof" for n in status} == set(groups)
                and set(status.values()) <= HITS | {"proved"}, "incomplete link group accounting")
        proved = sorted(n + ".holproof" for n, s in status.items() if s == "proved")
        require(len(proved) == count and proved == result.get(key)
                and all(name.startswith("program_pack") for name in proved), f"{label} changed unexpected link groups")
        check_replay(label, result.get(label + "_replay"), "go")


def assess_scale(result, budget):
    require(result.get("schema") in ("pel-scale-1", "pel-scale-2", "pel-scale-3") and result.get("strict") is True, "scale budget requires strict checks")
    require(budget.get("schema") == "pel-scale-budget-1", "unknown scale budget")
    require(result["jobs"] == budget["jobs"] > 0, "wrong scale parallelism")
    require(scale_signature(result["sources"]) == budget["inputs"], "scale inputs changed")
    require(set(budget["reference"]) == set(SCALE), "incomplete scale budget")
    checks, failures, bodies = {}, [], None
    layout = budget.get("layout")
    require(layout in (None, "paired"), "unknown scale layout check")
    stages = {name: name for name in SCALE}
    if result["schema"] in ("pel-scale-2", "pel-scale-3"):
        require(layout == "paired", "scale budget lacks the layout checks")
        scale_layout(result)
        stages.update(shift="edit", shift_replay="edit_replay")
    for name, reference in stages.items():
        row, expected = result["measurements"][name], budget["reference"][reference]
        require(row["status"] == int(name == "invalid"), f"{name} exit status changed")
        info = checks[name] = assess_costs(name, [row], expected, budget["limits"], failures)
        if reference in SCALE_BUILD:
            profile = result["profiles"][name]
            check_work(name, info, expected, scale_work(profile, name), failures)
            seen = scale_bodies(profile, result["functions"])
            require(bodies is None or bodies == seen, f"scale bodies changed in {name}")
            bodies = seen
            if result["schema"] == "pel-scale-3":
                check_proposals(profile, seen)
                if name in ("warm", "restore"):
                    require(profile["proposals"] == result["profiles"]["cold"]["proposals"],
                            "different instruction proposals after restoration")
    return dict(schema=budget["schema"], checks=checks, failures=failures, passed=not failures)


def cargo_dependencies(rows, targets):
    compiler = {"pel/bin", "pel/lib"}
    prover = {"pel-prover/bin", "pel-cpu/bin", "pel_prover/lib"}
    optimizer = compiler | {"pel_optimizer/lib"}
    kernel = prover | {"pel_hol/lib"}
    require(set(targets) == optimizer | kernel | {"pel_digest/lib"}, "tool dependency graph changed")
    rebuilt = dict(cold=set(targets), warm=set(), compiler=compiler, optimizer=optimizer,
                   prover=prover, kernel=kernel)
    binaries = {key for key in targets if key.endswith("/bin")}
    previous = {}
    for name, stale in rebuilt.items():
        row = rows[name]
        require({key for key, ok in row["targets"].items() if not ok} == stale,
                f"wrong Cargo invalidation in {name}")
        current = row.get("binaries", {})
        require(current.keys() == binaries and all(isinstance(v, str) and re.fullmatch("[a-f0-9]{64}", v)
                                                    for v in current.values()), f"invalid executables in {name}")
        changed = {key for key, value in current.items() if previous.get(key) != value}
        allowed = stale & binaries
        required = allowed - ({"pel-cpu/bin"} if name in ("prover", "kernel") else set())
        require(row.get("changed") == sorted(changed) and required <= changed <= allowed,
                f"changed executables differ in {name}")
        previous = current


def assess_tools(result, budget):
    schema = result.get("schema")
    require(schema in ("pel-toolbench-1", "pel-toolbench-2"), "unknown toolchain benchmark")
    require(budget.get("schema") == "pel-toolbench-budget-" + schema[-1], "wrong toolchain budget")
    require(result["jobs"] == budget["jobs"] > 0, "wrong toolchain parallelism")
    profile = budget["profile"]
    trials = result["trials"][profile]
    require(trials, "no toolchain measurements")
    names = ("cold", "warm", "compiler", "prover", "kernel")
    if schema == "pel-toolbench-2":
        names += ("optimizer",)
        for trial in trials:
            require(trial.keys() == set(names), "incomplete Cargo trial")
            cargo_dependencies(trial, budget["targets"])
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


def assess_feature(result, budget):
    require(result.get("schema") == "pel-feature-1", "unknown language measurement")
    require(budget.get("schema") == "pel-feature-budget-1", "unknown feature budget")
    label = result["label"]
    require(result["jobs"] == budget["jobs"] > 0 and label in budget["features"],
            "feature or parallelism differs")
    spec, trials = budget["features"][label], result["trials"]
    reference = spec["reference"]
    require(trials and reference, "empty feature measurements")
    for trial in trials:
        require(trial.keys() == reference.keys() and signature(trial, reference, all_sources=True) == spec["inputs"],
                f"{label} benchmark inputs changed")
    stable_outputs(trials, reference)
    checks, failures, timing = {}, [], []
    for name, expected in reference.items():
        observed = [t[name] for t in trials]
        require(all(r["status"] == expected.get("status", 0) for r in observed), f"{label} status changed at {name}")
        info = checks[name] = assess_costs(name, observed, expected, budget["limits"], failures, timing)
        if "replay" in expected:
            for row in observed:
                require("proofs" not in row, f"unexpected build at {name}")
                check_replay(name, row.get("replay"), expected["replay"])
        else:
            require(all("replay" not in row for row in observed), f"unexpected replay at {name}")
            check_build(name, info, expected, observed, failures)
            check_bodies(name, observed, spec, info, failures)
            sizes = ("x86_64_stack_bytes", "x86_64_bytes")
            for size in sizes:
                require(all((size in row) == (size in expected) for row in observed),
                        f"{name} changed {size} coverage")
            if any(k in expected for k in sizes):
                require(all(k in expected for k in sizes) and all(
                    row["status"] == 0 and "x86_64-function" in row["code"]
                    and type(row[sizes[0]]) is int and row[sizes[0]] % 16 == 0
                    and type(row[sizes[1]]) is int and row[sizes[1]] > 0 for row in observed),
                    f"{name} invalid x86-64 output")
                check_work(name, info, expected, {k: [r[k] for r in observed] for k in sizes}, failures)
    return dict(schema=budget["schema"], label=label, checks=checks, failures=failures, passed=not failures,
                timing_only=bool(timing) and failures == timing)


KINDS = {
    "pel-feature-1": ("features.json", assess_feature),
    "pel-devloop-1": ("devloop.json", assess),
    "pel-scale-1": ("scale.json", assess_scale),
    "pel-scale-2": ("scale.json", assess_scale),
    "pel-scale-3": ("scale.json", assess_scale),
    "pel-toolbench-1": ("toolbench-v1.json", assess_tools),
    "pel-toolbench-2": ("toolbench.json", assess_tools),
}


def evaluate(result):
    require(isinstance(result, dict) and result.get("passed") is True, "missing or incomplete measurements")
    require(result.get("schema") in KINDS, "unknown benchmark")
    config, check = KINDS[result["schema"]]
    return check(result, json.loads(Path(__file__).with_name(config).read_bytes()))


def cache_totals(series, name):
    if series["schema"] == "pel-feature-1" and "replay" in series["trials"][0][name]:
        return {}
    if series["schema"] == "pel-feature-1" or (
            series["schema"] == "pel-devloop-1" and (name in QUICK or name in ("loop", "arena", "approved"))):
        return {key: (sum(t[name][key]["hits"] for t in series["trials"]),
                      sum(t[name][key]["count"] for t in series["trials"]))
                for key in ("proofs", "bodies", "auxiliary")}
    if series["schema"] in ("pel-scale-1", "pel-scale-2", "pel-scale-3") and name in (*SCALE_BUILD, "shift"):
        row = series["profiles"][name]
        return dict(proofs=(row["proof_hits"], row["proof_requests"]),
                    bodies=(len(row["reused_bodies"]), series["functions"]),
                    auxiliary=(row["auxiliary_hits"], row["auxiliary_requests"]))
    if series["schema"] in ("pel-toolbench-1", "pel-toolbench-2"):
        rows = series["trials"]["iterate"]
        return dict(targets=(sum(t[name]["fresh"] for t in rows), sum(t[name]["count"] for t in rows)))
    return {}


def reference(series):
    checks = evaluate(series)["checks"]
    stages = {name: dict(costs={key: row[key]["median"] for key in COSTS}, caches=cache_totals(series, name))
              for name, row in checks.items()}
    return dict(schema=series["schema"], label=series.get("label"), stages=stages)


def compare(previous, current):
    return compare_reference(reference(previous), current)


def compare_reference(previous, current):
    a, b = previous["stages"], evaluate(current)["checks"]
    if previous["schema"] == "pel-scale-1" and current["schema"] in ("pel-scale-2", "pel-scale-3"):
        require(set(a) == set(SCALE) and set(b) == set(SCALE) | {"shift", "shift_replay"},
                "incompatible scale stages")
    elif previous["schema"] == "pel-scale-2" and current["schema"] == "pel-scale-3":
        require(set(a) == set(b) == set(SCALE) | {"shift", "shift_replay"}, "incompatible scale stages")
    else:
        require(previous["schema"] == current["schema"] and previous.get("label") == current.get("label")
                and a.keys() == b.keys(), "incompatible benchmark series")
    stages = {}
    for name in a:
        costs, caches = {}, {}
        require(a[name]["costs"].keys() == set(COSTS), "incomplete baseline costs")
        for k in COSTS:
            old, new = number(a[name]["costs"][k], k, 0.000001), b[name][k]["median"]
            costs[k] = dict(before=old, after=new, ratio=round(new / old, 5))
        before, after = a[name]["caches"], cache_totals(current, name)
        require(before.keys() == after.keys(), "incompatible cache totals")
        for k, (hits, count) in after.items():
            old_hits, old_count = before[k]
            require(type(old_hits) is int and type(old_count) is int and 0 <= old_hits <= old_count,
                    "invalid baseline cache count")
            change = 100 * (hits / count - old_hits / old_count) if count and old_count else None
            caches[k] = dict(before=[old_hits, old_count], after=[hits, count],
                             percentage_points=None if change is None else round(change, 4))
        stages[name] = dict(costs=costs, caches=caches)
    return stages


def compare_files(baseline, path, *, compact=False):
    prior, current = baseline.read_bytes(), path.read_bytes()
    inspect = compare_reference if compact else compare
    return dict(schema="pel-measurement-change-1", baseline_sha256=hashlib.sha256(prior).hexdigest(),
                current_sha256=hashlib.sha256(current).hexdigest(),
                stages=inspect(json.loads(prior), json.loads(current)))


def main():
    import argparse

    parser = argparse.ArgumentParser(description="Check recorded measurements against the current resource budgets.")
    parser.add_argument("records", type=Path, nargs="+")
    parser.add_argument("--since", type=Path, help="compare the measured costs and cache counts with this record")
    args = parser.parse_args()
    failed = False
    for path in args.records:
        try:
            result = json.loads(path.read_bytes())
            report = evaluate(result)
            diff = compare_files(args.since, path)["stages"] if args.since else {}
            print(f"{path}  {len(report['checks'])} stages  {'PASS' if report['passed'] else 'FAIL'}")
            print("  ratios to", args.since or "fixed budget reference")
            for name, values in report["checks"].items():
                caches = ""
                if diff and name not in diff:
                    print(f"  {name} is new. Ratios below use the fixed resource budget.")
                if name in diff:
                    values = diff[name]["costs"]
                    for k, hits in diff[name]["caches"].items():
                        x, y = hits["before"]
                        u, v = hits["after"]
                        caches += f"  {k} {x}/{y} -> {u}/{v}"
                costs = "  ".join(f"{values[k]['ratio']:6.2f}x {k}" for k in COSTS)
                print(f"  {name:18} {costs}{caches}")
            for failure in report["failures"]:
                print("  " + failure)
            failed |= not report["passed"]
        except (OSError, ValueError, KeyError, TypeError) as err:
            print(f"{path}  FAIL  {err}")
            failed = True
    raise SystemExit(int(failed))


if __name__ == "__main__":
    main()
