import argparse
import json
import os
from pathlib import Path
import runpy
from statistics import median, quantiles
import subprocess

HERE = Path(__file__).resolve().parent
bench = runpy.run_path(str(HERE / "runbench.py"))
budget = runpy.run_path(str(HERE / "runbudget.py"))
suite = bench["suite"]
require, sha, command = (bench[name] for name in ("require", "sha", "command"))


def archived(root, lane):
    raw = json.loads((root / "result.json").read_bytes())
    require(raw["passed"] is True and not raw["config"]["quick"] and budget["summarize"](raw) == raw["summary"],
            "a complete native comparison is required")
    budget["check_sources"](raw)
    budget["check_listing"](root / ("bin-" + lane + ".asm"), raw["images"][lane])
    return raw


def origin(root, record, lane):
    return dict(evidence=sha(root / "result.json"), compiler=record["host"]["tools"]["pel"],
                policy=record["receipts"][lane]["policy_sha256"], program=record["images"][lane]["sha256"])


def audit(before, after, data):
    budget["check_idle"](data, suite["ROUNDS"])
    lane, selected = data["lane"], data["selected"]
    require(data["schema"] == "pel-native-pair-1" and data["passed"] is True and lane in ("pel", "hand")
            and isinstance(selected, list) and all(isinstance(x, str) for x in selected)
            and len(set(selected)) == len(selected) and budget["digest"](data["verifier"]), "invalid paired evidence")
    roots = dict(before=before, after=after)
    records = {tag: archived(root, lane) for tag, root in roots.items()}
    require(data["programs"] == {tag: origin(roots[tag], record, lane) for tag, record in records.items()}
            and data["signature"] == budget["signature"](records["before"]), "inconsistent paired provenance")
    result = compare(records["before"], records["after"], lane, selected, data["samples"])
    require(result == data["summary"], "paired summary differs from raw measurements")
    return result


def checked(root, verifier, lane):
    raw = archived(root, lane)
    image = root / ("bin-" + lane)
    kit = root / (lane + ".kit")
    policy = bench["NATIVE"] / (lane + ".policy")
    require(sha(image) == raw["images"][lane]["sha256"] and sha(root / "driver.o") == raw["harness"]["driver"],
            "linked artifacts differ from saved evidence")
    result = subprocess.run([verifier, "--library", kit, "--policy", policy, "--linked", image, "--json"],
                            capture_output=True, text=True, timeout=180, env={"PATH": "/no-tools", "LC_ALL": "C"})
    require(result.returncode == 0, "independent replay failed for " + str(root))
    receipt = json.loads(result.stdout)
    require(receipt["linked"] == [dict(platform="macos-arm64", path=str(image), sha256=sha(image))],
            "verifier linked the wrong program")
    receipt["linked"][0]["path"] = image.name
    require(receipt == raw["receipts"][lane] and receipt["verified"] is True, "different verification result")
    status = json.loads(command(image, "check-hand" if lane == "hand" else "check", str(suite["SEED"])))
    require(status == raw["images"][lane]["checks"], "boundary checks changed")
    return raw


def plan(lane, selected):
    cases = {job for job in suite["jobs"]() if job[0] in suite["names"](lane) or job[0] == "floor"}
    names = {item[0] for item in cases}
    require(len(selected) == len(set(selected)) and set(selected) <= names, "unknown or duplicate function for " + lane)
    for index, job, seed, _ in suite["schedule"](suite["ROUNDS"], False):
        if job not in cases or selected and job[0] not in selected:
            continue
        key = suite["identifier"](job)
        order = ["before", "after"]
        if (suite["digest"](key, lane) + index) % 2:
            order.reverse()
        yield index, job, seed, order


def compare(old, new, lane, selected, samples):
    require(budget["signature"](old) == budget["signature"](new), "incompatible inputs, references or machine")
    ordered = list(plan(lane, selected))
    require(ordered and len(ordered) == len(samples), "missing paired trials")
    expected = {(row["job"], row["index"]): row["rows"][lane]["fingerprint"]
                for row in old["samples"] if lane in row["rows"]}
    sets = {}
    for sample, (index, job, seed, order) in zip(samples, ordered):
        key = suite["identifier"](job)
        require(sample["job"] == key and sample["index"] == index and sample["seed"] == seed
                and sample["order"] == order and sample["rows"].keys() == {"before", "after"}, "wrong paired trial")
        pair = sets.setdefault(key, {"before": [], "after": []})
        for label, row in sample["rows"].items():
            budget["check_row"](row, job, suite["CLOCK_MS"])
            require(row["fingerprint"] == expected[key, index], "paired output changed")
            pair[label].append(row)
    summary, groups = {}, {}
    for key, rows in sorted(sets.items()):
        name = key.split("/")[0]
        pair = {label: budget["summary"](v) for label, v in rows.items()}
        def ratios(metric):
            return [(a[metric] / a["calls"]) / (b[metric] / b["calls"])
                    for a, b in zip(rows["before"], rows["after"])]
        speed = ratios("wall_ns")
        quantile = quantiles(speed, n=10, method="inclusive")
        pair.update(speedup=median(speed), cpu_speedup=median(ratios("cpu_ns")), faster=sum(v > 1 for v in speed),
                    p10=quantile[0], p90=quantile[-1])
        for label, source in (("before", old), ("after", new)):
            info = source["images"][lane]["functions"][name]
            pair[label].update(bytes=info["bytes"], stack=info.get("stack_bound"), code=info["sha256"])
        if name != "floor":
            groups.setdefault(name, []).append(pair["speedup"])
        summary[key] = pair
    functions = {key: budget["geomean"](v) for key, v in groups.items()}
    return dict(jobs=summary, per_function=functions, overall=budget["geomean"](list(functions.values())) if groups else None)


def run(before, after, tools, lane, selected, idle, partial):
    verifier = tools / "pel-verify"
    roots = dict(before=before, after=after)
    records = {label: checked(root, verifier, lane) for label, root in roots.items()}
    require(budget["signature"](records["before"]) == budget["signature"](records["after"]),
            "different benchmark inputs, reference code or host")
    host = records["before"]["host"]
    require(os.uname().sysname == host["system"] and os.uname().machine == host["machine"]
            and command("sysctl", "-n", "machdep.cpu.brand_string") == host["cpu"], "unexpected native processor")
    provenance = {}
    images = {}
    for tag, root in roots.items():
        record = records[tag]
        images[tag] = root / ("bin-" + lane)
        provenance[tag] = origin(root, record, lane)
        require(sha(images[tag]) == provenance[tag]["program"], "paired image changed before timing")
    samples = []
    partial.update(samples=samples, programs=provenance, verifier=sha(verifier))
    for index, job, seed, order in plan(lane, selected):
        if not samples or samples[-1]["index"] != index:
            idle.before(f"round-{index+1}")
        key = suite["identifier"](job)
        rows = {}
        for label in order:
            row = json.loads(command(images[label], *map(str, job), str(seed), str(suite["CLOCK_MS"] * 1000000)))
            require((row.pop("name"), row.pop("size"), row.pop("pattern")) == job and row.pop("seed") == seed,
                    "wrong paired input")
            rows[label] = row
        samples.append(dict(job=key, index=index, order=order, seed=seed, rows=rows))
    require(all(sha(path) == provenance[tag]["program"] for tag, path in images.items()),
            "linked image changed during paired comparison")
    summary = compare(records["before"], records["after"], lane, selected, samples)
    return dict(schema="pel-native-pair-1", lane=lane, passed=True, selected=selected, programs=provenance,
                verifier=sha(verifier), signature=budget["signature"](records["before"]), samples=samples, summary=summary)


def main():
    cli = argparse.ArgumentParser(description="Interleave previously proved ARM64 builds under a common retained policy.")
    cli.add_argument("before", type=Path)
    cli.add_argument("after", type=Path)
    cli.add_argument("output", type=Path)
    cli.add_argument("--bin", type=Path)
    cli.add_argument("--audit", action="store_true", help="recompute a saved comparison from the two measurement archives")
    cli.add_argument("--lane", choices=("pel", "hand"), default="pel")
    cli.add_argument("--function", action="append", default=[])
    bench["idle_arg"](cli)
    args = cli.parse_args()
    if args.audit:
        if args.bin or args.function or args.lane != "pel" or args.wait_idle:
            cli.error("--audit reads the lane and selected functions from the saved comparison")
        data = json.loads(args.output.read_bytes())
    else:
        if not args.bin:
            cli.error("--bin is required for a live comparison")
        require(not args.output.exists(), "choose a new output file")
        idle = bench["Idle"](args.wait_idle)
        partial = dict(schema="pel-native-pair-1", lane=args.lane, selected=args.function)
        with bench["partial_result"](args.output.with_name(args.output.name + ".partial"), partial, idle):
            data = run(args.before.resolve(), args.after.resolve(), args.bin.resolve(), args.lane, args.function, idle, partial)
            idle.record(data)
            audit(args.before, args.after, data)
    if args.audit:
        audit(args.before, args.after, data)
    else:
        with args.output.open("x") as out:
            json.dump(data, out, separators=(",", ":"), allow_nan=False)
            out.write("\n")
    for key, cell in data["summary"]["jobs"].items():
        print(f"{key:36} {cell['speedup']:6.3f}x   p10 {cell['p10']:.3f}  p90 {cell['p90']:.3f}   "
              f"{cell['faster']}/{suite['ROUNDS']} faster")
    print("Geometric mean across functions", data["summary"]["overall"])


if __name__ == "__main__":
    main()
