import argparse
from collections import Counter
import json
import os
from pathlib import Path
import runpy
from statistics import median
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[2]
L = runpy.run_path(str(ROOT / "benchmarks/editloop/linkcost.py"))
S = runpy.run_path(str(Path(__file__).with_name("sampling.py")))
W, R, D = S["W"], S["R"], L["D"]
require = D["require"]
LANES = ("table", "direct")
STAGES = ("build", "repeat")
METRICS = ("wall_s", "cpu_s", "monitor_s", "samples", "maxrss_mib", "group_rss_mib", "peak_mib")


def compare(binary, work, name, lane, interval):
    work.mkdir()
    project = work / "source"
    L["fixture"](project, name)
    cache = work.parent / "cache"
    store = cache / "proofs-v1"
    if store.exists():
        store.rename(work / "prior")
    env = {k: v for k, v in os.environ.items() if not k.startswith("PEL_")}
    env.update(PEL_FAST="1", PEL_OPT="integer", PEL_OLD="0", PEL_CACHE=str(cache), PEL_JOBS="2", PEL_NO_DIAGNOSE="1")
    steps = {}
    for stage in STAGES:
        profile = work / (stage + ".tsv")
        log = work / (stage + ".log")
        env["PEL_PROFILE"] = str(profile)
        if stage == "repeat":
            env["PEL_NO_SEARCH"] = "1"
        samples = Counter()

        def sample(pid):
            if lane == "direct":
                return R["resident_kib"](pid, samples)
            samples["table"] += 1
            return R["table_kib"](pid)

        start = S["cpu"]()
        data = R["measure"]([binary / "pel", "build", project], env=env, cwd=ROOT, log=log,
                            interval=interval, sampler=sample)
        data["monitor_s"] = round(S["cpu"]() - start - data["cpu_s"], 6)
        data["methods"] = dict(samples)
        require(data["status"] == 0, "failed build at " + stage)
        data.update(D["artifact"](project, shape="arm64"))
        data.update(D["profile"](profile, log.read_text()), sources=D["sources"](project))
        steps[stage] = data
    return steps


def summary(rows):
    return {lane: {stage: {k: median(r[lane][stage][k] for r in rows) for k in METRICS}
                   for stage in STAGES} for lane in LANES}


def sources():
    return {p.name: D["sha"](p) for p in (Path(__file__), Path(__file__).with_name("sampling.py"),
            ROOT / "hol/measure.py", ROOT / "hol/guard.py", ROOT / "benchmarks/editloop/linkcost.py")}


def hashes(row):
    return row and all(isinstance(s, str) and len(s) == 64 and all(c in "0123456789abcdef" for c in s)
                       for s in row.values())


def valid_step(row, interval):
    require(all(type(row[k]) in (int, float) and 0 <= row[k] < float("inf") for k in METRICS)
            and type(row["status"]) is int and row["status"] == 0 and row["wall_s"] > 0
            and type(row["samples"]) is int and row["samples"] > 0 and row["cpu_s"] > 0
            and abs(row["user_s"] + row["system_s"] - row["cpu_s"]) < .000002
            and row["peak_mib"] == max(row["maxrss_mib"], row["group_rss_mib"]) > 0
            and row["sample_interval_s"] == interval, "bad measurement")


def validate(result, *, retained=False):
    count, interval = result["count"], result["interval"]
    require(result["schema"] == "pel-sample-cost-1" and result["passed"] is True
            and type(count) is int and 2 <= count <= 32 and count % 2 == 0
            and type(interval) in (float, int) and .001 <= interval <= .1, "invalid settings")
    kit = result["kit"]
    require(kit["tools"].keys() == set(D["TOOLS"]) and hashes(kit["tools"])
            and kit["replay_tools"].keys() == {"check.py", "checkall.py", "guard.py"} and hashes(kit["replay_tools"])
            and hashes(result["drivers"]) and result["case"] in L["CASES"], "invalid measurement identity")
    check = result["verification"]
    require(type(check["status"]) is int and check["status"] == 0
            and all(type(check[k]) in (float, int) and 0 < check[k] < float("inf")
                    for k in ("cpu_s", "wall_s", "peak_mib")),
            "bad replay costs")
    rows = result["trials"]
    require(len(rows) == count and result["summary"] == summary(rows), "different summary")
    ref = rows[0]["table"]["build"]
    require(all(hashes(ref[k]) for k in ("sources", "code", "proof_sha256")), "missing program digests")
    with tempfile.TemporaryDirectory() as parent:
        project = Path(parent) / "source"
        L["fixture"](project, result["case"])
        require(ref["sources"] == D["sources"](project), "different fixture")
    require(ref["code"].keys() == {"arm64-function"} and type(ref["proof_bytes"]) is int
            and ref["proof_bytes"] > 0, "missing code or proof")
    stages = ["warm"]
    for i, pair in enumerate(rows):
        require(list(pair) == list(LANES if i % 2 == 0 else reversed(LANES)), "unbalanced order")
        for lane, both in pair.items():
            require(list(both) == list(STAGES), "unexpected build stages")
            stages.append(f"{lane}-{i}")
            for stage in STAGES:
                r = both[stage]
                valid_step(r, interval)
                require(all(ref[k] == r[k] for k in ("sources", "code", "proof_sha256", "proof_bytes")), "different result")
                methods = r["methods"]
                require(methods.get(lane, 0) > 0 and methods.get("table", 0) + methods.get("direct", 0) == r["samples"]
                        and methods.keys() <= {"table", "direct", "retry"}
                        and all(type(n) is int and 0 < n <= r["samples"] for n in methods.values())
                        and (lane == "direct" or methods == {"table": r["samples"]}), "missing samples")
                for key in ("proofs", "bodies", "auxiliary"):
                    D["budgeting"]["check_counts"](key, r[key])
                    require(r[key]["count"] == ref[key]["count"] > 0 and
                            r[key]["rate"] == (1 if stage == "repeat" else 0), "cache work differs")
                total = r["proofs"]["count"] + r["auxiliary"]["count"]
                require(len(r["proof_sha256"]) == total and type(r["prover_processes"]) is int
                        and r["prover_processes"] == (0 if stage == "repeat" else total), "unexpected search")
    D["budgeting"]["check_replay"]("sampler", result["replay"], "all")
    if retained:
        require(count >= 6 and "idle" in result and result["drivers"] == sources(), "incomplete comparison")
    if "idle" in result:
        runpy.run_path(str(ROOT / "hol/runbudget.py"))["check_pauses"](result["idle"], stages + ["replay"])


def run(result, args, folder, idle):
    tools = args.bin.resolve(strict=True)
    result["kit"] = D["identity"](tools)
    idle.before("warm")
    compare(tools, folder / "warm", args.case, "direct", args.interval)
    rows = result["trials"] = []
    for i in range(args.count):
        pair = {}
        for lane in (LANES if i % 2 == 0 else reversed(LANES)):
            step = f"{lane}-{i}"
            idle.before(step)
            pair[lane] = compare(tools, folder / step, args.case, lane, args.interval)
        rows.append(pair)
    result["summary"] = summary(rows)
    for lane, data in result["summary"].items():
        print(lane, data, flush=True)
    build = folder / "table-0/source/build"
    idle.before("replay")
    command = [sys.executable, "-I", "-B", D["checker_root"](tools) / "checkall.py", "--go", tools / "pel-check",
               "--py", "all", "--jobs", "2", "--log", folder / "replay", "--image", build / "program.holproof",
               "program_machine", build / "program.bin", build]
    log = folder / "verified.log"
    row = R["measure"](command, log=log, env=os.environ, cwd=ROOT)
    require(row["status"] == 0 and D["identity"](tools) == result["kit"], "failed replay or tools changed")
    result["verification"] = row
    result["replay"] = log.read_text().strip().splitlines()[-1]
    print(result["replay"], flush=True)


def main():
    ap = argparse.ArgumentParser(description="Measure process sampling and the same proof workload in alternating order.")
    ap.add_argument("output", type=Path)
    ap.add_argument("--bin", type=Path, required=True)
    ap.add_argument("--count", type=int, default=6)
    ap.add_argument("--interval", type=float, default=0.05)
    ap.add_argument("--case", choices=L["CASES"], default="calllib/byte_pair")
    args, idle = W["options"](ap)
    require(2 <= args.count <= 32 and not args.count % 2 and .001 <= args.interval <= .1 and sys.platform == "darwin",
            "invalid settings or unsupported host")
    output = args.output.resolve()
    output.mkdir(parents=True)
    result = dict(schema="pel-sample-cost-1", count=args.count, interval=args.interval, case=args.case, drivers=sources(), passed=False)
    try:
        with W["workspace"](output, result, True) as folder:
            run(result, args, folder, idle)
        idle.record(result)
        validate(dict(result, passed=True))
        result["passed"] = True
    finally:
        idle.record(result)
        (output / "result.json").write_text(json.dumps(result, indent=2, allow_nan=False) + "\n")


if __name__ == "__main__":
    main()
