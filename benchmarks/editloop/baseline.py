import argparse
import json
import math
import os
from pathlib import Path
import platform
import re
import runpy
import sys


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
fixture = runpy.run_path(str(HERE / "workload.py"))
require, sha = fixture["require"], fixture["sha"]
distribution = runpy.run_path(str(HERE / "costs.py"))["distribution"]
measure = runpy.run_path(str(ROOT / "hol/measure.py"))["measure"]
account = runpy.run_path(str(ROOT / "hol/loopbudget.py"))


def profile(path, name):
    rows = [line.split("\t") for line in path.read_text().splitlines()]
    stages = [(r[1], float(r[2])) for r in rows if r[0] == "stage"]
    runs = [(r[1], float(r[3]), r[4]) for r in rows if r[0] == "run"]
    body = [r for r in rows if r[:2] == ["run", name + "_body"]]
    require(stages and stages[0][0] == "start" and body, f"missing timing in {path}")
    elapsed = float(body[-1][2]) + float(body[-1][3]) - stages[0][1]
    require(math.isfinite(elapsed) and elapsed > 0, "invalid body latency")
    local = [r for r in runs if r[0].startswith(name + "_")]
    workers = [r for r in rows if r[0] == "prover"]
    linked = next((i for i, r in enumerate(rows) if r[:2] == ["stage", "freedom"]), len(rows))
    proposals = [dict(name=r[1], kind=r[2], instructions=int(r[3])) for r in rows if r[0] == "proposal"]
    return dict(proposals=proposals, body_s=round(elapsed, 6), body_status=body[-1][-1], proof=account["counts"](runs),
                body=account["counts"]([r for r in runs if r[0].endswith("_body")]),
                target=account["counts"](local), workers=len(workers),
                loads_s=round(sum(float(r[4]) for r in workers), 6),
                target_loads_s=round(sum(float(r[4]) for r in workers if Path(r[1]).stem.startswith(name + "_")), 6),
                target_cost_s={n: t for n, t, _ in local},
                link_cost_s={r[1]: float(r[3]) for r in rows[linked:]
                             if r[0] == "run" and re.fullmatch(r"program(_(pack\d+|support))?", r[1])},
                seconds={end: round(b - a, 3) for (_, a), (end, b) in zip(stages, stages[1:])})


def evidence(build, target):
    report = json.loads((build / "report.json").read_text())
    require(report["contract_theorem"] == "program_machine_code" and not report["assumptions"] and not report["given"],
            "unexpected final contract or assumptions")
    groups = {p.stem: sha(p) for p in sorted(build.glob("program*.holproof"))
              if re.fullmatch(r"program(_(pack\d+|support))?", p.stem)}
    require("program" in groups, "missing final proof")
    return dict(local=fixture["inspect"](build, target), link=groups, linked_bytes=report["linked_bytes"])


def summary(rows):
    edits = [r for name, r in rows.items() if name.startswith("edit-")]
    stats = {k: distribution([r["process"][k] for r in edits]) for k in ("wall_s", "cpu_s", "peak_mib")}
    stats["body_s"] = distribution([r["profile"]["body_s"] for r in edits])
    stats["distinct"] = {key: len({r["evidence"]["local"]["proofs"][key] for r in edits})
                         for key in ("body", "code")}
    stats["distinct"]["instructions"] = len({r["evidence"]["local"]["instructions"] for r in edits})
    stats["hits"] = sum(r["profile"]["proof"]["hits"] for r in edits)
    stats["requests"] = sum(r["profile"]["proof"]["count"] for r in edits)
    return stats


def setup(out, tools, project, jobs, cache):
    data = fixture["prepare"](project, out["fixture"])
    target = data["target"]
    out.update(data, jobs=jobs, tools={k: sha(tools / k) for k in ("pel", "pel-prover", "pel-check")},
               cpu=platform.machine(), os=platform.platform(), python=platform.python_version(),
               harness={p.name: sha(p) for p in sorted(HERE.glob("*.py"))},
               cache="preexisting" if cache and cache.exists() else "empty")
    env = {k: v for k, v in os.environ.items() if not k.startswith("PEL_")}
    env.update(PEL_CACHE=str(cache or project.parent / "cache"), PEL_JOBS=str(jobs),
               PEL_FAST="1", PEL_NO_DIAGNOSE="1")
    return target, env


def trial(out, work, tools, jobs, cache, count, crosscheck):
    project = work / "project"
    name, env = setup(out, tools, project, jobs, cache)
    if out.get("proposal"):
        env["PEL_PREVIEW"] = out["proposal"]
    build = project / "build"
    source = project / (name + ".pel")
    original = source.read_bytes()
    rows = out["phases"] = {}

    def run(label, raw):
        source.write_bytes(raw)
        log, path = work / (label + ".log"), work / (label + ".tsv")
        metrics = measure((tools / "pel", "build", project), cwd=ROOT, env=env | {"PEL_PROFILE": str(path)},
                          log=log, timeout=14400, interval=0.02)
        row = rows[label] = dict(source=sha(source), process=metrics)
        require(metrics["status"] == int(label == "invalid"), f"{label} unexpected status, see {log}")
        costs = row["profile"] = profile(path, name)
        require(0 < costs["body_s"] <= metrics["wall_s"] + .01, f"{label} clock skew")
        print(f"{label} body {costs['body_s']:.3f} s, full {metrics['wall_s']:.3f} s, "
              f"CPU {metrics['cpu_s']:.3f} s, peak {metrics['peak_mib']:.1f} MiB, "
              f"{costs['proof']['hits']}/{costs['proof']['count']} proof hits", flush=True)
        if label == "invalid":
            reject = log.read_text()
            require(costs["body_status"] == "failed" and "postcondition does not follow" in reject and
                    name + ": no proof" in reject and not any((build / p).exists() for p in
                    ("report.json", "report.txt", "report.sha256", name + "_body.holproof")),
                    "invalid body was not cleanly rejected")
            return
        item = row["evidence"] = evidence(build, name)
        if label.startswith("edit-"):
            require(costs["body_status"] == "proved", "fresh edit did not require a body proof")
            require(item["local"]["proofs"]["face"] == rows["initial"]["evidence"]["local"]["proofs"]["face"],
                    "contract unexpectedly changed")
        if label in {"warm", "restore"}:
            require(item == rows["initial"]["evidence"] and costs["body_status"] in account["HITS"],
                    label + " failed to recover original evidence")
        if crosscheck and label in {"initial", "edit-0", "restore"}:
            replay = work / f"{label}.replay.log"
            cmd = (sys.executable, "-I", "-B", "hol/checkall.py", "--go", tools / "pel-check",
                   "--jobs", str(min(2, jobs)), "--py", name + "_body", "--log", work / f"{label}.check", build)
            row["replay"] = measure(cmd, cwd=ROOT, env=env, log=replay, timeout=14400, interval=.05)
            row["checked"] = replay.read_text().strip().splitlines()[-1]
            require(row["replay"]["status"] == 0 and re.search(
                r"checked: [1-9]\d* traces, [1-9]\d* inferences, \d+ bytes by check.go; [1-9]\d* traces, "
                r"[1-9]\d* inferences, \d+ bytes by check.py; unchecked: 0$", row["checked"]),
                f"{label} independent replay incomplete, see {replay}")

    run("initial", original)
    for label, raw in fixture["variants"](out["fixture"], original, count):
        run(label, raw)
    out["summary"] = summary(rows)
    out["passed"] = True


def options():
    parser = argparse.ArgumentParser()
    parser.add_argument("work", type=Path)
    parser.add_argument("--keep-work", action="store_true", help="retain generated projects and the local cache")
    parser.add_argument("--bin", type=Path, required=True)
    parser.add_argument("--fixture", default="checker")
    parser.add_argument("--edits", type=int, default=20)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--cache", type=Path)
    parser.add_argument("--replay", action="store_true")
    parser.add_argument("--proposal", choices=("native", "compare", "theory", "0"))
    return parser.parse_args()


def main():
    args = options()
    work = args.work.resolve()
    require(1 <= args.edits <= 1024 and 1 <= args.jobs <= 64, "invalid edit count or job count")
    work.mkdir(parents=True)
    out = dict(schema="pel-edit-baseline-1", fixture=args.fixture, passed=False, replay=args.replay, proposal=args.proposal)
    workspace = runpy.run_path(str(HERE.parents[1] / "hol/benchwork.py"))["workspace"]
    try:
        with workspace(work, out, not args.keep_work) as temp:
            trial(out, temp, args.bin.resolve(), args.jobs, args.cache.resolve() if args.cache else None, args.edits,
                  args.replay)
    finally:
        (work / "result.json").write_text(json.dumps(out, indent=2, allow_nan=False) + "\n")


if __name__ == "__main__":
    main()
