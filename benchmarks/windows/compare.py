import argparse
import json
from pathlib import Path
import platform
import runpy
import statistics

ROOT = Path(__file__).resolve().parents[2]
checks = runpy.run_path(str(ROOT / "hol/readcheck.py"))
loop = runpy.run_path(str(ROOT / "hol/devloop.py"))
Trial, sha, require = (loop[k] for k in ("Trial", "sha", "require"))
MODES = ("ordinary", "guarded")


def record(trial, app, name, mode, repeat):
    key = name + "-" + mode + ("-warm" if repeat else "")
    path = trial.work / (key + ".tsv")
    output = trial.run(key, trial.tools / "pel", "build", app, PEL_PROFILE=str(path),
                       PEL_CACHE=str(trial.work / mode / "cache"))
    row = trial.rows[key]
    profile = loop["profile"](path, output)
    row.update({k: profile[k] for k in ("proofs", "bodies", "labels_searched", "labels_replayed")})
    build = app / "build"
    report = json.loads((build / "report.json").read_text())
    require(report["exact"] and not report["assumptions"] and not report["given"] and not report["open"],
            "ordinary compiled code and exact contracts required")
    image = build / "program.bin"
    require(sha(image) == report["targets"][0]["sha256"], "mismatched function bytes")
    proof = build / "program.holproof"
    facts = (build / "program.thy").read_text()
    strong = report["contract_theorem"].replace("_machine", "_read")
    require(("theorem " + strong + ":" in facts) == (mode == "guarded"), "unexpected entry proof")
    proofs = list(build.glob("*.holproof"))
    row.update(image=sha(image), code=image.stat().st_size, stack=report["stack_bytes"],
               proof=sha(proof), proof_bytes=sum(p.stat().st_size for p in proofs), traces=len(proofs))
    return row


def summarize(rows, programs):
    result = {}
    for mode in MODES:
        for warm in ("", "-warm"):
            subset = [rows[f"{name}-{mode}{warm}"] for name in programs]
            hits = sum(t["proofs"]["hits"] for t in subset)
            count = sum(t["proofs"]["count"] for t in subset)
            result[mode + warm] = dict(
                wall_s=sum(t["wall_s"] for t in subset), median_s=statistics.median(t["wall_s"] for t in subset),
                cpu_s=sum(t["cpu_s"] for t in subset), peak_mib=max(t["group_rss_mib"] for t in subset),
                hits=hits, requests=count, rate=hits / count, bytes=sum(t["code"] for t in subset),
                project_proof_bytes=sum(t["proof_bytes"] for t in subset))
    return result


def compare(work, tools, jobs, reverse):
    rows = {}
    trial = Trial(work, tools, jobs, rows)
    projects = {mode: [] for mode in MODES}
    for mode in MODES:
        (work / mode).mkdir()
    programs = {}
    for i, (name, files, windows) in enumerate(checks["programs"]()):
        baseline = None
        for mode in MODES[::-1] if bool(i % 2) ^ reverse else MODES:
            app = work / mode / name
            checks["install"](app, files, windows if mode == "guarded" else None)
            projects[mode].append(app)
            row = record(trial, app, name, mode, False)
            pair = (row["image"], row["stack"])
            if baseline is None:
                baseline = pair
            require(pair == baseline, f"{name}: read windows changed machine code or frame")
            warm = record(trial, app, name, mode, True)
            require(warm["image"] == row["image"] and warm["proof"] == row["proof"]
                    and warm["stack"] == row["stack"] and row["proof_bytes"] > 0
                    and warm["bodies"]["hits"] == warm["bodies"]["count"] > 0
                    and warm["proofs"]["hits"] == warm["proofs"]["count"] > 0,
                    f"{name}: warm proof mismatch")
        programs[name] = dict(windows=windows, sha256=baseline[0], stack=baseline[1])
    for mode in MODES:
        key = "replay-" + mode
        args = checks["replay_args"](projects[mode], jobs, work / (key + "-logs"), tools / "pel-check")
        text = trial.run(key, *args)
        summary = text.strip().splitlines()[-1]
        checks["budget"]["check_replay"](key, summary, "all")
        rows[key]["replay"] = summary
    return dict(programs=programs, rows=rows, summary=summarize(rows, programs))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("--bin", required=True, type=Path)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--reverse", action="store_true")
    args = parser.parse_args()
    dest = args.output.resolve()
    tools = args.bin.resolve(strict=True)
    data = compare(dest, tools, args.jobs, args.reverse)
    data.update(schema="pel-read-windows-1", host=platform.platform(), jobs=args.jobs, reverse=args.reverse,
                tools={k: sha(tools / k) for k in loop["TOOLS"]})
    (dest / "result.json").write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")
    print(json.dumps(data["summary"], indent=2))


if __name__ == "__main__":
    main()
