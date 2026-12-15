import argparse
import json
from pathlib import Path
import runpy
from statistics import median


ROOT = Path(__file__).resolve().parents[2]
W = runpy.run_path(str(ROOT / "hol/benchwork.py"))
E = runpy.run_path(str(ROOT / "hol/editbudget.py"))
S, require = E["sessions"], E["require"]
LANES = ("before", "after")
TOOLS = ("pel", "pel-prover", "pel-check")


def order(index):
    return LANES if index % 2 == 0 else LANES[::-1]


class Load:
    def __init__(self, idle, prefix):
        self.idle, self.prefix = idle, prefix

    def before(self, name):
        self.idle.before(self.prefix + "/" + name)


def summary(trials):
    result = {}
    for lane in LANES:
        edits = {f"edit-{i}-{name}": row for i, trial in enumerate(trials)
                 for name, row in trial[lane]["phases"].items() if name.startswith("edit-")}
        report = S["summarize"](edits)
        report["others"] = {
            label: {field: median(trial[lane]["phases"][label]["process"][field] for trial in trials)
                    for field in E["METRICS"]}
            for label in ("initial", "warm", "invalid", "restore")
        }
        report["phases_s"] = {key: median(row["profile"]["seconds"][key] for row in edits.values())
                              for key in ("inputs", "sources", "code", "bodies", "generated", "checked", "replayed")}
        result[lane] = report
    return result


def validate(out, *, retained=False):
    trials, edits, fixture, jobs = (out[k] for k in ("trials", "edits", "fixture", "jobs"))
    require(out["schema"] == "pel-edit-comparison-2" and out["passed"] is True and type(jobs) is int
            and 1 <= jobs <= 64 and type(edits) is int and 1 <= edits <= 1024 and len(trials) == out["pairs"]
            and type(out["pairs"]) is int and 1 <= len(trials) <= 16, "wrong comparison parameters")
    _, files, expected, key, shape = E["workload"](fixture, edits)
    require(key == out["inputs"] and shape == out["graph"], "different input graph")
    if retained:
        require(len(trials) % 2 == 0 and edits >= 20 and "idle" in out, "unbalanced retained run")
    baseline = trials[0]["before"]
    harness = baseline["harness"]
    require({"session.py", "baseline.py", "monitor.py", "workload.py", "compare.py"} <= harness.keys()
            and all(map(E["digest"], harness.values())), "missing comparison scripts")
    tools = {k: trials[0][k]["tools"] for k in LANES}
    for t in tools.values():
        require(t.keys() == set(TOOLS) and all(E["digest"](x) for x in t.values()), "invalid tools")
    changes = sorted(k for k in TOOLS if tools["before"][k] != tools["after"][k])
    require(changes and changes == out["changed_tools"], "different tool changes")
    if retained:
        require(changes == ["pel"] and fixture == "shared-16383" and jobs == 4, "wrong compiler comparison")
    stages = []
    for i, pair in enumerate(trials):
        require(tuple(pair) == order(i), "different order")
        for lane, trial in pair.items():
            require("files" not in trial and all(trial[k] == baseline[k] for k in ("os", "cpu", "python", "harness")),
                    "inconsistent host or measurement harness")
            E["session"](dict(trial, files=files), fixture, edits, jobs, tools[lane], False, cache="empty")
            for label in expected:
                stages.append(f"{i}/{lane}/{fixture}/{label}")
                original, row = (t["phases"][label] for t in (baseline, trial))
                require(all(row.get(k) == original.get(k)
                            for k in ("inputs", "local", "checker", "linked", "calls", "stages", "rejected")),
                        f"proof, verifier or edit result changed at {label}")
    if "idle" in out:
        runpy.run_path(str(ROOT / "hol/runbudget.py"))["check_pauses"](out["idle"], stages)
    require(out["summary"] == summary(trials), "wrong distribution")


def compare(folder, out, tools, idle):
    fixture = out["fixture"]
    _, files, _, out["inputs"], out["graph"] = E["workload"](fixture, out["edits"])
    for i in range(out["pairs"]):
        pair = {}
        for lane in order(i):
            work = folder / f"{i}-{lane}"
            work.mkdir()
            trial = dict(schema="pel-edit-session-2", fixture=fixture, compiler=E["MODE"])
            S["trial"](trial, work, tools[lane], out["jobs"], None, out["edits"], idle=Load(idle, f"{i}/{lane}"))
            require(trial.pop("files") == files, "edit corpus changed")
            trial["passed"] = True
            pair[lane] = trial
        out["trials"].append(pair)
    ref = out["trials"][0]
    out["changed_tools"] = sorted(k for k in TOOLS if ref["before"]["tools"][k] != ref["after"]["tools"][k])
    out["summary"] = summary(out["trials"])


def main():
    parser = argparse.ArgumentParser(description="Compare edit sessions with fresh, isolated caches in alternate order.")
    parser.add_argument("output", type=Path)
    for lane in LANES:
        parser.add_argument("--" + lane, type=Path, required=True)
    parser.add_argument("--fixture", default="shared-16383")
    parser.add_argument("--edits", type=int, default=20)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--pairs", type=int, default=2)
    args, idle = W["options"](parser)
    require(1 <= args.pairs <= 16 and 1 <= args.edits <= 1024 and 1 <= args.jobs <= 64, "invalid arguments")
    tools = {k: getattr(args, k).resolve(strict=True) for k in LANES}
    out = dict(schema="pel-edit-comparison-2", jobs=args.jobs, pairs=args.pairs, fixture=args.fixture,
               edits=args.edits, trials=[], passed=False)
    dest = args.output.resolve()
    dest.mkdir(parents=True)
    try:
        with W["workspace"](dest, out, True) as folder:
            compare(folder, out, tools, idle)
        idle.record(out)
        validate(dict(out, passed=True))
        for lane, row in out["summary"].items():
            print(lane, row["wall_s"], row["cpu_s"], row["peak_mib"])
        out["passed"] = True
    finally:
        (dest / "result.json").write_text(json.dumps(out, indent=2, allow_nan=False) + "\n")


if __name__ == "__main__":
    main()
