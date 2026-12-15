import argparse
from contextlib import ExitStack
import json
import math
import os
from pathlib import Path
import platform
import runpy
import statistics
import tempfile
import time


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
edit = runpy.run_path(str(HERE / "rejections.py"))
scratch, sessions, identity, require, sha = (edit[k] for k in ("scratch", "sessions", "identity", "require", "sha"))
snapshot = runpy.run_path(str(HERE / "monitor.py"))["snapshot"]
LANES = ("before", "after")


def commands(count):
    for i, label in enumerate(["initial", "warm", *[f"resume-{j}" for j in range(count)]]):
        for lane in LANES[::1 if i % 2 == 0 else -1]:
            yield label, lane


def summarize(rows):
    resumed = [v for label, v in rows.items() if label.startswith("resume-")]
    data = {key: statistics.median(v["process"][key] for v in resumed)
            for key in ("cpu_s", "wall_s", "peak_mib")}
    data["idle_cpu_s"] = statistics.median(v["quiet"]["cpu_s"] for v in resumed)
    data["idle_rate"] = statistics.median(v["quiet"]["cpu_s"] / v["quiet"]["wall_s"] for v in resumed)
    data["max_wall_s"] = max(v["process"]["wall_s"] for v in resumed)
    return data


def quiet(editor, seconds):
    before = snapshot(editor.p.pid)
    start = time.monotonic()
    time.sleep(seconds)
    elapsed = time.monotonic() - start
    after = snapshot(editor.p.pid)
    return dict(wall_s=round(elapsed, 6), cpu_s=round(after[0] - before[0], 6),
                start_mib=before[1] / 1024, end_mib=after[1] / 1024)


def run(work, bins, data, idle):
    path = work / "project"
    original, result = edit["project"](path, data["case"])
    data["sources"] = {file.name: sha(file) for file in sorted(path.iterdir())}
    processes, profiles, offsets = {}, {}, dict.fromkeys(LANES, 0)
    with ExitStack() as stack:
        for label, lane in commands(data["count"]):
            key = lane + "/" + label
            idle.before(key)
            data["order"].append(key)
            if label == "initial":
                env = {k: v for k, v in os.environ.items() if not k.startswith("PEL_")}
                profiles[lane] = work / (lane + ".tsv")
                env.update(PEL_JOBS=str(data["jobs"]), PEL_CACHE=str(work / (lane + "-cache")), PEL_FAST="1",
                           PEL_NO_DIAGNOSE="1", PEL_PROFILE=str(profiles[lane]), PEL_EDIT_PROVER="worker")
                editor = edit["Session"]((bins[lane] / "pel", "edit", path), env, work / (lane + ".log"))
                processes[lane] = stack.enter_context(editor)
            editor = processes[lane]
            pause = quiet(editor, data["seconds"]) if label.startswith("resume-") else None
            row, offsets[lane] = edit["measure"](editor, path / "main.pel", original, result, label,
                                                 profiles[lane], offsets[lane], None)
            data["requests"][lane][label] = dict(row, quiet=pause)
    require(data["sources"] == {file.name: sha(file) for file in sorted(path.iterdir())}, "changed source files")
    data["sessions"] = {k: editor.summary for k, editor in processes.items()}
    data["summary"] = {k: summarize(rows) for k, rows in data["requests"].items()}


def validate(data, retained=False):
    count, seconds = data["count"], data["seconds"]
    require(data["schema"] == "pel-editor-idle-1" and data["passed"] is True and data["case"] in edit["CASES"]
            and type(count) is int and 1 <= count <= 64 and type(seconds) is int and 1 <= seconds <= 60
            and type(data["jobs"]) is int and 1 <= data["jobs"] <= 32, "invalid idle measurement")
    if retained:
        require(count >= 4 and seconds >= 3 and data["case"] == "copy" and data["jobs"] == 2, "short idle run")
    for field in ("versions", "summary", "sessions", "requests"):
        require(data[field].keys() == set(LANES), "missing editor pair")
    a, b = (data["versions"][lane] for lane in LANES)
    require(a["replay_tools"] == b["replay_tools"] and a["tools"].keys() == b["tools"].keys()
            == {"pel", "pel-prover", "pel-check", "pel-verify"}
            and {k for k, v in a["tools"].items() if b["tools"][k] != v} == {"pel"}, "unpaired tools")
    with tempfile.TemporaryDirectory() as directory:
        project = Path(directory) / "project"
        edit["project"](project, data["case"])
        require(data["sources"] == {path.name: sha(path) for path in sorted(project.iterdir())},
                "different idle project")
    order = [lane + "/" + label for label, lane in commands(count)]
    require(data["order"] == order, "unexpected sample order")
    if retained or "idle" in data:
        runpy.run_path(str(ROOT / "hol/runbudget.py"))["check_pauses"](data["idle"], order)
    main = data["requests"]["before"]["initial"]["checker"]
    for lane, rows in data["requests"].items():
        require(list(rows) == [label for label, k in commands(count) if k == lane], "missing measurement")
        session = data["sessions"][lane]
        sessions["cpu_account"](rows, session)
        require(session["status"] == 0 and session["samples"] > 0, "incomplete editor session")
        for label, row in rows.items():
            check = row["checker"]
            require(row["source"] == data["sources"]["main.pel"] and row["stages"] == ["generated", "checked"]
                    and check.keys() == main.keys() and all(check[k] == main[k] for k in main if k not in ("Hits", "Replayed"))
                    and check["Files"] > 0 and check["Steps"] > 0,
                    "editor changed the proof or image")
            if label == "initial":
                require(check["Replayed"] == check["Steps"] and check["Hits"] == 0, "reused initial proof")
            else:
                require(check["Replayed"] == 0 and check["Hits"] == check["Files"]
                        and row["proof"]["count"] == row["proof"]["hits"] > 0,
                        "idle session lost proof state")
            proof = row["proof"]
            sessions["base"]["account"]["check_counts"](label, proof)
            require(row["body"] == ("proved" if label == "initial" else "unchanged")
                    and row["body"] in proof["statuses"] and proof == data["requests"]["before"][label]["proof"]
                    and proof["count"] > 0, "unpaired proof work")
            require(all(math.isfinite(row["process"][k]) and row["process"][k] > 0 for k in ("wall_s", "peak_mib")),
                    "invalid response measurement")
            rest = row["quiet"]
            if label.startswith("resume-"):
                require(all(type(rest[k]) in (int, float) and math.isfinite(rest[k]) for k in
                            ("wall_s", "cpu_s", "start_mib", "end_mib"))
                        and rest["wall_s"] >= seconds and min(rest["start_mib"], rest["end_mib"]) > 0
                        and 0 <= rest["cpu_s"] <= row["process"]["idle_cpu_s"] + .000002,
                        "inconsistent idle interval")
            else:
                require(rest is None, "unexpected idle interval")
        require(summarize(rows) == data["summary"][lane], "wrong idle statistics")


def main():
    parser = argparse.ArgumentParser(description="Measure resident editor CPU during an idle interval and at the next check.")
    parser.add_argument("output", type=Path)
    for lane in LANES:
        parser.add_argument("--" + lane, type=Path, required=True)
    parser.add_argument("--case", choices=edit["CASES"], default="copy")
    parser.add_argument("--count", type=int, default=4)
    parser.add_argument("--seconds", type=int, default=3)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--keep-work", action="store_true")
    args, idle = scratch["options"](parser)
    require(1 <= args.count <= 64 and 1 <= args.jobs <= 32 and 1 <= args.seconds <= 60, "invalid idle run")
    bins = {lane: getattr(args, lane).resolve() for lane in LANES}
    output = args.output.resolve()
    output.mkdir(parents=True)
    result = dict(schema="pel-editor-idle-1", passed=False, jobs=args.jobs, count=args.count, case=args.case,
                  seconds=args.seconds, host=platform.machine(), versions={k: identity(v) for k, v in bins.items()},
                  order=[], requests={lane: {} for lane in LANES})
    try:
        with scratch["workspace"](output, result, not args.keep_work) as work:
            run(work, bins, result, idle)
        require(all(identity(v) == result["versions"][k] for k, v in bins.items()), "changed tools")
        idle.record(result)
        validate(dict(result, passed=True))
        result["passed"] = True
        print(result["summary"])
    finally:
        idle.record(result)
        (output / "result.json").write_text(json.dumps(result, indent=2, allow_nan=False) + "\n")


if __name__ == "__main__":
    main()
