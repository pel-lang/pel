import argparse
from contextlib import ExitStack
import json
import hashlib
import tempfile
import math
import os
from pathlib import Path
import platform
import re
import runpy


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
scratch = runpy.run_path(str(ROOT / "hol/benchwork.py"))
sessions = runpy.run_path(str(HERE / "session.py"))
Session, require, sha = (sessions[k] for k in ("Session", "require", "sha"))
identity = runpy.run_path(str(ROOT / "hol/devloop.py"))["identity"]
REASONS = ("the ensures of main at this return", "postcondition does not follow")
CASES = {"copy": ("copy", "main", "r", ["copy"]),
         "read": ("calllib", "byte_pair", "x + y", ["get_byte"]),
         "scale": ("composelib", "pair_scale", "times(sum, scale)", ["plus", "times"])}


def project(root, name):
    directory, function, returned, others = CASES[name]
    files = ROOT / "examples" / directory
    root.mkdir()
    original = (files / (function + ".pel")).read_text()
    source = original.replace("fn " + function + "(", "fn main(")
    result = "return " + returned + ";"
    require(source.count(result) == 1 and "fn main(" in source, "missing call result")
    (root / "main.pel").write_text(source)
    for module in others:
        file = files / (module + ".pel")
        (root / file.name).write_bytes(file.read_bytes())
    settings = 'target = "function"\nexact = true\n'
    if name == "read":
        settings += 'path = "driver"\n'
    (root / "pel.toml").write_text(settings)
    return source, result


def measure(editor, file, original, statement, label, profile, offset, value):
    valid = value is None
    text = original if valid else original.replace(statement, f"return {value};")
    file.write_text(text)
    diagnostic_start = editor.log.stat().st_size if editor.log.exists() else 0
    events, metrics = editor.request("main")
    require(not (file.parent / "build").exists(), "edit emitted a delivery")
    with profile.open("rb") as stream:
        stream.seek(offset)
        block = stream.read()
        offset = stream.tell()
    require(block.count(b"stage\tstart\t") == block.count(b"stage\tend\t") == 1, "incomplete profile")
    part = profile.with_name(profile.stem + "-" + label + ".tsv")
    part.write_bytes(block)
    stats = sessions["base"]["profile"](part, "main")
    row = dict(source=sha(file), process=metrics, stages=list(events), body=stats["body_status"],
               proof=stats["proof"], target_s=stats["target_cost_s"]["main_body"])
    require(stats["body"]["count"] == 1 and not stats["link_cost_s"], "wrong verification scope")
    if valid:
        checked = sessions["check"](events, label, "main")
        row["checker"] = {k: checked["checker"][k] for k in
                          ("Name", "Proof", "Face", "Machine", "Code", "Calls", "Contract", "Steps", "Files", "Hits", "Replayed")}
    else:
        with editor.log.open("rb") as stream:
            stream.seek(diagnostic_start)
            diagnostic = stream.read().decode(errors="replace")
        row["reason"] = next((text for text in REASONS if text in diagnostic), None)
        require(list(events) == ["rejected"] and row["body"] == "failed" and row["reason"],
                "incorrect return was not rejected at its contract " + diagnostic[-950:])
        row["reason_in_event"] = row["reason"] in events["rejected"]["error"]
    return row, offset


def summary(rows):
    rejected = [v for k, v in rows.items() if k.startswith("reject-")]
    require(len({r["source"] for r in rejected}) == len(rejected), "repeated edit")
    result = {k: sessions["distribution"]([r["process"][k] for r in rejected]) for k in ("wall_s", "cpu_s", "peak_mib")}
    result["target_s"] = sessions["distribution"]([r["target_s"] for r in rejected])
    for k in ("hits", "count"):
        result[k] = sum(row["proof"][k] for row in rejected)
    return result


def run(root, name, bins, count, jobs, idle):
    path = root / name
    original, result = project(path, name)
    files = {p.name: sha(p) for p in sorted(path.iterdir())}
    out = dict(files=files, requests={k: {} for k in bins}, order={}, summary={})
    log, sessions_by_lane, offsets = {}, {}, dict.fromkeys(bins, 0)
    commands = [("initial", None), ("warm", None)]
    for index in range(count):
        commands.extend([(f"reject-{index}", index), (f"restore-{index}", None)])
    with ExitStack() as stack:
        for lane, tools in bins.items():
            key = name + "-" + lane
            log[lane] = root / (key + ".tsv")
            env = {k: v for k, v in os.environ.items() if not k.startswith("PEL_")}
            env.update(PEL_JOBS=str(jobs), PEL_CACHE=str(root / (lane + "-cache")), PEL_FAST="1",
                       PEL_NO_DIAGNOSE="1", PEL_PROFILE=str(log[lane]), PEL_EDIT_PROVER="worker")
            sessions_by_lane[lane] = Session((tools / "pel", "edit", path), env, root / (key + ".log"))
        for i, (label, value) in enumerate(commands):
            order = list(bins)
            if (i // 2) % 2:
                order.reverse()
            out["order"][label] = order
            for lane in order:
                idle.before("/".join((name, label, lane)))
                if label == "initial":
                    sessions_by_lane[lane] = stack.enter_context(sessions_by_lane[lane])
                row, offsets[lane] = measure(sessions_by_lane[lane], path / "main.pel", original, result,
                                             label, log[lane], offsets[lane], value)
                rows = out["requests"][lane]
                rows[label] = row
                if value is None and label != "initial":
                    prior, now = rows["initial"]["checker"], row["checker"]
                    require(all(prior[k] == now[k] for k in prior if k not in ("Replayed", "Hits"))
                            and now["Replayed"] == 0 and now["Hits"] == now["Files"],
                            "original proof not recovered")
                print(name, label, lane, f"{row['process']['wall_s']:.4f}s", flush=True)
            a, b = (out["requests"][k][label] for k in bins)
            require(a["source"] == b["source"] and a["stages"] == b["stages"], "different input or verdict")
            if value is not None:
                require(a["reason"] == b["reason"], "different contract failure")
            else:
                require(all(a["checker"][k] == b["checker"][k] for k in
                            ("Name", "Machine", "Code", "Calls", "Contract", "Face")), "different verified function")
    require(files == {p.name: sha(p) for p in sorted(path.iterdir())}, "failed to restore input")
    out["sessions"] = {lane: editor.summary for lane, editor in sessions_by_lane.items()}
    out["summary"] = {k: summary(v) for k, v in out["requests"].items()}
    return out


def validate(report, count=4):
    require(report["schema"] == "pel-edit-rejections-2" and report["passed"] is True and
            report["cases"].keys() == CASES.keys() and report["count"] == count and report["jobs"] == 2,
            "incomplete comparison")
    a, b = (report["versions"][key] for key in ("before", "after"))
    require(a["tools"].keys() == b["tools"].keys() == {"pel", "pel-prover", "pel-verify", "pel-check"}
            and {name for name in a["tools"] if a["tools"][name] != b["tools"][name]} == {"pel-prover"}
            and a["replay_tools"] == b["replay_tools"], "unrelated tool change")
    stages = []
    for name, case in report["cases"].items():
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory) / name
            source, statement = project(root, name)
            require(case["files"] == {p.name: sha(p) for p in root.iterdir()}, "different project")
        edits = {"initial": source, "warm": source}
        for i in range(count):
            edits[f"reject-{i}"] = source.replace(statement, f"return {i};")
            edits[f"restore-{i}"] = source
        orders = {}
        require(case["requests"].keys() == {"before", "after"}, "wrong lanes")
        for i, label in enumerate(edits):
            order = ["before", "after"] if (i // 2) % 2 == 0 else ["after", "before"]
            orders[label] = order
            stages.extend("/".join((name, label, lane)) for lane in order)
        require(case["order"] == orders, "unbalanced trials")
        require(case["sessions"].keys() == case["requests"].keys(), "missing session metrics")
        for lane, rows in case["requests"].items():
            sessions["cpu_account"](rows, case["sessions"][lane])
            require(rows.keys() == edits.keys() and summary(rows) == case["summary"][lane], "wrong totals")
            initial = rows["initial"]["checker"]
            for label, row in rows.items():
                proof = row["proof"]
                other = case["requests"]["before"][label]
                require(row["source"] == hashlib.sha256(edits[label].encode()).hexdigest()
                        and all(math.isfinite(row["process"][k]) and row["process"][k] > 0
                                for k in ("wall_s", "peak_mib"))
                        and math.isfinite(row["process"]["cpu_s"]) and row["process"]["cpu_s"] >= 0
                        and math.isfinite(row["target_s"]) and row["target_s"] >= 0, "bad edit measurement")
                account = sessions["base"]["account"]
                account["check_counts"](label, proof)
                require(proof["count"] > 0 and row["body"] in proof["statuses"]
                        and row["body"] == other["body"] and proof == other["proof"],
                        "inconsistent proof work")
                if label.startswith("reject-"):
                    require(row["stages"] == ["rejected"] and "checker" not in row and row["body"] == "failed"
                            and proof["statuses"].get("failed") == 1 and "main_body" in proof["searched"]
                            and row["reason"] == other["reason"] and row["reason"] in REASONS
                            and type(row["reason_in_event"]) is bool, "wrong failure")
                else:
                    r = row["checker"]
                    require(r["Name"] == "main" and r["Contract"]
                            and all(re.fullmatch("[a-f0-9]{64}", r[k]) for k in ("Machine", "Face", "Proof", "Code"))
                            and not ({"failed", "negative", "timeout"} & proof["statuses"].keys()),
                            "incomplete proof")
                    require(row["stages"] == ["generated", "checked"] and r["Files"] > 0 and r["Steps"] > 0
                            and all(r[k] == other["checker"][k] for k in
                                    ("Name", "Face", "Machine", "Code", "Calls", "Contract")),
                            "missing independent check")
                    if label == "initial":
                        require(r["Replayed"] == r["Steps"] and r["Hits"] == 0,
                                "first request did not check every inference")
                    else:
                        require(r["Replayed"] == 0 and r["Hits"] == r["Files"] and proof["hits"] == proof["count"]
                                and all(initial[k] == r[k] for k in initial if k not in ("Hits", "Replayed")),
                                "did not restore checked proof")
    runpy.run_path(str(ROOT / "hol/runbudget.py"))["check_pauses"](report["idle"], stages)


def main():
    parser = argparse.ArgumentParser(description="Compare unsuccessful edits and checked recovery on two local kits.")
    parser.add_argument("output", type=Path)
    parser.add_argument("--before", type=Path, required=True)
    parser.add_argument("--after", type=Path, required=True)
    parser.add_argument("--case", choices=CASES, action="append")
    parser.add_argument("--count", type=int, default=4)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--keep-work", action="store_true")
    args, idle = scratch["options"](parser)
    cases = args.case or list(CASES)
    require(1 <= args.count <= 64 and 1 <= args.jobs <= 32 and len(set(cases)) == len(cases), "invalid run")
    output = args.output.resolve()
    bins = dict(before=args.before.resolve(), after=args.after.resolve())
    result = dict(schema="pel-edit-rejections-2", passed=False, jobs=args.jobs, count=args.count,
                  host=platform.machine(), versions={k: identity(v) for k, v in bins.items()}, cases={})
    output.mkdir(parents=True)
    try:
        with scratch["workspace"](output, result, not args.keep_work) as work:
            for case in cases:
                result["cases"][case] = run(work, case, bins, args.count, args.jobs, idle)
        require(all(identity(v) == result["versions"][k] for k, v in bins.items()), "changed tools")
        result["passed"] = True
    finally:
        idle.record(result)
        (output / "result.json").write_text(json.dumps(result, indent=2, allow_nan=False) + "\n")


if __name__ == "__main__":
    main()
