import argparse
from contextlib import ExitStack
import json
from pathlib import Path
import platform
import runpy


HERE = Path(__file__).resolve().parent
structural = runpy.run_path(str(HERE / "structural.py"))
varied = runpy.run_path(str(HERE / "varied.py"))
caller, pairs, require, snap, src, scratch, sides, projects = (
    structural[k] for k in ("caller", "pairs", "require", "snap", "src", "scratch", "sides", "projects"))
SETTINGS = dict(structural["modes"]["after"], PEL_EDIT_IMPORTS="1")
structural["modes"]["mixed"] = SETTINGS
SCHEMA = "pel-edit-mixed-1"


def drivers():
    return structural["drivers"]() | varied["drivers"]() | {"mixed": src["sha"](Path(__file__))}


def plan(name, files):
    targets = structural["groups"](name)
    if name == "checker":
        for key in varied["KINDS"]:
            targets.setdefault(key, {})
    for key, project in caller["PROJECTS"].items():
        if project == name:
            targets.setdefault(key, {})
    for target, changes in targets.items():
        file = target + ".pel"
        original = files[file]
        yield target, "initial", {}
        yield target, "warm", {}
        for label, delta in structural["plan"]((file, original), changes):
            if label not in ("initial", "warm", "restore"):
                yield target, label, delta
        if name == "checker" and target in varied["KINDS"]:
            for i in (3, 5):
                label = "value-" + varied["KINDS"][target] + "-" + str(i)
                edit = varied["change"](target, original.decode(), i)
                yield target, "edit-" + label, {file: edit.encode()}
                yield target, "repeat-" + label, {}
        if caller["PROJECTS"].get(target) == name:
            for i in (23, 29):
                label = "caller-" + str(i)
                edit = caller["changed"](target, original.decode(), i)
                yield target, "edit-" + label, {file: edit.encode()}
                yield target, "repeat-" + label, {}
        yield target, "restore", {file: original}


def inputs(name, files):
    edits = [(t, key, {path: pairs["digest"](blob.decode()) for path, blob in delta.items()})
             for t, key, delta in plan(name, files)]
    return structural["inputs"](name, files) | dict(plan=pairs["digest"](edits))


def measure(root, index, name, tools, jobs, idle):
    files = structural["files_for"](name)
    rows, editors = {}, {}
    with ExitStack() as stack:
        for step, (target, label, delta) in enumerate(plan(name, files)):
            row = rows[target + "/" + label] = {}
            for side in pairs["order"](index, step):
                idle.before(f"{name}/{target}/{label}/{side}")
                if step == 0:
                    editors[side] = structural["Editor"](stack, root / name / side, tools[side], files,
                                                         jobs, "mixed", root / "cache" / side)
                row[side] = editors[side].step(target, label, delta, step + 1)
            row["snapshot"] = row["before"]["inputs"]
            require(row["snapshot"] == row["after"]["inputs"]
                    and row["before"].get("claims") == row["after"].get("claims"),
                    "different source versions, code or claims")
            print(name, target, label, *(round(row[s]["process"]["confirmed_s"] * 1000, 3) for s in sides),
                  flush=True)
    return dict(inputs=inputs(name, files), rows=rows, sessions={k: e.session.summary for k, e in editors.items()})


def category(label):
    return next((prefix for prefix in ("caller", "value") if label.startswith(prefix + "-")), "structural")


def summarize(rows):
    summary = pairs["summarize"](rows)
    for side in sides:
        selected = [r[side] for label, r in rows.items() if label.startswith("edit-")]
        times = [r["process"]["confirmed_s"] for r in selected]
        summary["edit"][side].update(prechecked=sum(r["prechecked"] for r in selected),
                                     within_ms={str(t): sum(x <= t / 1000 for x in times) for t in (100, 250, 500)})
        summary["repeat"][side]["within_ms"] = {
            "20": sum(r[side]["process"]["confirmed_s"] <= .020 for k, r in rows.items() if k.startswith("repeat-"))}
    return summary


def phase_summary(rows):
    result = {}
    for side in sides:
        lanes = [row[side] for row in rows]
        summary = result[side] = {k: pairs["distribution"]([lane["process"][k] for lane in lanes])
                                  for k in pairs["METRICS"]}
        summary["proof"] = {k: sum(lane.get(k, 0) for lane in lanes) for k in ("proofs", "hits")}
        summary["checker"] = {k: sum(lane.get("check", {}).get(k, 0) for lane in lanes) for k in pairs["WORK"]}
        summary["prechecked"] = sum(lane.get("prechecked", 0) for lane in lanes)
        summary["vocabulary_proofs"] = sum(key.startswith("vocab_") for lane in lanes for key in lane.get("searched", ()))
    return result


def totals(cases):
    all_rows, by_kind, by_project, phases = {}, {}, {}, {}
    for name, case in cases.items():
        selected = by_project[name] = {}
        previous = None
        for index, (path, row) in enumerate(case["rows"].items()):
            target, label = path.split("/", 1)
            if label.startswith(("edit-", "repeat-")):
                k = label + "-" + name + "-" + target
                group = category(label.split("-", 1)[1])
                require(k not in all_rows, "duplicate sample")
                all_rows[k] = selected[k] = by_kind.setdefault(group, {})[k] = row
            else:
                stage = ("switch" if index else "entry") if label == "initial" else label
                phases.setdefault(stage, []).append(row)
            if previous == "invalid":
                require(label.startswith("edit-"), "missing edit following a failed proof")
                phases.setdefault("recovery", []).append(row)
            previous = label
    return dict(total=summarize(all_rows), categories={k: summarize(v) for k, v in by_kind.items()},
                projects={k: summarize(v) for k, v in by_project.items()},
                phases={k: phase_summary(v) for k, v in phases.items()})


def binding(data):
    return pairs["digest"]({k: data[k] for k in ("schema", "settings", "drivers", "tools", "jobs", "cases")})


def check_proof(lane, baseline, label):
    claim, proof = lane["claims"], lane["evidence"]
    require(set(claim) == {"code", "contract", "instructions", "size", "stack", "calls", "axioms"}
            and all(pairs["fingerprint"](claim[k]) for k in ("code", "contract", "instructions"))
            and type(claim["size"]) is int and claim["size"] > 0 and claim["size"] % 4 == 0
            and type(claim["stack"]) is int and claim["stack"] >= 0 and claim["stack"] % 16 == 0
            and isinstance(claim["calls"], list) and all(isinstance(c, str) and c for c in claim["calls"])
            and isinstance(claim["axioms"], list) and set(claim["axioms"]) <= {"eta", "infinity", "select"}
            and len(claim["axioms"]) == len(set(claim["axioms"])), "wrong function, contract or axioms")
    require(set(proof) == {"graph", "proof", "face", "machine", "inferences", "files", "steps"}
            and all(pairs["fingerprint"](proof[k]) for k in ("graph", "proof", "face", "machine", "inferences"))
            and all(type(proof[k]) is int and proof[k] > 0 for k in ("files", "steps"))
            and all(pairs["number"](n) for n in lane["seconds"].values()), "incomplete independent evidence")
    if label.startswith("edit-"):
        kind = label.removeprefix("edit-").removeprefix("value-").split("-")[0]
        unchanged = kind in ("invariant", "contract")
        original = baseline["claims"]
        require(all((claim[k] == original[k]) == unchanged for k in ("code", "instructions"))
                and proof["graph"] != baseline["evidence"]["graph"]
                and proof["proof"] != baseline["evidence"]["proof"], "wrong edit effect")
        if unchanged:
            require(claim == original and (kind == "invariant" or proof["machine"] == baseline["evidence"]["machine"])
                    and (proof["face"] == baseline["evidence"]["face"]) == (kind == "invariant"),
                    "wrong contract or invariant invalidation")


def validate(data, retained=False):
    cases = data["cases"]
    require(data["schema"] == SCHEMA and data["passed"] is True and data["drivers"] == drivers()
            and data["settings"] == SETTINGS and type(data["jobs"]) is int and 1 <= data["jobs"] <= 32
            and cases and cases.keys() <= projects.keys() and data["tools"].keys() == set(sides),
            "wrong mixed edit configuration")
    for tools in data["tools"].values():
        require(tools.keys() == {"pel", "pel-prover", "pel-check"} and all(map(pairs["fingerprint"], tools.values())),
                "missing compiler, prover or checker")
    if retained:
        require(tuple(cases) == tuple(projects) and data["jobs"] == 4 and data["idle"]["limit"] > 0 and
                data["tools"]["before"] != data["tools"]["after"] and
                0 < data["scratch"]["retained_bytes"] < data["scratch"]["distinct_bytes"], "incomplete comparison")
    stages = []
    for index, (name, case) in enumerate(cases.items()):
        files = structural["files_for"](name)
        tree = snap["root"](files)
        sequence = list(plan(name, files))
        require(case["inputs"] == inputs(name, files) and list(case["rows"]) == [t + "/" + l for t, l, _ in sequence]
                and case["sessions"].keys() == set(sides), "wrong input, target or request sequence")
        seen = {case["inputs"]["root"]}
        for step, (target, label, delta) in enumerate(sequence):
            row = case["rows"][target + "/" + label]
            tree, _ = snap["request"](tree, target, delta)
            require(row.keys() == {"snapshot", *sides} and row["snapshot"] == snap["identity"](tree),
                    "wrong source snapshot")
            if label.startswith("edit-"):
                require(row["snapshot"] not in seen, "edit duplicates a previous request")
                seen.add(row["snapshot"])
            stage = "prime-" + target if step and label == "initial" else label
            for side in pairs["order"](index, step):
                stages.append(f"{name}/{target}/{label}/{side}")
                lane = row[side]
                pairs["validate_lane"](row | dict(evidence=lane.get("evidence")), stage, step, target, side, True)
                if label == "warm" or label.startswith("repeat-"):
                    require(type(lane["reused_from"]) is int, "missing revision")
                if label in ("warm", "invalid") or label.startswith("repeat-"):
                    require("prechecked" not in lane and "claims" not in lane and "evidence" not in lane,
                            "extra work attributed to rejection or repetition")
                    continue
                claims, proof = lane["claims"], lane["evidence"]
                require(claims == row["before"]["claims"], "different code or claims")
                check_proof(lane, case["rows"][target + "/initial"][side], label)
                count = lane["prechecked"]
                require(type(count) is int and 0 <= count <= lane["check"]["Replayed"]
                        and (not count or (step and data["jobs"] > 1)), "invalid overlap")
                if label == "restore":
                    initial = case["rows"][target + "/initial"][side]
                    require(lane["inputs"] == initial["inputs"] and claims == initial["claims"]
                            and proof == initial["evidence"], "different proof after restore")
        for side in sides:
            info = case["sessions"][side]
            requests = {str(i) if i else "initial": row[side] for i, row in enumerate(case["rows"].values())}
            caller["session"]["cpu_account"](requests, info)
            require(info["status"] == 0 and
                    info["peak_mib"] >= max(r["process"]["peak_mib"] for r in requests.values()), "bad peak or status")
    require(data["binding"] == binding(data), "different tools, requests or evidence")
    require(data["summary"] == totals(cases), "different mixed latency or work distribution")
    if "idle" in data:
        runpy.run_path(str(src["ROOT"] / "hol/runbudget.py"))["check_pauses"](data["idle"], stages)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("--before", required=True, type=Path)
    parser.add_argument("--after", required=True, type=Path)
    parser.add_argument("--project", action="append", choices=projects)
    parser.add_argument("--jobs", type=int, default=4)
    args, idle = scratch["options"](parser)
    selected = args.project or projects
    require(1 <= args.jobs <= 32 and len(selected) == len(set(selected)), "bad arguments")
    tools = {side: getattr(args, side).resolve() for side in sides}

    def identity():
        return {key: src["identity"](path) for key, path in tools.items()}

    out = args.output.resolve()
    out.mkdir(parents=True)
    data = dict(schema=SCHEMA, passed=False, settings=SETTINGS, jobs=args.jobs, drivers=drivers(), tools=identity(),
                cpu=platform.machine(), os=platform.platform(), python=platform.python_version(), cases={})
    try:
        with scratch["workspace"](out, data, True) as work:
            for index, name in enumerate(selected):
                data["cases"][name] = measure(work, index, name, tools, args.jobs, idle)
        require(data["tools"] == identity(), "tools changed")
        data["binding"] = binding(data)
        data["summary"] = totals(data["cases"])
        idle.record(data)
        validate(data | dict(passed=True))
        data["passed"] = True
    finally:
        idle.record(data)
        (out / "result.json").write_text(json.dumps(data, allow_nan=False, separators=(",", ":")) + "\n")


if __name__ == "__main__":
    main()
