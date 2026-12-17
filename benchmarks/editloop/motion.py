import argparse
from contextlib import ExitStack
import json
import os
from pathlib import Path
import platform
import runpy


HERE = Path(__file__).resolve()
suite = runpy.run_path(str(HERE.with_name("defaults.py")))["suite"]
SCHEMA = "pel-edit-motion-1"
MODES = ("0", "1", "2", "3", "4")
structural, caller, pairs, require, snap = suite.structural, suite.caller, suite.pairs, suite.require, suite.snap
src, scratch, sides, projects = suite.src, suite.scratch, suite.sides, suite.projects
inputs, plan, check_proof, binding = suite.inputs, suite.plan, suite.check_proof, suite.binding


def drivers():
    return suite.drivers() | dict(motion=src["sha"](HERE))


def equivalent(a, b):
    if not a or not b:
        return a is None and b is None
    same = all(a[k] == b[k] for k in ("contract", "stack", "calls", "axioms"))
    return same and ((a["code"] == b["code"] and a["size"] == b["size"]) if a["instructions"] == b["instructions"]
                     else a["code"] != b["code"])


class Editor(suite.structural["Editor"]):
    def __init__(self, stack, folder, tools, files, jobs, mode, cache):
        self.files = files
        self.path = folder / "project"
        self.path.mkdir(parents=True)
        for key, data in files.items():
            (self.path / key).write_bytes(data)
        self.profile = folder / "timing.tsv"
        self.log = folder / "request.tsv"
        env = {k: v for k, v in os.environ.items() if not k.startswith("PEL_")}
        env.update(PEL_REUSE_REGS=mode, PEL_CACHE=str(cache), PEL_JOBS=str(jobs), PEL_EDIT_PROFILE=str(self.profile))
        cmd = (tools / "pel", "edit", self.path, "--snapshot")
        session = suite.caller["session"]["Session"]
        self.session = stack.enter_context(session(cmd, env, folder / "editor.log"))
        self.tree = self.prior = None
        self.pos = 0


def measure(root, index, name, tools, settings, jobs, idle):
    files = structural["files_for"](name)
    rows, editors = {}, {}
    with ExitStack() as stack:
        for step, (target, label, delta) in enumerate(plan(name, files)):
            row = rows[target + "/" + label] = {}
            for side in pairs["order"](index, step):
                idle.before(f"{name}/{target}/{label}/{side}")
                if step == 0:
                    editors[side] = Editor(stack, root / name / side, tools, files,
                                                         jobs, settings[side], root / "cache" / side)
                row[side] = editors[side].step(target, label, delta, step + 1)
            row["snapshot"] = row["before"]["inputs"]
            require(row["snapshot"] == row["after"]["inputs"]
                    and equivalent(row["before"].get("claims"), row["after"].get("claims")),
                    "different source versions or obligations")
            print(name, target, label, *(round(row[s]["process"]["confirmed_s"] * 1000, 3) for s in sides),
                  flush=True)
    return dict(inputs=inputs(name, files), rows=rows, sessions={k: e.session.summary for k, e in editors.items()})


def totals(cases):
    summary = suite.totals(cases)
    for name, case in cases.items():
        edits = [row for key, row in case["rows"].items() if "/edit-" in key]
        changed = sum(row["before"]["claims"]["code"] != row["after"]["claims"]["code"] for row in edits)
        for side in sides:
            group = summary["projects"][name]["edit"][side]
            group["changed"] = changed
            group["bytes"] = sum(row[side]["claims"]["size"] for row in edits)
            group["steps"] = sum(row[side]["evidence"]["steps"] for row in edits)
    return summary


def validate(data, retained=False):
    cases = data["cases"]
    settings, tools = data["settings"], data["tools"]
    require(data["schema"] == SCHEMA and data["passed"] is True and data["drivers"] == drivers()
            and settings.keys() == set(sides) and len(set(settings.values())) == 2
            and set(settings.values()) <= set(MODES) and type(data["jobs"]) is int and 1 <= data["jobs"] <= 32
            and cases and cases.keys() <= projects.keys(), "wrong mode comparison")
    require(tools.keys() == {"pel", "pel-prover", "pel-check"} and all(map(pairs["fingerprint"], tools.values())),
            "missing compiler, prover or checker")
    if retained:
        require(tuple(cases) == tuple(projects) and data["jobs"] == 4 and data["idle"]["limit"] > 0
                and 0 < data["scratch"]["retained_bytes"] < data["scratch"]["distinct_bytes"], "incomplete comparison")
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
                require(equivalent(claims, row["before"]["claims"]), "different contract, stack, callees or axioms")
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
    parser.add_argument("--bin", required=True, type=Path)
    parser.add_argument("--before", default="0", choices=MODES)
    parser.add_argument("--after", default="2", choices=MODES)
    parser.add_argument("--project", action="append", choices=projects)
    parser.add_argument("--jobs", type=int, default=4)
    args, idle = scratch["options"](parser)
    selected = args.project or projects
    require(1 <= args.jobs <= 32 and len(selected) == len(set(selected)), "bad arguments")
    require(args.before != args.after, "use distinct register modes")
    settings = {side: getattr(args, side) for side in sides}
    tools = args.bin.resolve()

    def identity():
        return src["identity"](tools)

    out = args.output.resolve()
    out.mkdir(parents=True)
    data = dict(schema=SCHEMA, passed=False, settings=settings, jobs=args.jobs, drivers=drivers(), tools=identity(),
                cpu=platform.machine(), os=platform.platform(), python=platform.python_version(), cases={})
    try:
        with scratch["workspace"](out, data, True) as work:
            for index, name in enumerate(selected):
                data["cases"][name] = measure(work, index, name, tools, settings, args.jobs, idle)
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
