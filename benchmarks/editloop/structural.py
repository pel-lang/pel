import argparse
from contextlib import ExitStack
import json
import os
from pathlib import Path
import platform
import runpy
import time


HERE = Path(__file__).resolve().parent
suite = runpy.run_path(str(HERE / "scale.py"))
caller, pairs, require, snap, src, scratch, sides = (
    suite[k] for k in ("caller", "pairs", "require", "snap", "src", "scratch", "sides"))
modes = {key: dict.fromkeys(("PEL_EDIT_IMAGE", "PEL_EDIT_LOADING", "PEL_EDIT_OPERANDS", "PEL_EDIT_CHAIN", "PEL_EDIT_STREAM"), value)
         for key, value in zip(sides, ("0", "1"))}
projects = {
    "checker": ("top", (
        ("get", "read", "if i >= h.len() {\n        return 0;\n    }\n    let x = h[i] % 4294967296;\n    return x as u32;",
         "if i < h.len() {\n        return (h[i] % 4294967296) as u32;\n    }\n    return 0;"),
        ("put", "write", "if i < h.len() {\n        h[i] = v as u64;\n    }",
         "if h.len() > 0 {\n        if i < h.len() { h[i] = v as u64; }\n    }"),
        ("closing", "branch", "if kind < 10 {\n        return 0;\n    }\n    if kind > 13 {",
         "if kind < 10 || kind > 13 {"),
        ("line_end", "loop", "let mut i: usize = p;", "if p == s.len() { return p; }\n    let mut i: usize = p;"),
        ("clean", "invariant", "invariant\n", "invariant\n            i <= s.len(),\n"),
        ("arg1", "call", "let kind = get(o, 10);\n    let n = get(o, 9);",
         "let n = get(o, 9);\n    let kind = get(o, 10);"),
        ("init_o", "store", "put(o, 13, 10);", "put(o, 13, 10);\n    put(o, 16, 0);"),
        ("tm_hash", "contract", "r < 65521", "r <= 65520"),
        ("top", "return", "return r;", "if r == 0 { return 1; }\n    return r;"),
        ("args", "loop-call", "if n >= MAXARG {",
         "if n >= 8 {\n            put(o, 9, NONE);\n            return 0;\n        }\n        if n >= MAXARG {"),
        ("args", "loop-guard", "if t <= s {", "if t == s || t < s {"),
        ("args", "entry", "if p > e {", "if p == e { return 0; }\n    if p > e {"),
    )),
    "hilbert": ("do_s", (
        ("do_s", "guard", "let x = nth(h, fl, a);", "if a == b { return tl; }\n    let x = nth(h, fl, a);"),
        ("do_s", "call", "let z = nth(h, fl, c);", "let z = nth(h, fl, a);"),
        ("do_s", "branch", "if v == 0 {", "if v == 0 || x == y {"),
    )),
    "regions": ("parts", (
        ("parts", "guard", "return drive(", "if input.len() == 0 { return 0; }\n    return drive("),
        ("parts", "slice", "heap[2048..heap.len()]", "heap[2048..8192]"),
    )),
    "heap_list": ("drive", (
        ("drive", "entry", "let head = build(", "if input.len() == 0 { return 0; }\n    let head = build("),
        ("drive", "branch", "if heap[0] < 3 {", "if heap[0] <= 2 {"),
        ("drive", "missing-lemma", "first_rev(input, (heap[0] - 1) / 2, L::Nil);", ""),
    )),
    "session": ("blockat", (
        ("blockat", "contract", "48 <= state.len()", "64 <= state.len()"),
        ("blockat", "arithmetic", "((ctr + k) % 4294967296)", "((k + ctr) % 4294967296)"),
    )),
}


def groups(name):
    items = {}
    for target, kind, old, new in projects[name][1]:
        require(kind not in items.setdefault(target, {}), "duplicate edit kind")
        items[target][kind] = old, new
    return items


def plan(source, changes):
    yield "initial", {}
    yield "warm", {}
    for kind, (old, new) in changes.items():
        key, text = source
        change = {key: caller["replace"](text.decode(), old, new).encode()}
        if kind == "missing-lemma":
            yield "invalid", change
            continue
        yield "edit-" + kind, change
        yield "repeat-" + kind, {}
    yield "restore", dict([source])


def files_for(name):
    case = projects[name][0]
    require(caller["PROJECTS"][case] == name, "wrong project")
    return caller["project"](case)[0]


def inputs(name, files):
    return dict(files=len(files), lines=sum(len(x.splitlines()) for x in files.values()),
                root=snap["identity"](snap["root"](files)), plan=pairs["digest"](projects[name]))


class Editor(caller["Editor"]):
    def __init__(self, stack, folder, tools, files, jobs, side, cache):
        self.files = files
        self.path = folder / "project"
        self.path.mkdir(parents=True)
        for key, data in files.items():
            (self.path / key).write_bytes(data)
        self.profile = folder / "timing.tsv"
        self.log = folder / "request.tsv"
        env = {k: v for k, v in os.environ.items() if not k.startswith("PEL_")}
        env.update(PEL_CACHE=str(cache), PEL_JOBS=str(jobs), PEL_FAST="1", PEL_NO_DIAGNOSE="1",
                   PEL_EDIT_PROFILE=str(self.profile), **modes[side])
        cmd = (tools / "pel", "edit", self.path, "--snapshot")
        self.session = stack.enter_context(caller["session"]["Session"](cmd, env, folder / "editor.log"))
        self.tree = self.prior = None
        self.pos = 0

    def step(self, target, label, changes, number):
        if label != "invalid":
            lane = super().step(target, label, changes, number)
            if "check" in lane:
                lane["prechecked"] = self.prior["checker"].get("Prechecked", 0)
            return lane
        spent = 0

        def prepare():
            nonlocal spent
            start = time.thread_time()
            self.tree, request = snap["request"](self.tree, target, changes)
            spent += time.thread_time() - start
            return request

        def confirm(events):
            nonlocal spent
            start = time.thread_time()
            report = events["rejected"]
            require(report["snapshot"] == snap["SCHEMA"] and report["applied"] is True
                    and report["inputs"] == snap["identity"](self.tree), "unbound rejection")
            require("postcondition does not follow" in report["error"], "different rejection reason")
            spent += time.thread_time() - start

        events, metrics = self.session.request(target, prepare=prepare, confirm=confirm)
        metrics["client_cpu_s"] = round(spent, 6)
        with self.profile.open("rb") as stream:
            stream.seek(self.pos)
            self.log.write_bytes(stream.read())
            self.pos = stream.tell()
        require(not (self.path / "build").exists(), "invalid edit changed the project")
        row = caller["session"]["check"](events, label, target)
        row.update(inputs=events["rejected"]["inputs"], process=metrics,
                   profile=caller["session"]["base"]["profile"](self.log, target))
        self.prior = None
        return pairs["readout"](row)


def run(work, index, name, tools, jobs, idle):
    files = files_for(name)
    rows, editors = {}, {}
    step = 0
    with ExitStack() as stack:
        for target, changes in groups(name).items():
            path = target + ".pel"
            records = rows[target] = {}
            for label, delta in plan((path, files[path]), changes):
                row = records[label] = {}
                for side in pairs["order"](index, step):
                    idle.before(f"{name}/{target}/{label}/{side}")
                    if step == 0:
                        editors[side] = Editor(stack, work / name / side, tools, files, jobs, side, work / "cache" / side)
                    row[side] = editors[side].step(target, label, delta, step + 1)
                a, b = (row[s] for s in sides)
                row["snapshot"] = a["inputs"]
                require(a["inputs"] == b["inputs"] and a.get("claims") == b.get("claims"),
                        "unequal snapshot, machine code or contract")
                print(name, target, label, *(round(row[s]["process"]["confirmed_s"] * 1000, 3) for s in sides),
                      flush=True)
                step += 1
    return dict(inputs=inputs(name, files), phases=rows, sessions={k: v.session.summary for k, v in editors.items()})


def totals(cases):
    rows = {f"{label}-{case}-{target}": row for case, data in cases.items()
            for target, steps in data["phases"].items() for label, row in steps.items()
            if label.startswith(("edit-", "repeat-"))}
    summary = pairs["summarize"](rows)
    for side in sides:
        changed = [r[side] for label, r in rows.items() if label.startswith("edit-")]
        summary["edit"][side]["prechecked"] = sum(r["prechecked"] for r in changed)
    return summary


def drivers():
    return caller["drivers"]() | {"scale": src["sha"](HERE / "scale.py"),
                                  "structural": src["sha"](Path(__file__))}


def validate(data, retained=False):
    cases = data["cases"]
    require(data["schema"] == "pel-edit-structure-2" and data["passed"] is True and cases and
            cases.keys() <= projects.keys() and data["drivers"] == drivers() and data["modes"] == modes and
            type(data["jobs"]) is int and 1 <= data["jobs"] <= 32 and
            data["tools"].keys() == {"pel", "pel-prover", "pel-check"} and
            all(pairs["fingerprint"](x) for x in data["tools"].values()), "wrong experiment inputs")
    if retained:
        require(tuple(cases) == tuple(projects) and data["jobs"] == 4 and data["idle"]["limit"] > 0 and
                0 < data["scratch"]["retained_bytes"] < data["scratch"]["distinct_bytes"], "incomplete comparison")
    stages = []
    for index, (name, sample) in enumerate(cases.items()):
        files = files_for(name)
        tree = snap["root"](files)
        require(sample["inputs"] == inputs(name, files) and tuple(sample["phases"]) == tuple(groups(name))
                and sample["sessions"].keys() == set(sides), "wrong source or targets")
        requests = {}
        for target, changes in groups(name).items():
            path = target + ".pel"
            steps = list(plan((path, files[path]), changes))
            rows = sample["phases"][target]
            require(list(rows) == [label for label, _ in steps], "wrong request order")
            unique = set()
            for label, delta in steps:
                row = rows[label]
                step = len(requests)
                requests["initial" if not step else str(step)] = row
                tree, _ = snap["request"](tree, target, delta)
                require(row.keys() == {"snapshot", *sides} and row["snapshot"] == snap["identity"](tree),
                        "wrong immutable snapshot")
                if label.startswith("edit-"):
                    require(row["snapshot"] != sample["inputs"]["root"] and row["snapshot"] not in unique,
                            "duplicate input")
                    unique.add(row["snapshot"])
                for side in pairs["order"](index, step):
                    stages.append(f"{name}/{target}/{label}/{side}")
                    lane = row[side]
                    stage = "prime-" + target if step and label == "initial" else label
                    pairs["validate_lane"](row | dict(evidence=lane.get("evidence")), stage, step, target, side, True)
                    if label in ("warm", "invalid") or label.startswith("repeat-"):
                        require("prechecked" not in lane, "early work on an unchecked response")
                        continue
                    count = lane["prechecked"]
                    require(type(count) is int and 0 <= count <= lane["check"]["Replayed"]
                            and (not count or (side == "after" and step and data["jobs"] > 1)),
                            "wrong count of inferences checked during proof generation")
                    require(lane["claims"] == row["before"]["claims"] and
                            all(pairs["fingerprint"](lane["evidence"][k]) for k in ("graph", "proof", "face", "machine"))
                            and lane["claims"]["size"] > 0 and
                            set(lane["claims"]["axioms"]) <= {"eta", "infinity", "select"},
                            "wrong claims or proof digests")
                    if label == "restore":
                        first = rows["initial"][side]
                        require(lane["inputs"] == first["inputs"] and lane["claims"] == first["claims"]
                                and lane["evidence"] == first["evidence"], "different restored evidence")
        for side in sides:
            info = sample["sessions"][side]
            caller["session"]["cpu_account"]({k: row[side] for k, row in requests.items()}, info)
            require(info["status"] == 0 and info["peak_mib"] >= max(r[side]["process"]["peak_mib"]
                    for r in requests.values()), "inconsistent process accounting")
    require(data["summary"] == totals(cases), "wrong latency or work distribution")
    if retained:
        require(data["summary"]["edit"]["after"]["prechecked"] > 0, "no overlapping verification")
    if "idle" in data:
        runpy.run_path(str(src["ROOT"] / "hol/runbudget.py"))["check_pauses"](data["idle"], stages)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("--bin", type=Path, required=True)
    parser.add_argument("--project", action="append", choices=projects)
    parser.add_argument("--jobs", type=int, default=4)
    args, idle = scratch["options"](parser)
    selected = args.project or projects
    require(1 <= args.jobs <= 32 and len(selected) == len(set(selected)), "bad arguments")
    tools = args.bin.resolve()
    out = args.output.resolve()
    out.mkdir(parents=True)
    data = dict(schema="pel-edit-structure-2", passed=False, tools=src["identity"](tools), drivers=drivers(),
                cpu=platform.machine(), os=platform.platform(), python=platform.python_version(),
                modes=modes, jobs=args.jobs, cases={})
    try:
        with scratch["workspace"](out, data, True) as work:
            for index, name in enumerate(selected):
                data["cases"][name] = run(work, index, name, tools, args.jobs, idle)
        require(data["tools"] == src["identity"](tools), "tools changed")
        data["summary"] = totals(data["cases"])
        idle.record(data)
        validate(data | dict(passed=True))
        data["passed"] = True
    finally:
        idle.record(data)
        (out / "result.json").write_text(json.dumps(data, allow_nan=False, separators=(",", ":")) + "\n")


if __name__ == "__main__":
    main()
