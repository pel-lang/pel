import argparse
from contextlib import ExitStack
import json
from pathlib import Path
import platform
import runpy


HERE = Path(__file__).resolve().parent
caller = runpy.run_path(str(HERE / "callers.py"))
pairs, src, require, snap, scratch, sides, replace = (caller[k] for k in
    ("pairs", "src", "require", "snap", "scratch", "sides", "replace"))
KINDS = {"get": "read", "closing": "branch", "line_end": "loop", "tm_hash": "contract", "clean": "invariant",
         "arg1": "call", "init_o": "store", "args": "loop-call"}


def change(target, text, k):
    if target == "get":
        text = replace(text, "i >= h.len() ==> r == 0", f"i >= h.len() ==> r == {k}")
        return replace(text, "return 0;", f"return {k};")
    if target == "closing":
        require(text.count("13") == 3, "changed keyword classifier")
        return text.replace("13", str(13 + k))
    if target == "line_end":
        require(text.count("10") == 4, "changed delimiter search")
        return text.replace("10", str(10 + k))
    if target == "tm_hash":
        return replace(text, "r < 65521", f"r < {65521+k}")
    if target == "clean":
        return replace(text, "invariant\n", f"invariant\n            {k} <= p ==> {k} <= i,\n")
    if target == "arg1":
        return replace(text, "let n = get(o, 9);", f"let n = get(o, {10+k});")
    if target == "init_o":
        return replace(text, "put(o, 13, 10);", f"put(o, 13, {10+k});")
    if target == "args":
        return replace(text, "if n >= MAXARG {", f"if n >= {k} {{\n            put(o, 9, NONE);\n            return 0;\n        }}\n        if n >= MAXARG {{")
    raise ValueError(target)


def drivers():
    return caller["drivers"]() | {"varied": src["sha"](Path(__file__))}


def plan(files, name, count):
    key = name + ".pel"
    source = files[key]
    yield "initial", {}
    yield "warm", {}
    for i in range(count):
        yield f"edit-{i}", {key: change(name, source.decode(), i + 1).encode()}
        yield f"repeat-{i}", {}
    yield "restore", {key: source}


def totals(cases):
    selected = {f"{label}-{name}": row for name, case in cases.items() for label, row in case["phases"].items()
                if label.startswith(("edit-", "repeat-"))}
    return pairs["summarize"](selected)


def cpu_inputs(cases, side):
    rows = (row[side] for case in cases.values() for row in case["phases"].values())
    return {"initial" if i == 0 else str(i): row for i, row in enumerate(rows)}


def run(work, data, files, names, tools, idle):
    sessions, cases = {}, data["cases"]
    seq = 0
    with ExitStack() as stack:
        for ix, name in enumerate(names):
            rows = {}
            for i, (label, changes) in enumerate(plan(files, name, data["count"])):
                row = rows[label] = {}
                seq += 1
                for side in pairs["order"](ix, i):
                    idle.before(f"{name}/{label}/{side}")
                    if not ix and not i:
                        sessions[side] = caller["Editor"](stack, work / side, tools[side], files, data["jobs"], None)
                    row[side] = sessions[side].step(name, label, changes, seq)
                a, b = (row[k] for k in sides)
                require(a["inputs"] == b["inputs"] and a.get("claims") == b.get("claims"), "different code or inputs")
                row["snapshot"] = a["inputs"]
                print(name, label, *(round(row[k]["process"]["confirmed_s"] * 1000, 3) for k in sides), flush=True)
            cases[name] = dict(kind=KINDS[name], phases=rows, summary=pairs["summarize"](rows))
    data["sessions"] = {k: v.session.summary for k, v in sessions.items()}
    data["summary"] = totals(cases)


def source(files):
    return dict(project="checker", files=len(files), lines=sum(len(t.splitlines()) for t in files.values()),
                snapshot=snap["identity"](snap["root"](files)))


def evidence_for(data, name, label, first):
    valid = pairs["fingerprint"]
    claims, ev = data["claims"], data["evidence"]
    require(all(valid(claims[k]) for k in ("code", "contract", "instructions")) and
            isinstance(claims["calls"], list) and set(claims["axioms"]) <= {"eta", "infinity", "select"} and
            type(claims["stack"]) is type(claims["size"]) is int and claims["size"] > 0 and claims["stack"] >= 0 and
            all(valid(ev[k]) for k in ("proof", "graph", "face", "machine", "inferences")) and
            ev["files"] > 0 and ev["steps"] > 0, "missing machine or proof evidence")
    times = data["seconds"]
    require(all(k in times for k in ("front", "code", "bodies", "checked")) and
            all(pairs["number"](v) for v in times.values()), "missing stage times")
    if label == "restore":
        require(ev == first["evidence"] and claims == first["claims"], "failed to restore original evidence")
    if not label.startswith("edit-"):
        return None
    code = name not in {"tm_hash", "clean"}
    face = name in {"tm_hash", "closing", "line_end", "get"}
    machine = name != "tm_hash"
    before = first["evidence"]
    require((claims["code"] != first["claims"]["code"]) == code and
            (claims["instructions"] != first["claims"]["instructions"]) == code and
            (ev["machine"] != before["machine"]) == machine and (ev["face"] != before["face"]) == face and
            ev["proof"] != before["proof"] and ev["graph"] != before["graph"], "incorrect invalidation")
    expected = {name + "_body"}
    if machine:
        expected.add(name + "_code")
    if face:
        expected.add(name + "_face")
    require(len(set(data["searched"])) == len(data["searched"]) and set(data["searched"]) == expected,
            "unexpected proof search")
    return claims["code"] if code else ev["face" if face else "machine"]

def validate(data, retained=False):
    cases = data["cases"]
    count, jobs = data["count"], data["jobs"]
    files, _ = caller["project"]("top")
    require(data["schema"] == "pel-edit-varied-1" and data["passed"] is True and
            type(count) is int and 1 <= count <= 48 and type(jobs) is int and 1 <= jobs <= 32 and
            cases and cases.keys() <= KINDS.keys() and data["source"] == source(files) and
            data["drivers"] == drivers() and set(data["tools"]) == set(data["sessions"]) == set(sides),
            "invalid edit experiment")
    for lane in data["tools"].values():
        require(set(lane) == {"pel", "pel-prover", "pel-check"} and all(pairs["fingerprint"](v) for v in lane.values()),
                "bad tool identity")
    if retained:
        require(list(cases) == list(KINDS) and count >= 20 and jobs == 4 and data["idle"]["limit"] > 0 and
                data["tools"]["before"] != data["tools"]["after"] and
                0 < data["scratch"]["retained_bytes"] < data["scratch"]["distinct_bytes"], "incomplete comparison")
    tree = snap["root"](files)
    seq, stages = 0, []
    for ix, (name, sample) in enumerate(cases.items()):
        phases = sample["phases"]
        expected = list(plan(files, name, count))
        require(sample["kind"] == KINDS[name] and list(phases) == [k for k, _ in expected], "bad change sequence")
        versions = {side: set() for side in sides}
        for i, (label, changes) in enumerate(expected):
            tree, _ = snap["request"](tree, name, changes)
            row = phases[label]
            require(set(row) == {"before", "after", "snapshot"} and row["snapshot"] == snap["identity"](tree),
                    "wrong source snapshot")
            for side in pairs["order"](ix, i):
                stages.append(f"{name}/{label}/{side}")
                lane = row[side]
                stage = "prime-function" if label == "initial" and ix else label
                pairs["validate_lane"](row | dict(evidence=lane.get("evidence")), stage, seq, name, side, True)
                if label == "warm" or label.startswith("repeat-"):
                    continue
                require(lane["claims"] == row["after"]["claims"], "different code, calls, axioms or contract")
                value = evidence_for(lane, name, label, phases["initial"][side])
                if value is not None:
                    versions[side].add(value)
            seq += 1
        require(all(len(v) == count for v in versions.values()), "duplicate version")
        require(sample["summary"] == pairs["summarize"](phases), "incorrect case times or cache totals")
    for side in sides:
        records = cpu_inputs(cases, side)
        info = data["sessions"][side]
        caller["session"]["cpu_account"](records, info)
        require(info["status"] == 0 and info["peak_mib"] >= max(r["process"]["peak_mib"] for r in records.values()),
                "inconsistent session")
    require(data["summary"] == totals(cases), "incorrect overall summary")
    if "idle" in data:
        runpy.run_path(str(src["ROOT"] / "hol/runbudget.py"))["check_pauses"](data["idle"], stages)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    for side in sides:
        parser.add_argument("--" + side, type=Path, required=True)
    parser.add_argument("--case", action="append", choices=KINDS)
    parser.add_argument("--count", type=int, default=20)
    parser.add_argument("--jobs", type=int, default=4)
    args, idle = scratch["options"](parser)
    cases = args.case or list(KINDS)
    require(1 <= args.count <= 48 and 1 <= args.jobs <= 32 and len(cases) == len(set(cases)), "bad arguments")
    tools = {side: getattr(args, side).resolve() for side in sides}
    files, _ = caller["project"]("top")
    out = args.output.resolve()
    out.mkdir(parents=True)
    data = dict(schema="pel-edit-varied-1", passed=False, source=source(files), cases={},
                tools={k: src["identity"](v) for k, v in tools.items()}, drivers=drivers(),
                cpu=platform.machine(), os=platform.platform(), python=platform.python_version(),
                jobs=args.jobs, count=args.count)
    try:
        with scratch["workspace"](out, data, True) as work:
            run(work, data, files, cases, tools, idle)
        require(data["tools"] == {k: src["identity"](v) for k, v in tools.items()}, "changed tools")
        idle.record(data)
        validate(data | dict(passed=True))
        data["passed"] = True
    finally:
        idle.record(data)
        (out / "result.json").write_text(json.dumps(data, allow_nan=False, separators=(",", ":")) + "\n")


if __name__ == "__main__":
    main()
