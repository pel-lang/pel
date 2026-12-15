import argparse
from contextlib import ExitStack
import json
import os
from pathlib import Path
import platform
import runpy
import time


HERE = Path(__file__).resolve().parent
pairs = runpy.run_path(str(HERE / "pairs.py"))
src, require, snap, scratch, digest, sides = (pairs[k] for k in ("src", "require", "snap", "scratch", "digest", "SIDES"))
session, fixture = src["session"], src["fixture"]
PROJECTS = {"top": "checker", "main": "checker", "do_s": "hilbert", "parts": "regions",
            "drive": "heap_list", "blockat": "session"}
CONTROL = dict.fromkeys(PROJECTS, "transitive") | {
    "tree-7": "transitive", "shared-31": "transitive", "shared-1025": "interfaces", "shared-16383": "interfaces",
}


def drivers():
    return pairs["drivers"]() | {"callers": src["sha"](Path(__file__))}


def project(case):
    if case in PROJECTS:
        root = src["ROOT"] / "examples" / PROJECTS[case]
        return {p.name: p.read_bytes() for p in sorted(root.iterdir())
                if p.suffix in {".pel", ".peli"} or p.name == "pel.toml"}, case
    return fixture["sources"](case)[0], "main"


def replace(text, old, new):
    require(text.count(old) == 1 and old != new, "ambiguous or ineffective function edit")
    return text.replace(old, new)


def changed(case, text, n):
    if case == "top":
        return replace(text, "return r;", f"let w = (r as usize) + {n};\n    return (w - {n}) as u32;")
    if case == "main":
        return replace(text, "return tell(out, heap, ok);",
                       f"let n = tell(out, heap, ok);\n    if n == {n} {{ return {n}; }}\n    return n;")
    if case in ("do_s", "drive"):
        v = "r" if case == "do_s" else "w"
        return replace(text, f"return {v};", f"if {v} == {n} {{ return {n}; }}\n    return {v};")
    if case == "parts":
        text = replace(text, "return drive(", "let x = drive(")
        return replace(text, "1024..2048]);", f"1024..2048]);\n    if x == {n} {{ return {n}; }}\n    return x;")
    if case == "blockat":
        return replace(text, "let ctr = le32(state, 44) as usize;",
                       f"let shifted = (le32(state, 44) as usize) + {n};\n    let ctr = shifted - {n};")
    return replace(text, "return node_2(total, 0);", f"let t = node_2(total, 0);\n    return (t + {n}) - {n};")


def plan(case, files, target, count):
    key = target + ".pel"
    original = files[key]
    yield "initial", {}
    yield "warm", {}
    for i in range(count):
        yield f"edit-{i}", {key: changed(case, original.decode(), i + 1).encode()}
        yield f"repeat-{i}", {}
    yield "restore", {key: original}


def claims(row):
    report = row["checker"]
    return dict(code=report["Code"], contract=digest(report["Contract"]), calls=report["Calls"],
                size=report["Bytes"], stack=report["LocalStack"], axioms=report["Axioms"],
                instructions=row["local"]["instructions"])


def identities(row):
    report = row["checker"]
    return dict(files=report["Files"], steps=report["Steps"], graph=report["Evidence"], proof=report["Proof"],
                face=report["Face"], machine=report["Machine"], inferences=digest(row["local"]["inferences"]))


class Editor:
    def __init__(self, stack, folder, tools, files, jobs, control):
        path = folder / "project"
        path.mkdir(parents=True)
        for key, data in files.items():
            (path / key).write_bytes(data)
        self.profile = folder / "timing.tsv"
        self.log = folder / "request.tsv"
        env = {k: v for k, v in os.environ.items() if not k.startswith("PEL_")}
        env.update(PEL_CACHE=str(folder / "cache"), PEL_JOBS=str(jobs), PEL_FAST="1", PEL_NO_DIAGNOSE="1",
                   PEL_EDIT_PROFILE=str(self.profile))
        if control:
            env["PEL_EDIT_SCOPE"] = control
        cmd = (tools / "pel", "edit", path, "--snapshot")
        self.session = stack.enter_context(session["Session"](cmd, env, folder / "editor.log"))
        self.tree = self.prior = None
        self.pos = 0
        self.files = files
        self.path = path

    def step(self, target, label, changes, number):
        cpu = 0

        def prepare():
            nonlocal cpu
            start = time.thread_time()
            if self.tree is None:
                self.tree = snap["root"](self.files)
            self.tree, command = snap["request"](self.tree, target, changes)
            cpu = time.thread_time() - start
            return command

        def confirm(events):
            nonlocal cpu
            start = time.thread_time()
            require(all(e.get("snapshot") == snap["SCHEMA"] and e.get("applied") is True and
                        e["inputs"] == snap["identity"](self.tree) for e in events.values()), "unbound snapshot")
            cpu += time.thread_time() - start

        events, metrics = self.session.request(target, prepare=prepare, confirm=confirm)
        metrics["client_cpu_s"] = round(cpu, 6)
        with self.profile.open("rb") as stream:
            stream.seek(self.pos)
            part = stream.read()
            self.pos = stream.tell()
        require(not (self.path / "build").exists(), "editing changed project artifacts")
        require(b"\nprover\t" not in part, "unexpected prover profiling")
        if label == "warm" or label.startswith("repeat-"):
            done = events["checked"]
            require(list(events) == ["checked"] and done["reused_from"] == number - 1 and
                    all(done[k] == self.prior[k] for k in ("checker", "inputs", "calls")) and
                    b"\nrun\t" not in part, "incorrect repeat")
            return dict(stages=["checked"], inputs=done["inputs"], reused_from=number - 1, process=metrics)
        self.log.write_bytes(part)
        row = session["check"](events, label, target)
        self.prior = row
        row.update(process=metrics, profile=session["base"]["profile"](self.log, target))
        data = pairs["readout"](row)
        data.update(claims=claims(row), evidence=identities(row))
        return data


def run_case(folder, case, index, tools, jobs, count, idle):
    files, target = project(case)
    rows, editors = {}, {}
    with ExitStack() as stack:
        for i, (label, changes) in enumerate(plan(case, files, target, count)):
            row = rows[label] = {}
            for side in pairs["order"](index, i):
                idle.before(f"{case}/{label}/{side}")
                if label == "initial":
                    scope = CONTROL[case] if side == "before" else None
                    editors[side] = Editor(stack, folder / side, tools, files, jobs, scope)
                row[side] = editors[side].step(target, label, changes, i + 1)
            require(row["before"]["inputs"] == row["after"]["inputs"], "different snapshots")
            row["snapshot"] = row["after"]["inputs"]
            require(row["before"].get("claims") == row["after"].get("claims"), "different machine code or contract")
            print(case, label, *(round(row[s]["process"]["confirmed_s"] * 1000, 2) for s in sides), flush=True)
    sessions = {s: editor.session.summary for s, editor in editors.items()}
    for s in sides:
        session["cpu_account"]({k: v[s] for k, v in rows.items()}, sessions[s])
    return dict(control=CONTROL[case], target=target, files=len(files), lines=sum(len(v.splitlines()) for v in files.values()),
                sessions=sessions, phases=rows, summary=pairs["summarize"](rows))


def validate(result, retained=False):
    count = result["count"]
    require(result["schema"] == "pel-edit-callers-1" and result["passed"] is True and
            type(count) is int and 1 <= count <= 512 and type(result["jobs"]) is int and 1 <= result["jobs"] <= 32 and
            result["cases"] and result["cases"].keys() <= CONTROL.keys() and
            result["drivers"] == drivers() and set(result["tools"]) == {"pel", "pel-prover", "pel-check"} and
            all(pairs["fingerprint"](v) for v in result["tools"].values()), "invalid caller comparison")
    stages = []
    if retained:
        require(set(result["cases"]) == set(CONTROL) and count >= 20 and result["jobs"] == 4 and
                result["idle"]["limit"] > 0 and 0 < result["scratch"]["retained_bytes"] < result["scratch"]["distinct_bytes"],
                "incomplete retained run")
    for index, (case, sample) in enumerate(result["cases"].items()):
        files, target = project(case)
        tree = snap["root"](files)
        rows = sample["phases"]
        require(sample["target"] == target and sample["control"] == CONTROL[case] and
                sample["files"] == len(files) and sample["lines"] == sum(len(v.splitlines()) for v in files.values()) and
                len(rows) == 3 + 2 * count and list(rows) == [label for label, _ in plan(case, files, target, count)],
                "wrong workload or phase order")
        codes = set()
        for i, (label, changes) in enumerate(plan(case, files, target, count)):
            tree, _ = snap["request"](tree, target, changes)
            row = rows[label]
            require(row["snapshot"] == snap["identity"](tree) and set(row) == {"before", "after", "snapshot"},
                    "wrong input identity")
            repeat = label == "warm" or label.startswith("repeat-")
            for side in pairs["order"](index, i):
                stages.append(f"{case}/{label}/{side}")
                data = row[side]
                evidence = data.get("evidence")
                pairs["validate_lane"](row | dict(evidence=evidence), label, i, target, side, True)
                if repeat:
                    continue
                claims = data["claims"]
                require(claims == row["after"]["claims"] and claims["calls"] and
                        all(pairs["fingerprint"](claims[k]) for k in ("code", "contract", "instructions")) and
                        set(claims["axioms"]) <= {"eta", "infinity", "select"} and
                        type(claims["stack"]) is type(claims["size"]) is int and claims["size"] > 0 and claims["stack"] >= 0,
                        "machine code, calls or contract changed")
                require(all(pairs["fingerprint"](evidence[k]) for k in ("proof", "graph", "face", "machine", "inferences"))
                        and evidence["files"] > 0 and evidence["steps"] > 0, "missing caller evidence")
                times = data["seconds"]
                require(all(k in times for k in ("front", "code", "bodies", "checked")) and
                        all(pairs["number"](t) for t in times.values()) and "expanded" not in times,
                        "invalid front end or replay stages")
                require(("boundary" in times) == (side == "after" and label != "initial"),
                        "incorrect incremental selection")
                if PROJECTS.get(case) == "checker":
                    require(all((stage in times) == (side == "after" and label != "initial")
                                for stage in ("restored", "known")), "missing or stale common declarations")
                if label == "restore":
                    require(claims == rows["initial"][side]["claims"] and evidence == rows["initial"][side]["evidence"],
                            "failed to restore original code and evidence")
            if not repeat:
                a, b = row["before"]["evidence"], row["after"]["evidence"]
                if CONTROL[case] == "interfaces":
                    require(a == b, "changed the proof graph during interface reuse")
                else:
                    require(a["files"] > b["files"] and a["steps"] > b["steps"], "unused contracts still in graph")
                if label.startswith("edit-"):
                    codes.add(row["after"]["claims"]["code"])
        require(len(codes) == count and rows["initial"]["after"]["claims"]["code"] not in codes,
                "reused machine code as fresh work")
        for side in sides:
            info = sample["sessions"][side]
            session["cpu_account"]({k: v[side] for k, v in rows.items()}, info)
            require(info["status"] == 0 and info["peak_mib"] >= max(v[side]["process"]["peak_mib"] for v in rows.values()),
                    "editor failed or memory samples disagree")
        require(sample["summary"] == pairs["summarize"](rows), "inconsistent latency or cache counts")
    if "idle" in result:
        runpy.run_path(str(src["ROOT"] / "hol/runbudget.py"))["check_pauses"](result["idle"], stages)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("--bin", type=Path, required=True)
    parser.add_argument("--case", action="append", choices=CONTROL)
    parser.add_argument("--count", type=int, default=20)
    parser.add_argument("--jobs", type=int, default=4)
    args, idle = scratch["options"](parser)
    cases = args.case or list(CONTROL)
    require(1 <= args.count <= 512 and 1 <= args.jobs <= 32 and len(cases) == len(set(cases)), "bad arguments")
    tools = args.bin.resolve()
    out = args.output.resolve()
    out.mkdir(parents=True)
    result = dict(schema="pel-edit-callers-1", passed=False, tools=src["identity"](tools), drivers=drivers(),
                  cpu=platform.machine(), os=platform.platform(), python=platform.python_version(),
                  jobs=args.jobs, count=args.count, cases={})
    try:
        with scratch["workspace"](out, result, True) as work:
            for index, case in enumerate(cases):
                result["cases"][case] = run_case(work / case, case, index, tools, args.jobs, args.count, idle)
        require(result["tools"] == src["identity"](tools), "tools changed")
        idle.record(result)
        validate(result | dict(passed=True))
        result["passed"] = True
    finally:
        idle.record(result)
        (out / "result.json").write_text(json.dumps(result, allow_nan=False, separators=(",", ":")) + "\n")


if __name__ == "__main__":
    main()
