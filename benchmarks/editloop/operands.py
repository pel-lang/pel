import argparse
from contextlib import ExitStack
import json
import os
from pathlib import Path
import platform
import runpy


HERE = Path(__file__).resolve().parent
varied = runpy.run_path(str(HERE / "varied.py"))
caller, pairs, src, require, snap, scratch, sides, kinds = (varied[k] for k in
    ("caller", "pairs", "src", "require", "snap", "scratch", "sides", "KINDS"))
modes = {"before": "0", "after": "1"}
sha = src["sha"]


class Session(caller["session"]["Session"]):
    def request(self, name, *args, **kwargs):
        events, metrics = super().request(name, *args, **kwargs)
        self.general = None
        if "generated" in events:
            body = Path(events["generated"]["proof"])
            abstract = body.with_name(name + "_operand.holproof")
            code = body.with_name(name + "_code.lib")
            links = [Path(p) for p in body.with_suffix(".uses").read_text().splitlines()]
            if abstract.with_suffix(".lib") in links:
                imports = [Path(p) for p in abstract.with_suffix(".uses").read_text().splitlines()]
                require(links.count(code) == 1 and links.count(abstract.with_suffix(".lib")) == 1 and
                        code not in imports, "unbound concrete or generalized code")
                self.general = dict(proof=sha(abstract), statement=sha(abstract.with_suffix(".thy")),
                                    specialized=sha(body.with_suffix(".thy")))
        return events, metrics


class Editor(caller["Editor"]):
    def __init__(self, stack, folder, tools, files, jobs, mode):
        self.files = files
        self.path = folder / "project"
        self.path.mkdir(parents=True)
        for key, data in files.items():
            (self.path / key).write_bytes(data)
        self.profile = folder / "timing.tsv"
        self.log = folder / "request.tsv"
        env = {k: v for k, v in os.environ.items() if not k.startswith("PEL_")}
        env.update(PEL_CACHE=str(folder / "cache"), PEL_JOBS=str(jobs), PEL_FAST="1", PEL_NO_DIAGNOSE="1",
                   PEL_EDIT_PROFILE=str(self.profile), PEL_EDIT_OPERANDS=mode)
        cmd = (tools / "pel", "edit", self.path, "--snapshot")
        self.session = stack.enter_context(Session(cmd, env, folder / "editor.log"))
        self.tree = self.prior = None
        self.pos = 0

    def step(self, target, label, changes, number):
        data = super().step(target, label, changes, number)
        if "searched" in data:
            name = target + "_operand"
            runs = [row for row in self.log.read_text().splitlines() if row.startswith("run\t" + name + "\t")]
            require(len(runs) <= 1, "duplicate generalization")
            data["general"] = self.session.general
            data["attempt"] = runs[0].split("\t")[-1] if runs else None
        return data


def drivers():
    return varied["drivers"]() | {"operands": sha(Path(__file__))}


def partitions(cases):
    result = {}
    for case in cases.values():
        seen = set()
        for label, row in case["phases"].items():
            if not label.startswith("edit-"):
                continue
            item = row["after"]
            plan = item["general"]
            if plan:
                kind = "reuse" if plan["proof"] in seen else "first"
                seen.add(plan["proof"])
            else:
                kind = "fallback" if item["attempt"] else "ordinary"
            result.setdefault(kind, []).append(row)
    return {key: {side: {metric: src["distribution"]([r[side]["process"][metric] for r in rows])
                         for metric in pairs["METRICS"]} for side in sides} for key, rows in result.items()}


def run(work, data, files, names, tools, idle):
    editors = {}
    seq = 0
    with ExitStack() as stack:
        for ix, name in enumerate(names):
            rows = {}
            for i, (label, changes) in enumerate(varied["plan"](files, name, data["count"])):
                row = rows[label] = {}
                seq += 1
                for side in pairs["order"](ix, i):
                    idle.before(f"{name}/{label}/{side}")
                    if side not in editors:
                        editors[side] = Editor(stack, work / side, tools[side], files, data["jobs"], modes[side])
                    row[side] = editors[side].step(name, label, changes, seq)
                a, b = (row[k] for k in sides)
                require(a["inputs"] == b["inputs"] and a.get("claims") == b.get("claims"), "different code or inputs")
                row["snapshot"] = a["inputs"]
                print(name, label, *(round(row[k]["process"]["confirmed_s"] * 1000, 3) for k in sides),
                      b.get("attempt") or "-", flush=True)
            data["cases"][name] = dict(kind=kinds[name], phases=rows, summary=pairs["summarize"](rows))
    data["sessions"] = {k: v.session.summary for k, v in editors.items()}
    data["summary"] = varied["totals"](data["cases"])
    data["partitions"] = partitions(data["cases"])


def evidence(lane, name, side, label, first, known):
    role = name + "_operand"
    searches = lane["searched"]
    status = lane["attempt"]
    require(status in (None, "proved", "failed", "unchanged", "shared", "kept") and
            searches.count(role) == int(status in ("proved", "failed")), "incorrect generalization accounting")
    plan = lane["general"]
    if side == "before" or not label.startswith("edit-"):
        require(plan is None and status is None, "unexpected generalization")
    if plan is None:
        require(status in (None, "failed"), "missing theorem")
    else:
        require(status not in (None, "failed") and set(plan) == {"proof", "statement", "specialized"} and
                all(map(pairs["fingerprint"], plan.values())), "incomplete binding")
        prior = known.get(plan["statement"])
        if prior is None:
            require(status == "proved", "missing first proof")
            prior = known[plan["statement"]] = (plan["proof"], set())
        require(prior[0] == plan["proof"] and plan["specialized"] not in prior[1], "unbound specialization")
        prior[1].add(plan["specialized"])
    concrete = lane | dict(searched=[k for k in searches if k != role])
    return varied["evidence_for"](concrete, name, label, first)


def validate(data, retained=False):
    cases = data["cases"]
    count, jobs = data["count"], data["jobs"]
    files, _ = caller["project"]("top")
    require(data["schema"] == "pel-edit-operands-1" and data["passed"] is True and data["modes"] == modes and
            type(count) is int and 1 <= count <= 48 and type(jobs) is int and 1 <= jobs <= 32 and
            cases and cases.keys() <= kinds.keys() and data["source"] == varied["source"](files) and
            data["drivers"] == drivers() and set(data["tools"]) == set(data["sessions"]) == set(sides),
            "invalid edit experiment")
    for lane in data["tools"].values():
        require(set(lane) == {"pel", "pel-prover", "pel-check"} and all(pairs["fingerprint"](v) for v in lane.values()),
                "bad tool identity")
    if retained:
        require(list(cases) == list(kinds) and count >= 20 and jobs == 4 and data["idle"]["limit"] > 0 and
                {"ordinary", "first", "reuse"} <= data["partitions"].keys() and
                0 < data["scratch"]["retained_bytes"] < data["scratch"]["distinct_bytes"], "incomplete comparison")
    tree = snap["root"](files)
    seq, stages = 0, []
    for ix, (name, sample) in enumerate(cases.items()):
        phases = sample["phases"]
        expected = list(varied["plan"](files, name, count))
        require(sample["kind"] == kinds[name] and list(phases) == [k for k, _ in expected], "bad change sequence")
        versions = {side: set() for side in sides}
        known = {}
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
                value = evidence(lane, name, side, label, phases["initial"][side], known)
                if value is not None:
                    versions[side].add(value)
            if not label.startswith("repeat-") and label != "warm":
                a, b = (row[k] for k in sides)
                require(b["check"]["Files"] == a["check"]["Files"] + int(b["general"] is not None),
                        "incorrect proof dependency count")
            seq += 1
        require(all(len(v) == count for v in versions.values()), "duplicate version")
        require(sample["summary"] == pairs["summarize"](phases), "incorrect case times or cache totals")
    for side in sides:
        records = varied["cpu_inputs"](cases, side)
        info = data["sessions"][side]
        caller["session"]["cpu_account"](records, info)
        require(info["status"] == 0 and info["peak_mib"] >= max(r["process"]["peak_mib"] for r in records.values()),
                "inconsistent session")
    require(data["summary"] == varied["totals"](cases) and data["partitions"] == partitions(cases),
            "incorrect overall summary")
    if "idle" in data:
        runpy.run_path(str(src["ROOT"] / "hol/runbudget.py"))["check_pauses"](data["idle"], stages)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    for side in sides:
        parser.add_argument("--" + side, type=Path, required=True)
    parser.add_argument("--case", action="append", choices=kinds)
    parser.add_argument("--count", type=int, default=20)
    parser.add_argument("--jobs", type=int, default=4)
    args, idle = scratch["options"](parser)
    cases = args.case or list(kinds)
    require(1 <= args.count <= 48 and 1 <= args.jobs <= 32 and len(cases) == len(set(cases)), "bad arguments")
    tools = {side: getattr(args, side).resolve() for side in sides}
    files, _ = caller["project"]("top")
    out = args.output.resolve()
    out.mkdir(parents=True)
    data = dict(schema="pel-edit-operands-1", passed=False, source=varied["source"](files), cases={}, modes=modes,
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
