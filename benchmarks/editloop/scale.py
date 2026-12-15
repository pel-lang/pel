import argparse
from contextlib import ExitStack
import json
import os
from pathlib import Path
import platform
import runpy


HERE = Path(__file__).resolve().parent
experiment = runpy.run_path(str(HERE / "operands.py"))
caller, pairs, require, scratch, sides, snap, src, varied = (
    experiment[k] for k in ("caller", "pairs", "require", "scratch", "sides", "snap", "src", "varied"))
modes = {side: dict(PEL_EDIT_OPERANDS=value, PEL_EDIT_IMAGE=value)
         for side, value in (("before", "0"), ("after", "1"))}
cases = tuple(caller["CONTROL"])
real = frozenset(caller["PROJECTS"])


class Session(experiment["Session"]):
    def request(self, name, *args, **kwargs):
        events, metrics = super().request(name, *args, **kwargs)
        if "generated" in events:
            folder = Path(events["generated"]["proof"]).parent
            code = folder / (name + "_code.lib")
            theory = code.with_suffix(".thy").read_text()
            self.image = f"define pel_{name}_machine = " in theory
            require(f"theorem pel_{name}_installed:" in theory and "apply load_word" in theory,
                    "missing machine installation")
            self.definition = src["sha"](code)
        return events, metrics


class Editor(experiment["Editor"]):
    def __init__(self, stack, folder, tools, files, jobs, side):
        self.files = files
        self.path = folder / "project"
        self.path.mkdir(parents=True)
        for key, data in files.items():
            (self.path / key).write_bytes(data)
        self.profile = folder / "timing.tsv"
        self.log = folder / "request.tsv"
        env = {k: v for k, v in os.environ.items() if not k.startswith("PEL_")}
        env.update(PEL_CACHE=str(folder / "cache"), PEL_JOBS=str(jobs), PEL_FAST="1", PEL_NO_DIAGNOSE="1",
                   PEL_EDIT_PROFILE=str(self.profile), **modes[side])
        cmd = (tools / "pel", "edit", self.path, "--snapshot")
        self.session = stack.enter_context(Session(cmd, env, folder / "editor.log"))
        self.tree = self.prior = None
        self.pos = 0

    def step(self, target, label, changes, number):
        data = super().step(target, label, changes, number)
        if "evidence" in data:
            data.update(image=self.session.image, definition=self.session.definition)
        return data


def drivers():
    return experiment["drivers"]() | {"scale": src["sha"](Path(__file__))}


def source(case, files, target):
    return dict(project=caller["PROJECTS"].get(case, case), target=target, files=len(files),
                lines=sum(len(x.splitlines()) for x in files.values()), snapshot=snap["identity"](snap["root"](files)))


def run(folder, index, case, tools, count, jobs, idle):
    files, target = caller["project"](case)
    rows, editors = {}, {}
    with ExitStack() as stack:
        for i, (label, changes) in enumerate(caller["plan"](case, files, target, count)):
            row = rows[label] = {}
            for side in pairs["order"](index, i):
                idle.before(f"{case}/{label}/{side}")
                if label == "initial":
                    editors[side] = Editor(stack, folder / side, tools, files, jobs, side)
                row[side] = editors[side].step(target, label, changes, i + 1)
            a, b = (row[k] for k in sides)
            row["snapshot"] = a["inputs"]
            require(a["inputs"] == b["inputs"] and a.get("claims") == b.get("claims") and
                    a.get("definition") == b.get("definition"), "different snapshots, code, installation or contract")
            print(case, label, *(round(row[s]["process"]["confirmed_s"] * 1000, 3) for s in sides),
                  b.get("attempt") or "-", flush=True)
    return dict(source=source(case, files, target), phases=rows, summary=pairs["summarize"](rows),
                sessions={k: v.session.summary for k, v in editors.items()})


def groups(samples):
    partitions = {"real": real, "generated": set(cases) - real}
    return {name: dict(summary=varied["totals"](subset), partitions=experiment["partitions"](subset))
            for name, keys in partitions.items() if (subset := {k: v for k, v in samples.items() if k in keys})}


def validate(data, retained=False):
    count, jobs = data["count"], data["jobs"]
    samples, tools = data["cases"], data["tools"]
    require(data["schema"] == "pel-edit-scale-1" and data["passed"] is True and data["modes"] == modes and
            type(count) is int and 1 <= count <= 512 and type(jobs) is int and 1 <= jobs <= 32 and
            data["drivers"] == drivers() and samples and samples.keys() <= set(cases) and
            set(tools) == {"pel", "pel-prover", "pel-check"} and all(map(pairs["fingerprint"], tools.values())),
            "invalid scale comparison")
    if retained:
        require(tuple(samples) == cases and count >= 20 and jobs == 4 and data["idle"]["limit"] > 0 and
                0 < data["scratch"]["retained_bytes"] < data["scratch"]["distinct_bytes"], "incomplete comparison")
    stages = []
    for index, (case, sample) in enumerate(samples.items()):
        files, target = caller["project"](case)
        tree = snap["root"](files)
        rows = sample["phases"]
        require(sample["source"] == source(case, files, target) and set(sample["sessions"]) == set(sides)
                and list(rows) == [label for label, _ in caller["plan"](case, files, target, count)],
                "different workload or source")
        versions, known = {s: set() for s in sides}, {}
        for i, (label, changes) in enumerate(caller["plan"](case, files, target, count)):
            row = rows[label]
            tree, _ = snap["request"](tree, target, changes)
            require(set(row) == {"before", "after", "snapshot"} and row["snapshot"] == snap["identity"](tree),
                    "wrong source snapshot")
            for side in pairs["order"](index, i):
                stages.append(f"{case}/{label}/{side}")
                lane = row[side]
                pairs["validate_lane"](row | dict(evidence=lane.get("evidence")), label, i, target, side, True)
                if label == "warm" or label.startswith("repeat-"):
                    continue
                other = row["before"]
                require(lane["claims"] == other["claims"] and lane["claims"]["calls"] and
                        lane["definition"] == other["definition"] and pairs["fingerprint"](lane["definition"]) and
                        type(lane["image"]) is bool and (side == "after" or not lane["image"]) and
                        lane["check"]["Files"] == other["check"]["Files"] + int(lane["general"] is not None),
                        "different definition, contract or proof count")
                first = rows["initial"][side]
                version = experiment["evidence"](lane, target, side, label, first, known)
                if version is not None:
                    versions[side].add(version)
                if label == "restore":
                    require(lane["definition"] == first["definition"] and lane["image"] == first["image"],
                            "initial machine definition not restored")
        require(all(len(v) == count for v in versions.values()), "repeated machine code")
        for side in sides:
            info = sample["sessions"][side]
            caller["session"]["cpu_account"]({label: row[side] for label, row in rows.items()}, info)
            require(info["status"] == 0 and info["peak_mib"] >= max(row[side]["process"]["peak_mib"]
                    for row in rows.values()), "inconsistent editor session")
        require(sample["summary"] == pairs["summarize"](rows), "wrong latency or cache summary")
    require(data["groups"] == groups(samples), "wrong workload totals")
    if retained:
        require({"first", "reuse"} <= data["groups"]["real"]["partitions"].keys()
                and any(row["after"].get("image") for k in real for row in samples[k]["phases"].values()),
                "missing optimized path")
    if "idle" in data:
        runpy.run_path(str(src["ROOT"] / "hol/runbudget.py"))["check_pauses"](data["idle"], stages)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("--bin", type=Path, required=True)
    parser.add_argument("--case", action="append", choices=cases)
    parser.add_argument("--count", type=int, default=20)
    parser.add_argument("--jobs", type=int, default=4)
    args, idle = scratch["options"](parser)
    selected = args.case or cases
    require(1 <= args.count <= 512 and 1 <= args.jobs <= 32 and len(selected) == len(set(selected)), "bad arguments")
    tools = args.bin.resolve()
    out = args.output.resolve()
    out.mkdir(parents=True)
    data = dict(schema="pel-edit-scale-1", passed=False, tools=src["identity"](tools), drivers=drivers(),
                cpu=platform.machine(), os=platform.platform(), python=platform.python_version(),
                modes=modes, jobs=args.jobs, count=args.count, cases={})
    try:
        with scratch["workspace"](out, data, True) as work:
            for index, case in enumerate(selected):
                data["cases"][case] = run(work / case, index, case, tools, args.count, args.jobs, idle)
        require(data["tools"] == src["identity"](tools), "tools changed")
        data["groups"] = groups(data["cases"])
        idle.record(data)
        validate(data | dict(passed=True))
        data["passed"] = True
    finally:
        idle.record(data)
        (out / "result.json").write_text(json.dumps(data, allow_nan=False, separators=(",", ":")) + "\n")


if __name__ == "__main__":
    main()
