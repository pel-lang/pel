import argparse
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sessions = runpy.run_path(str(HERE / "session.py"))
Session, fixture, sha, require = (sessions[k] for k in ("Session", "fixture", "sha", "require"))


def rewrite(path, before, after):
    data = path.read_text()
    require(data.count(before) == 1, f"unexpected edit in {path.name}")
    path.write_text(data.replace(before, after))


def command(environment, directory, *args, reject=None):
    proc = subprocess.run(args, env=environment, cwd=directory, capture_output=True, text=True, timeout=900)
    require(proc.returncode == int(reject is not None) and (reject is None or reject in proc.stderr + proc.stdout),
            f"unexpected status for {args[1]}: {proc.stderr[-250:]}")
    return proc.stdout


class Cases:
    def __init__(self, tools, project, destination, environment):
        self.tools = tools
        self.project = project
        self.destination = destination
        self.environment = environment
        self.rows = {}
        self.session = Session((tools / "pel", "edit", project), environment, destination.with_suffix(".log"))

    def request(self, label, name, reject=None, edit=None):
        events, metrics = self.session.request(name, edit)
        row = self.rows[label] = dict(process=metrics, stages=list(events))
        require(not (self.project / "build/report.json").exists(), "editor published a build")
        if reject is not None:
            expected = (["generated"] if edit else []) + ["rejected"]
            require(list(events) == expected and reject in events["rejected"]["error"],
                    f"{label}: expected {reject}, saw {str(events)[-400:]}")
            row["reason"] = reject
            return None
        data = sessions["check"](events, label, name)
        info = data["checker"]
        require(events["generated"]["temporary"], "expected a private workspace")
        self.private = Path(events["generated"]["proof"]).parent.parent
        row.update(inputs=data["inputs"], proof=info["Proof"], code=info["Code"], calls=info["Calls"],
                   face=info["Face"], hits=info["Hits"], files=info["Files"], replayed=info["Replayed"])
        return row

    def run(self, operations):
        with self.session:
            operations(self)
        require(not self.private.exists(), "editor left a temporary workspace")
        return dict(rows=self.rows, session=self.session.summary)


def dependencies(test):
    root = test.project
    leaf, caller = "node_3", "node_4"
    file = root / (leaf + ".pel")
    original = file.read_bytes()
    ask = test.request
    ask("raced", leaf, "changed during independent replay",
        lambda: rewrite(file, "return a + b;", "return b + a;"))
    file.write_bytes(original)
    first = ask("initial", leaf)
    again = ask("repeat", leaf)
    require(again["proof"] == first["proof"] and again["hits"] == first["files"] and not again["replayed"],
            "unchanged proof was not replayed from memory")
    times = file.stat()
    rewrite(file, "return a + b;", "return b + a;")
    os.utime(file, ns=(times.st_atime_ns, times.st_mtime_ns))
    fresh = ask("same_size_and_time", leaf)
    require(fresh["face"] == first["face"] and all(fresh[k] != first[k] for k in ("code", "inputs", "proof"))
            and fresh["replayed"], "an edit was missed when file size and time matched")
    file.write_bytes(original)
    calls = ask("caller", caller)
    require(calls["calls"] and set(calls["calls"]) == {leaf}, "missing callee assumption")
    rewrite(file, "return a + b;", "return a;")
    conditional = ask("conditional", caller)
    require(conditional["proof"] == calls["proof"] and conditional["inputs"] != calls["inputs"],
            "local caller proof did not isolate the unchanged assumption")
    ask("bad_body", leaf, "no proof")
    file.write_bytes(original)
    rewrite(file, "ensures r == a + b", "ensures r <= a + b")
    ask("weaker_contract", caller, "no proof")
    file.write_bytes(original)
    restored = ask("restore", caller)
    require(restored["proof"] == calls["proof"], "original caller did not recover")
    config = root / "pel.toml"
    options = config.read_bytes()
    config.write_bytes(options + b"\n")
    ask("settings", leaf, "pel.toml changed")
    config.write_bytes(options)
    ask("illegal_name", "../main", "expected a function name")
    ask("bad_unit", "missing_function", "missing_function")
    command(test.environment, root, test.tools / "pel", "approve", root)
    approved = ask("approved", leaf)
    require(approved["inputs"] != first["inputs"], "approval missing from input identity")
    rewrite(root / "main.pel", "ensures r == a + b", "ensures r <= a + b")
    ask("foreign_approval", leaf, "contracts differ")
    rewrite(root / "main.pel", "ensures r <= a + b", "ensures r == a + b")
    after = ask("approval_restore", leaf)
    require(approved["inputs"] == after["inputs"] and approved["proof"] == after["proof"],
            "restoration after approval change failed")


def instances(test):
    root = test.project
    first = test.request("byte", "get__pel_u8")
    second = test.request("word", "get__pel_u64")
    require(first["code"] != second["code"] and first["face"] != second["face"], "aliased type arguments")
    caller = test.request("generic_call", "first__pel_u64")
    require(caller["calls"] == ["get__pel_u64"], "wrong instance in a conditional call")
    interface = root / "get.peli"
    original = interface.read_bytes()
    rewrite(interface, "ensures r == s[i]", "ensures r <= s[i]")
    test.request("generic_interface", "first__pel_u64", "no proof")
    interface.write_bytes(original)
    after = test.request("generic_restore", "first__pel_u64")
    require(caller["proof"] == after["proof"] and caller["inputs"] == after["inputs"],
            "restored generic dependency differs")


def trial(work, tools, jobs, cache):
    env = {k: v for k, v in os.environ.items() if not k.startswith("PEL_")}
    env.update(PEL_CACHE=str(cache), PEL_JOBS=str(jobs), PEL_FAST="1", PEL_NO_DIAGNOSE="1")
    graph = work / "graph"
    fixture["prepare"](graph, "shared-7")
    result = dict(schema="pel-edit-changes-1", passed=False)
    result["graph"] = Cases(tools, graph, work / "dependencies", env).run(dependencies)
    generic = work / "generic"
    generic.mkdir()
    (generic / "pel.toml").write_text('target = "function"\npath = "driver"\n')
    for name in ("get.pel", "get.peli", "first.pel"):
        shutil.copyfile(ROOT / "examples/elements" / name, generic / name)
    src = (ROOT / "examples/searchlib/head_sum.pel").read_text()
    (generic / "main.pel").write_text(src.replace("fn head_sum(", "fn main("))
    result["instances"] = Cases(tools, generic, work / "instances", env).run(instances)
    result["passed"] = True
    return result


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("output", type=Path)
    ap.add_argument("--bin", type=Path, required=True)
    ap.add_argument("--cache", type=Path)
    ap.add_argument("--jobs", type=int, default=2)
    ap.add_argument("--keep-work", action="store_true")
    args = ap.parse_args()
    output = args.output.resolve()
    output.mkdir(parents=True)
    out = dict(passed=False)
    workspace = runpy.run_path(str(ROOT / "hol/benchwork.py"))["workspace"]
    try:
        with workspace(output, out, not args.keep_work) as work:
            cache = args.cache.resolve() if args.cache else work / "cache"
            out.update(trial(work, args.bin.resolve(), args.jobs, cache))
    finally:
        (output / "result.json").write_text(json.dumps(out, indent=2, allow_nan=False) + "\n")


if __name__ == "__main__":
    main()
