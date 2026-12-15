import argparse
import hashlib
import json
from pathlib import Path
import runpy
from statistics import median
import sys


ROOT = Path(__file__).resolve().parents[2]
S = runpy.run_path(str(Path(__file__).with_name("search.py")))
D, W, C = S["D"], S["W"], S["CHECK"]
sha, require = D["sha"], D["require"]
DEFAULT = ("copy", "regionfill", "atomicrefs")
LANES = ("separate", "combined")
METRICS = ("wall_s", "cpu_s", "peak_mib", "maxrss_mib")
SUMS = ("steps", "bytes", "traces")


def digest(value):
    return hashlib.sha256(json.dumps(value, separators=(",", ":"), sort_keys=True).encode()).hexdigest()


def binding(build):
    return (str(build / "program.holproof"), "program_machine", str(build / "program.bin"))


def plan(projects, lane):
    return [list(projects)] if lane == "combined" else [[p] for p in projects]


def replay(folder, binary, graph, names, label, idle, inventory):
    roots = [folder / p / "build" for p in names]
    images = [binding(p) for p in roots]
    output = folder / label
    log = output.with_suffix(".log")
    command = [sys.executable, "-I", "-B", ROOT / "hol/checkall.py", "--py", "all",
               "--go", binary / "pel-check", "--jobs", "1", "--pyjobs", "1", "--log", output,
               *(arg for entry in images for arg in ("--image", *entry)), *roots]
    idle.before(label)
    cost = D["measure"](command, env=S["environment"](), cwd=ROOT, log=log)
    require(S["successful"](cost), "replay failed at " + label)
    text = log.read_text().strip().splitlines()[-1]
    D["budgeting"]["check_replay"](label, text, "all")
    reports = []
    for kernel in ("go", "py"):
        files, problems, _ = C["collect"](output / (kernel + "0.log"), images)
        require(not problems and files, "incomplete independent replay at " + label)
        reports.append(files)
    require(reports[0] == reports[1], "different proof file reports at " + label)
    seen = {}
    for name, (steps, size, lemmas, theorems, key, exports) in reports[0].items():
        path = Path(name)
        relative = path.relative_to(folder).as_posix()
        require(sha(path) == key and path.stat().st_size == size, "changed proof at " + relative)
        seen[relative] = dict(steps=steps, bytes=size, lemmas=lemmas, theorems=theorems, proof=key,
                              names=digest(sorted(exports)))
        require(inventory.setdefault(relative, seen[relative]) == seen[relative], "proof changed across replays")
    require(set(seen) == set().union(*(graph[k]["files"] for k in names)), "wrong graph closure")
    return dict(cases=names, outputs={k: graph[k]["image"] for k in names}, proofs=digest(seen), replay=text, cost=cost)


def generate(folder, binary, projects):
    env = dict(S["environment"](), PEL_CACHE=str(folder / "cache"), PEL_JOBS="1", PEL_FAST="1", PEL_NO_DIAGNOSE="1")
    graph = {}
    for name in projects:
        source = S["project_sources"](name)
        project = folder / name
        project.mkdir()
        for key, data in source.items():
            (project / key).write_bytes(data)
        cost = D["measure"]([binary / "pel", "build", project], env=env, log=project / "build.log", cwd=ROOT)
        require(S["successful"](cost), "build failed for " + name)
        root = project / "build"
        _, _, deps, _ = C["proof_graph"]([str(root)], 0, ["all"])
        files = sorted(Path(p).relative_to(folder).as_posix() for p in deps)
        graph[name] = dict(cost=cost, files=files, sources={k: sha(project / k) for k in source},
                           image=sha(root / "program.bin"), link=sha(root / "program.holproof"))
        print("prepared", name, len(files), flush=True)
    return graph


def counts(files):
    return dict(steps=sum(f["steps"] for f in files.values()), bytes=sum(f["bytes"] for f in files.values()),
                traces=len(files))


def totals(trials, lane):
    return {key: median((max if key.endswith("mib") else sum)(r["cost"][key] for r in t[lane]) for t in trials)
            for key in METRICS}


def summary(results):
    projects = results["projects"]
    files = results["inventory"]
    report = {}
    for lane in LANES:
        groups = [counts({f: files[f] for name in group for f in projects[name]["files"]})
                  for group in plan(projects, lane)]
        report[lane] = dict(cost=totals(results["trials"], lane),
                            work={k: sum(g[k] for g in groups) for k in SUMS})
    return report


def drivers():
    return {path.name: sha(path) for path in (Path(__file__), Path(__file__).with_name("search.py"),
            ROOT / "hol/measure.py", ROOT / "hol/checkall.py", ROOT / "hol/check.py", ROOT / "hol/guard.py")}


def validate(result, *, retained=False):
    count = result["count"]
    graph, data = result["projects"], result["inventory"]
    require(result["schema"] == "pel-graph-cost-1" and result["passed"] is True and type(count) is int
            and 1 <= count == len(result["trials"]) <= 32 and len(graph) >= 2, "unexpected comparison")
    require(result["tools"].keys() == set(D["TOOLS"]) and all(map(S["digest"], result["tools"].values()))
            and all(map(S["digest"], result["drivers"].values())), "missing build tools")
    for name, item in graph.items():
        require(name in S["SUITE"] and item["files"] and item["files"] == sorted(set(item["files"]))
                and set(item["files"]) <= data.keys(), "missing project or trace")
        root = f"{name}/build/program.holproof"
        require(S["digest"](item["image"]) and root in item["files"] and item["link"] == data[root]["proof"]
                and S["successful"](item["cost"]), "unbound image or failed build")
        sources = {k: hashlib.sha256(v).hexdigest() for k, v in S["project_sources"](name).items()}
        require(sources == item["sources"], "different program sources")
    require(data.keys() == set().union(*(v["files"] for v in graph.values())), "different trace coverage")
    for name, row in data.items():
        require(name.endswith(".holproof") and not Path(name).is_absolute() and ".." not in Path(name).parts
                and all(type(row[k]) is int and row[k] >= 0 for k in ("steps", "bytes", "theorems", "lemmas"))
                and row["bytes"] > 0 and S["digest"](row["proof"]) and S["digest"](row["names"]),
                "invalid proof inventory")
    stages = []
    for i, pair in enumerate(result["trials"]):
        require(tuple(pair) == (LANES if i % 2 == 0 else LANES[::-1]), "unexpected order")
        for lane, rows in pair.items():
            expected = plan(graph, lane)
            require([row["cases"] for row in rows] == expected, "incomplete comparison")
            for j, row in enumerate(rows):
                stages.append(f"{lane}-{i}-{j}")
                group = row["cases"]
                seen = {f: data[f] for name in group for f in graph[name]["files"]}
                n = counts(seen)
                text = f"{n['traces']} traces, {n['steps']} inferences, {n['bytes']} bytes"
                require(row["proofs"] == digest(seen) and row["outputs"] == {name: graph[name]["image"] for name in group}
                        and row["replay"] == f"checked: {text} by check.go; {text} by check.py; unchecked: 0"
                        and S["successful"](row["cost"]), "incomplete replay at " + stages[-1])
    require(result["summary"] == summary(result), "incorrect aggregate costs")
    if retained:
        require(count >= 2 and count % 2 == 0 and "idle" in result and tuple(graph) == DEFAULT
                and result["summary"]["combined"]["work"]["traces"] < result["summary"]["separate"]["work"]["traces"],
                "expected a balanced comparison with shared dependencies")
    if "idle" in result:
        runpy.run_path(str(ROOT / "hol/runbudget.py"))["check_pauses"](result["idle"], stages)


def tools(binary):
    return {name: sha(binary / name) for name in D["TOOLS"]}


def run(result, folder, args, idle):
    binary = args.bin.resolve(strict=True)
    result["tools"] = tools(binary)
    result["drivers"] = drivers()
    graph = result["projects"] = generate(folder, binary, args.project or DEFAULT)
    data = result["inventory"] = {}
    trials = result["trials"] = []
    for i in range(args.count):
        pair = {}
        for lane in (LANES if i % 2 == 0 else LANES[::-1]):
            pair[lane] = [replay(folder, binary, graph, names, f"{lane}-{i}-{j}", idle, data)
                          for j, names in enumerate(plan(graph, lane))]
            print(i, lane, totals([pair], lane), flush=True)
        trials.append(pair)
    require(result["tools"] == tools(binary) and result["drivers"] == drivers(), "measurement tools changed")
    result["summary"] = summary(result)


def main():
    ap = argparse.ArgumentParser(description="Check the same machine images separately and in a shared proof graph.")
    ap.add_argument("output", type=Path)
    ap.add_argument("--bin", type=Path, required=True)
    ap.add_argument("--count", type=int, default=2)
    ap.add_argument("--project", action="append", choices=S["SUITE"])
    args, idle = W["options"](ap)
    require(1 <= args.count <= 32 and (not args.project or 2 <= len(args.project) == len(set(args.project))),
            "expected distinct projects and positive count")
    output = args.output.resolve()
    output.mkdir(parents=True)
    result = dict(schema="pel-graph-cost-1", count=args.count, passed=False)
    try:
        with W["workspace"](output, result, True) as folder:
            run(result, folder, args, idle)
        idle.record(result)
        validate(dict(result, passed=True))
        result["passed"] = True
    finally:
        idle.record(result)
        (output / "result.json").write_text(json.dumps(result, indent=2, allow_nan=False) + "\n")


if __name__ == "__main__":
    main()
