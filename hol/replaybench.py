import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import runpy
import statistics
import sys

HERE = Path(__file__).resolve().parent
loop = runpy.run_path(str(HERE / "devloop.py"))
checks = runpy.run_path(str(HERE / "checkall.py"))
sha, require = loop["sha"], loop["require"]
COSTS = ("wall_s", "cpu_s", "peak_mib")


def closure(files, deps):
    seen = set()
    todo = list(files)
    while todo:
        path = todo.pop()
        if path not in seen:
            seen.add(path)
            if path not in deps:
                deps[path] = checks["deps_of"](path)
            todo.extend(deps[path])
    return seen


def corpus(project, picks):
    roots = {str(p) for p in (project / "build").rglob("*.holproof")}
    require(roots, "build the project before measuring replay")
    selected = set()
    for name in picks:
        matching = {p for p in roots if name == "all" or Path(p).stem == name}
        require(matching, f"no Python replay target {name}")
        selected.update(matching)
    deps = {}
    go = closure(roots, deps)
    py = closure(selected, deps)
    sums = {p: sha(Path(p)) for p in go}
    return deps, sums, dict(go=go, py=py)


def summary(logs, deps, sums, expected):
    merged = {}
    stats = {}
    for lang, required in expected.items():
        group = {}
        paths = sorted(logs.glob(f"{lang}[0-9]*.log"))
        total = 0
        for path in paths:
            reports, errors, _ = checks["collect"](path)
            require(reports and not errors, f"invalid replay in {path}")
            listed = set()
            for line in path.with_suffix(".list").read_text().splitlines():
                files = json.loads(line) if line.startswith("[") else line.split()
                p = files[0]
                require(p in deps and files[1:] == deps[p] and p not in listed, f"changed proof graph at {p}")
                listed.add(p)
            require(listed == reports.keys(), f"incomplete replay in {path}")
            for p, row in reports.items():
                require(sums[p] == row[4] and merged.setdefault(p, row) == row, f"different result for {p}")
                total += row[1]
            group.update(reports)
        require(group.keys() == required, f"different {lang} coverage")
        stats[lang] = dict(processes=len(paths), traces=len(group), steps=sum(v[0] for v in group.values()),
                           unique_bytes=sum(v[1] for v in group.values()), read_bytes=total)
    records = sorted((Path(p).name, *r[:5], sorted(r[5]), [sums[q] for q in deps[p]]) for p, r in merged.items())
    fingerprint = hashlib.sha256(json.dumps(records, separators=(",", ":")).encode()).hexdigest()
    return stats, fingerprint


def main():
    parser = argparse.ArgumentParser(description="Compare two independent replay toolchains on identical proofs.")
    parser.add_argument("output", type=Path)
    parser.add_argument("project", type=Path)
    parser.add_argument("--bin", type=Path, default=loop["DEFAULT_BIN"])
    parser.add_argument("--against", type=Path, required=True)
    parser.add_argument("--against-hol", type=Path)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--repeat", type=int, default=1)
    parser.add_argument("--py", default="")
    args = parser.parse_args()
    work, project = args.output.resolve(), args.project.resolve()
    if min(args.jobs, args.repeat) < 1 or work.exists() or work.is_relative_to(project):
        parser.error("select a new output outside the project and positive job and trial counts")
    work.mkdir(parents=True)
    picks = args.py.split(",") if args.py else []
    extra = ("--py", args.py) if picks else ()
    result = dict(schema="pel-replaybench-1", passed=False, system=platform.platform(), cpus=os.cpu_count(),
                  jobs=args.jobs, python_targets=picks)
    sets = []
    for name, path in (("control", args.against), ("trial", args.bin)):
        tools = path.resolve()
        old = args.against_hol if name == "control" else None
        directory = old.resolve() if old else loop["checker_root"](tools)
        data = result[name] = loop["identity"](tools, directory)
        sets.append((name, tools, directory, data))
    try:
        fixed = corpus(project, picks)
        for n in range(args.repeat):
            for name, tools, directory, data in sets[::1 if n % 2 == 0 else -1]:
                base = work / f"{name}-{n+1}"
                print(f"Running {base.name}", flush=True)
                rows = {}
                trial = loop["Trial"](base, tools, args.jobs, rows, directory)
                trial.replay("replay", project, extra)
                row = rows["replay"]
                data["trials"].append(row)
                row["coverage"], fingerprint = summary(base / "replay-logs", *fixed)
                require(result.setdefault("proof_sha256", fingerprint) == fingerprint, "replay results differ")
        require(fixed == corpus(project, picks), "proofs or dependencies changed during measurement")
        for name, tools, directory, data in sets:
            identity = loop["identity"](tools, directory)
            require(all(data[k] == identity[k] for k in ("tools", "replay_tools")), f"{name} tools changed")
            data["median"] = {k: statistics.median(row[k] for row in data["trials"]) for k in COSTS}
        for k in COSTS:
            print(f"{k:12} {result['control']['median'][k]:9.3f} -> {result['trial']['median'][k]:9.3f}")
        result["passed"] = True
    except (OSError, ValueError, KeyError, IndexError, TypeError) as error:
        result["error"] = str(error)
        sys.exit(str(error))
    finally:
        (work / "result.json").write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    main()
