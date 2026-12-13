import argparse
import json
import os
from pathlib import Path
import platform
import runpy
import shutil
import statistics
import subprocess
import sys

HERE = Path(__file__).resolve().parent
replay = runpy.run_path(str(HERE / "replaybench.py"))
loop, checks = replay["loop"], replay["checks"]
require, sha, measure = loop["require"], loop["sha"], loop["measure"]
COSTS = ("wall_s", "cpu_s", "peak_mib")


def inventory(root):
    return {str(p.relative_to(root)): sha(p) for p in sorted(root.rglob("*"))
            if p.is_file() and "build" not in p.relative_to(root).parts}


def targets(root):
    report = json.loads((root / "report.json").read_bytes())
    require(not report["open"] and not report["assumptions"], "incomplete program")
    code = {t["target"]: sha(root / t["file"]) for t in report["targets"]}
    require(code and len(code) == len(report["targets"])
            and all(code[t["target"]] == t["sha256"] for t in report["targets"]), "changed machine code")
    return code


def selection(builds, units):
    dependencies, users = {}, {}
    for name, build in builds.items():
        roots = [str(p) for p in build.resolve().glob("*.holproof")]
        require(roots, f"no proofs for {name}")
        for path in sorted(replay["closure"](roots, dependencies)):
            if Path(path).stem in units:
                users.setdefault(Path(path), []).append(name)
    require({p.stem for p in users} == set(units), "missing requested proof unit")
    records = {}
    for path, projects in users.items():
        key = path.stem + "@" + ",".join(projects)
        require(key not in records, f"ambiguous proof {key}")
        records[key] = (path, [Path(p).with_suffix(".lib") for p in dependencies[str(path)]])
    return dict(sorted(records.items(), key=lambda item: units.index(item[1][0].stem)))


def fingerprints(units):
    return {k: dict(script=sha(p.with_suffix(".thy")), proof=sha(p), proof_bytes=p.stat().st_size,
                    library=sha(p.with_suffix(".lib")),
                    imports=[sha(dep) for dep in libs]) for k, (p, libs) in units.items()}


def prepare(root, sources, tools, args, env):
    root.mkdir()
    builds, inputs, code = {}, {}, {}
    for project in sources:
        name = project.name
        require(name not in builds, "project names must be distinct")
        app = root / "projects" / name
        shutil.copytree(project, app, ignore=shutil.ignore_patterns("build", ".git"))
        inputs[name] = inventory(app)
        log = root / (name + ".log")
        with log.open("xb") as dst:
            proc = subprocess.run([tools / "pel", "build", app], env=env, cwd=root, stdout=dst,
                                  stderr=subprocess.STDOUT, timeout=args.timeout)
        require(proc.returncode == 0, f"build failed, see {log}")
        require(inputs[name] == inventory(app), f"build changed the inputs of {name}")
        builds[name] = app / "build"
        code[name] = targets(builds[name])
    units = selection(builds, args.unit)
    mark = fingerprints(units)
    directory = loop["checker_root"](tools)
    coverage = root / "verification.log"
    cross = ["--py", "all"] if args.python else []
    cmd = [*loop["PY"], directory / "checkall.py", "--go", tools / "pel-check", "--jobs", str(args.jobs),
           "--log", root / "logs", *cross, *builds.values()]
    with coverage.open("xb") as dst:
        status = subprocess.run(cmd, env=env, cwd=root, stdout=dst, stderr=subprocess.STDOUT, timeout=args.timeout)
    require(status.returncode == 0, f"verification failed, see {coverage}")
    result = coverage.read_text().strip().splitlines()[-1]
    loop["budgeting"]["check_replay"]("corpus", result, "all" if args.python else "go")
    return units, dict(inputs=inputs, code=code, units=mark, replay=result)


def prove(folder, prover, units, marks, env, timeout, measure_imports=False):
    folder.mkdir()
    sample = {}
    for i, (key, (src, libs)) in enumerate(units.items()):
        stem = folder / str(i)
        proof, log = stem.with_suffix(".holproof"), stem.with_suffix(".log")
        cmd = [prover]
        for path in libs:
            cmd.extend(["--use", path])
        if measure_imports:
            empty = stem.with_suffix(".imports.holproof")
            trace = measure([*cmd, "--export", empty], log=stem.with_suffix(".imports.log"), cwd=folder,
                            env=env, timeout=timeout)
            require(trace["status"] == 0 and empty.read_bytes() == b"pel-hol-3\n",
                    f"expected successful import and an empty proof at {key}")
        cmd.extend(["--save", stem.with_suffix(".lib"), src.with_suffix(".thy"), "--export", proof])
        cfg = env | {"PEL_LABEL_RECORD": str(stem)}
        if src.stem.endswith("_body"):
            module = src.stem.removesuffix("_body")
            places = src.with_name(module + ".places")
            require(places.is_file(), f"missing variable locations at {key}")
            cfg.update(PEL_LABEL_CERT=str(stem.with_suffix(".cert")), PEL_PLACES=str(places))
        row = measure(cmd, log=log, cwd=folder, env=cfg, timeout=timeout)
        require(row["status"] == 0, f"proof failed at {key}, see {log}")
        require(sha(proof) == marks[key]["proof"], f"proof differs from build at {key}")
        require(sha(stem.with_suffix(".lib")) == marks[key]["library"], f"library differs from build at {key}")
        if measure_imports:
            row["imports"] = trace
        sample[key] = row
    return sample


def totals(data):
    totals = {k: [] for k in COSTS}
    for trial in data["trials"]:
        require(trial.keys() == data["units"].keys(), "incomplete trial")
        for k in COSTS:
            combine = max if k == "peak_mib" else sum
            totals[k].append(combine(row[k] for row in trial.values()))
    result = dict(proof_bytes=sum(info["proof_bytes"] for info in data["units"].values()),
                  **{k: round(statistics.median(values), 6) for k, values in totals.items()})
    rows = [r for trial in data["trials"] for r in trial.values()]
    if any("imports" in r for r in rows):
        require(all("imports" in r and r["imports"]["status"] == 0 for r in rows), "incomplete import trial")
        imports = {}
        for k in COSTS:
            combine = max if k == "peak_mib" else sum
            samples = [combine(r["imports"][k] for r in t.values()) for t in data["trials"]]
            imports[k] = round(statistics.median(samples), 6)
        result["imports"] = imports
    return result


def main():
    cli = argparse.ArgumentParser(description="Reprove selected units once per shared dependency and trial.")
    cli.add_argument("output", type=Path)
    cli.add_argument("projects", type=Path, nargs="+")
    cli.add_argument("--unit", action="append", required=True)
    cli.add_argument("--bin", type=Path, default=loop["DEFAULT_BIN"])
    cli.add_argument("--against", type=Path)
    cli.add_argument("--jobs", type=int, default=2)
    cli.add_argument("--repeat", type=int, default=3)
    cli.add_argument("--timeout", type=int, default=900)
    cli.add_argument("--python", action="store_true", help="cross-check the entire corpus with Python too")
    cli.add_argument("--measure-imports", action="store_true", help="time each library context with an empty export")
    cli.add_argument("--identical", action="store_true", help="require the same scripts, imports and proof bytes on both sides")
    args = cli.parse_args()
    if args.identical and not args.against:
        cli.error("--identical requires --against")
    work = args.output.resolve()
    projects = [p.resolve(strict=True) for p in args.projects]
    if (min(args.jobs, args.repeat, args.timeout) < 1 or work.exists()
            or any(work.is_relative_to(p) for p in projects)):
        cli.error("choose a new directory outside the projects and positive limits")
    work.mkdir(parents=True)
    result = dict(schema="pel-proofbench-1", passed=False, system=platform.platform(),
                  cpus=os.cpu_count(), jobs=args.jobs, units=args.unit)
    groups = []
    try:
        for side, path in [("before", args.against), ("after", args.bin)]:
            if not path:
                continue
            tools = path.resolve(strict=True)
            env = {k: v for k, v in os.environ.items() if not k.startswith("PEL_")}
            env.update(PEL_CACHE=str(work / side / "cache"), PEL_JOBS=str(args.jobs))
            data = result[side] = loop["identity"](tools)
            units, info = prepare(work / side, projects, tools, args, env)
            data.update(info)
            groups.append((side, tools, units, env))
        if args.against:
            old, new = result["before"], result["after"]
            require(old["inputs"] == new["inputs"] and old["code"] == new["code"], "inputs or code differ")
            require(old["units"].keys() == new["units"].keys(), "different proof units or sharing")
            if args.identical:
                require(old["units"] == new["units"] and old["replay"] == new["replay"], "import or proof contents differ")
                result["identical"] = True
        for i in range(args.repeat):
            for side, tools, units, env in groups[::1 if i % 2 == 0 else -1]:
                data = result[side]
                sample = prove(work / side / f"trial-{i + 1}", tools / "pel-prover", units, data["units"], env, args.timeout,
                               args.measure_imports)
                data["trials"].append(sample)
                print(f"{side} through trial {i + 1}", totals(data), flush=True)
        for side, tools, units, env in groups:
            data = result[side]
            fixed = loop["identity"](tools)
            require(all(data[k] == fixed[k] for k in ("tools", "replay_tools"))
                    and data["units"] == fingerprints(units), "proof inputs or tools changed")
            data["median"] = totals(data)
        result["passed"] = True
    except (ValueError, OSError, KeyError, subprocess.TimeoutExpired) as error:
        result["error"] = str(error)
        sys.exit(str(error))
    finally:
        (work / "result.json").write_text(json.dumps(result, indent=2, allow_nan=False) + "\n")


if __name__ == "__main__":
    main()
