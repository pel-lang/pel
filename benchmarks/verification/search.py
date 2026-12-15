import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import platform
import re
import runpy
import shutil
from statistics import median
import sys


ROOT = Path(__file__).resolve().parents[2]
D = runpy.run_path(str(ROOT / "hol/devloop.py"))
W = runpy.run_path(str(ROOT / "hol/benchwork.py"))
CHECK = runpy.run_path(str(ROOT / "hol/checkall.py"))
sha, require = D["sha"], D["require"]
LANES = ("before", "after")
METRICS = ("wall_s", "cpu_s", "peak_mib", "maxrss_mib")
FILES = (".thy", ".holproof", ".lib")
SUITE = {
    "copy": "copy", "branchcall": "main", "call_expr": "nest", "regionfill": "main",
    "atomicrefs": "main", "readtally": "tally", "heap_two": "drive",
}
EXTENSIONS = {".pel", ".peli", ".toml", ".hints", ".steps", ".wcet", ".approx"}


def project_sources(name):
    return {p.name: p.read_bytes() for p in sorted((ROOT / "examples" / name).iterdir())
            if p.is_file() and p.suffix in EXTENSIONS}


def exports(specs):
    library = runpy.run_path(str(ROOT / "hol/library.py"))
    supplied = {}
    for spec in specs:
        name, sep, selection = spec.partition("=")
        require(sep and re.fullmatch("[a-zA-Z0-9_-]+", name) and name not in supplied and name not in SUITE,
                "expected a unique export name")
        parts = selection.split("/")
        require(len(parts) == 3 and all(re.fullmatch("[a-z][a-z0-9_]*", part) for part in parts),
                "expected LIBRARY/EXPORT/FUNCTION")
        folder, export, function = parts
        _, names, files, _, _ = library["inputs"](ROOT / "examples" / folder)
        require(export in names, "unknown library export")
        project = library["project_files"](files, export)
        require(all(Path(p).name == p and Path(p).suffix in EXTENSIONS for p in project),
                "unsupported file in export project")
        supplied[name] = function, project
    return supplied


def projects(specs):
    standard = {name: (fn, project_sources(name)) for name, fn in SUITE.items()}
    return {**standard, **exports(specs)}


def prepare(record, folder, binary, specs=()):
    tools = {name: binary / name for name in ("pel", "pel-prover", "pel-check")}
    kit = {k: sha(p) for k, p in tools.items()}
    require(kit["pel-prover"] == record["tools"]["before"] and kit["pel-check"] == record["tools"]["pel-check"],
            "expected the earlier producer and the same independent checker")
    env = dict(environment(), PEL_CACHE=str(folder / "cache"), PEL_JOBS="1", PEL_FAST="1", PEL_NO_DIAGNOSE="1")
    phases = {}
    paths = {}
    for name, (function, sources) in projects(specs).items():
        project = folder / name
        project.mkdir()
        for target, source in sources.items():
            (project / target).write_bytes(source)
        row = D["measure"]([tools["pel"], "build", project], log=project / "build.log", env=env, cwd=ROOT)
        require(successful(row), "build failed for " + name)
        phases[name] = row
        paths[name] = project / "build" / (function + "_body.thy")
        print("prepared", name, flush=True)
    require(kit == {k: sha(p) for k, p in tools.items()}, "tools changed during preparation")
    record["preparation"] = dict(tools=kit, builds=phases)
    if specs:
        record["preparation"]["exports"] = list(specs)
    return paths


def preparation(record):
    prep = record["preparation"]
    kit = prep["tools"]
    require(set(kit) == {"pel", "pel-prover", "pel-check"} and digest(kit["pel"])
            and kit["pel-prover"] == record["tools"]["before"] and kit["pel-check"] == record["tools"]["pel-check"],
            "unexpected build tools")
    fixtures = projects(prep.get("exports", []))
    require(prep["builds"].keys() == fixtures.keys() and all(successful(r) for r in prep["builds"].values()),
            "incomplete preparation")
    for name, (function, files) in fixtures.items():
        ref = record["inputs"].get(name)
        sources = {n: hashlib.sha256(data).hexdigest() for n, data in files.items()}
        require(ref and ref["name"] == function + "_body.thy" and sources == ref["sources"], "different project " + name)


def inputs(theory):
    require(theory.name.endswith("_body.thy"), "expected an executable function body")
    stem = theory.with_suffix("")
    locations = theory.with_name(stem.name[:-5] + ".places")
    uses = theory.with_suffix(".uses").read_text().splitlines()
    require(uses and all(Path(p).is_absolute() and p.endswith(".lib") for p in uses), "expected producer import paths")
    return locations, list(map(Path, uses))


def fingerprint(theory):
    locations, libraries = inputs(theory)
    config = theory.parent.parent
    sources = {p.name: sha(p) for p in sorted(config.iterdir()) if p.is_file()
               and p.suffix in EXTENSIONS}
    return dict(name=theory.name, files={k: sha(theory.with_suffix(k)) for k in FILES}, places=sha(locations),
                dependencies=[[p.name, sha(p), sha(p.with_suffix(".holproof"))] for p in libraries],
                program=sha(theory.parent / "program.bin"), link=sha(theory.parent / "program.holproof"),
                bytes=theory.with_suffix(".holproof").stat().st_size, sources=sources)


def environment():
    return {k: v for k, v in os.environ.items() if not k.startswith("PEL_")}


def one(tool, theory, root, expected, *, reprove=False, profile=False):
    places, libs = inputs(theory)
    stem = root / "result"
    command = [tool, *(arg for lib in libs for arg in ("--use", lib)), "--save", stem.with_suffix(".lib"),
               theory, "--export", stem.with_suffix(".holproof")]
    env = dict(environment(), PEL_FAST="1", PEL_NO_DIAGNOSE="1", PEL_LABEL_RECORD=str(stem),
               PEL_LABEL_CERT=str(stem.with_suffix(".cert")), PEL_PLACES=str(places))
    if profile:
        env.update(PEL_STATS=str(root / "stats.txt"), PEL_STATS_ALL="1")
    row = D["measure"](command, env=env, cwd=root, log=root / "prover.log")
    require(row["status"] == 0, "prover failed on " + theory.name)
    row["outputs"] = {suffix: sha(stem.with_suffix(suffix)) for suffix in (".lib", ".holproof")}
    row["proof_bytes"] = stem.with_suffix(".holproof").stat().st_size
    keys = (".lib",) if reprove else (".lib", ".holproof")
    require(all(row["outputs"][k] == expected["files"][k] for k in keys), "different replay material")
    return row


CACHES = ("arith collect", "arith linear", "arith prefix", "arith rational")


def counters(text):
    rows = text.splitlines()
    require(len(rows) == 1, "expected a single search profile")
    header = re.search(r" made=(\d+) trace=(\d+) ", text)
    require(header, "missing theorem statistics")
    totals = dict(made=int(header[1]), trace=int(header[2]))
    for key, count in re.findall(r"\[([^\]]+)\] x(\d+)", text):
        require(key not in totals, "duplicate statistic")
        totals[key] = int(count)
    return totals


def cache_counts(totals):
    return {name: [totals.get(name + " hit", 0), totals.get(name + " miss", 0)] for name in CACHES}


def profile_case(name, path, ref, tools, tmp, idle):
    entries = {}
    for lane in LANES:
        stage = f"profile-{name}/{lane}"
        place = tmp / stage
        place.mkdir(parents=True)
        idle.before(stage)
        row = one(tools[lane], path, place, ref, reprove=lane == "after", profile=True)
        totals = counters((place / "stats.txt").read_text())
        entries[lane] = dict(cost=row, totals=totals, caches=cache_counts(totals))
    return entries


def validate_profile(data, rows):
    require(list(data) == list(LANES), "incomplete profiles")
    for lane, sample in data.items():
        cost, totals = sample["cost"], sample["totals"]
        require(successful(cost) and cost["outputs"] == rows[0][lane]["outputs"]
                and cost["proof_bytes"] == rows[0][lane]["proof_bytes"], "different profiled proof")
        require(all(type(n) is int and n >= 0 for n in totals.values())
                and totals.get("made", 0) > 0 and totals.get("trace") == cost["proof_bytes"]
                and totals.get("script proof") == 1, "missing search counts")
        require(sample["caches"] == cache_counts(totals), "invalid cache totals")
        require(totals.get("auto read closed", 0) <= totals.get("auto read", 0), "invalid read counts")


def summary(rows):
    return {lane: {k: median(pair[lane][k] for pair in rows) for k in METRICS} for lane in LANES}


def checked_bodies(folder, paths, cases):
    found = {}
    for name in cases:
        file = paths[name].with_suffix(".holproof").resolve()
        results = {}
        for lane in ("go", "py"):
            entries = []
            for log in folder.glob(lane + "*.log"):
                for line in log.read_text().splitlines():
                    if line.startswith("file ") and (m := CHECK["FILE"].fullmatch(line)) and Path(m[1]).resolve() == file:
                        entries.append((int(m[2]), int(m[5]), m[6]))
            require(entries and all(r == entries[0] for r in entries), "unreported or inconsistent body " + name)
            results[lane] = entries[0]
        steps, size, key = results["go"]
        require(results["go"] == results["py"] and steps > 0 and size == file.stat().st_size and key == sha(file),
                "body replay differs for " + name)
        found[name] = dict(steps=steps, bytes=size, proof=key)
    return found


def closed_program(root, bodies):
    targets, _, deps, _ = CHECK["proof_graph"]([str(root)], 0, {"all"})
    root_proof = str(root / "program.holproof")
    require(root_proof in targets, "missing program proof")
    visited, pending = set(), [root_proof]
    while pending:
        proof = pending.pop()
        if proof not in visited:
            visited.add(proof)
            pending.extend(deps[proof])
    require(all(str(body.with_suffix(".holproof")) in visited for body in bodies), "body outside program")


def substitute(root, destination, changed):
    destination.mkdir()
    old, new = str(root) + os.sep, str(destination) + os.sep
    for path in root.iterdir():
        if not path.is_file():
            continue
        output = destination / path.name
        if path.suffix == ".uses":
            rewritten = []
            for line in path.read_text().splitlines():
                require(line.endswith(".lib") and Path(line).is_absolute(), "expected absolute import")
                rewritten.append(new + line[len(old):] if line.startswith(old) else line)
            output.write_text("".join(entry + "\n" for entry in rewritten))
        elif path.suffix in (".lib", ".holproof") or path.name == "program.bin":
            shutil.copyfile(changed.get(path, path), output)
    for path, proof in changed.items():
        require(sha(destination / path.name) == sha(proof), "missing replacement")
        require(sha(destination / path.with_suffix(".lib").name) == sha(proof.with_suffix(".lib")),
                "different library for replacement")
    for name in ("program.bin", "program.holproof"):
        require(sha(root / name) == sha(destination / name), "different program after substitution")
    closed_program(destination, [destination / path.name for path in changed])


def recheck(record, args, idle, tmp, paths, tools, replacements):
    checked = record["replacements"] = []
    groups = {}
    for name, path in replacements.items():
        groups.setdefault(paths[name].parent, {})[name] = path
    for i, (root, versions) in enumerate(groups.items()):
        alternative = tmp / f"changed-{i}"
        files = {paths[name].with_suffix(".holproof"): version for name, version in versions.items()}
        require(len(files) == len(versions), "duplicate replacement")
        substitute(root, alternative, files)
        names = list(versions)
        bodies = {name: alternative / paths[name].name for name in names}
        checked.append(replay(stage=f"replacement-{i}", root=alternative, paths=bodies, names=names,
                              tools=tools, jobs=args.jobs, idle=idle, tmp=tmp))


def replay(stage, root, paths, names, tools, jobs, idle, tmp):
    idle.before(stage)
    log = tmp / f"verified-{stage}.log"
    folder = tmp / f"replay-{stage}"
    command = [sys.executable, "-I", "-B", tools["checkall.py"], "--py", "all", "--go", tools["pel-check"],
               "--jobs", str(jobs), "--log", folder, "--image", root / "program.holproof",
               "program_machine", root / "program.bin", root]
    row = D["measure"](command, env=environment(), cwd=ROOT, log=log)
    require(row["status"] == 0, "independent replay failed for " + names[0])
    message = log.read_text().strip().splitlines()[-1]
    D["budgeting"]["check_replay"](names[0], message, "all")
    print(", ".join(names), message, flush=True)
    return dict(cases=names, program=sha(root / "program.bin"), link=sha(root / "program.holproof"),
                bodies=checked_bodies(folder, paths, names), cost=row, replay=message)


def verify(record, args, idle, tmp, paths, tools):
    groups = {}
    for name, path in paths.items():
        groups.setdefault(path.parent, []).append(name)
    checks = record["verification"] = []
    for i, (root, names) in enumerate(groups.items()):
        if args.reprove:
            closed_program(root, [paths[n] for n in names])
        checks.append(replay(f"check-{i}", root, paths, names, tools, args.jobs, idle, tmp))


def successful(row):
    return (type(row["status"]) is int and row["status"] == 0 and
            all(type(row[k]) in (int, float) and math.isfinite(row[k]) and row[k] > 0 for k in METRICS)
            and row["peak_mib"] == max(row["maxrss_mib"], row["group_rss_mib"])
            and abs(row["user_s"] + row["system_s"] - row["cpu_s"]) < .000002)


def digest(value):
    return isinstance(value, str) and bool(re.fullmatch("[a-f0-9]{64}", value))


def validate_replay(report, inputs, proofs):
    names = report["cases"]
    require(names and len(names) == len(set(names)) and successful(report["cost"]), "failed program replay")
    D["budgeting"]["check_replay"](names[0], report["replay"], "all")
    require(report["bodies"].keys() == set(names), "replay coverage differs")
    for name in names:
        body = report["bodies"][name]
        require(name in inputs and name in proofs and body["proof"] == proofs[name]
                and digest(body["proof"]) and type(body["bytes"]) is int and body["bytes"] > 0
                and type(body["steps"]) is int and body["steps"] > 0, "different verified body")
        require(all(report[k] == inputs[name][k] for k in ("program", "link")), "replay covers another program")
    traces, steps, size = replay_work(report)
    require(traces >= len(names) and sum(b["steps"] for b in report["bodies"].values()) <= steps
            and sum(b["bytes"] for b in report["bodies"].values()) <= size, "missing body work")
    return names


def replay_work(report):
    return tuple(map(int, re.findall(r"\d+", report["replay"].split(" by check.go")[0])))


def compare_replays(previous, updated, changed):
    names = updated["cases"]
    require(set(names) == set(previous["cases"]) & changed.keys(), "mismatched replacement group")
    require((previous["program"], previous["link"]) == (updated["program"], updated["link"]),
            "linked image changed")
    expected = list(replay_work(previous))
    for name in names:
        old, new = (entry["bodies"][name] for entry in (previous, updated))
        expected[1] += new["steps"] - old["steps"]
        expected[2] += new["bytes"] - old["bytes"]
    require(tuple(expected) == replay_work(updated), "changed work outside replacement bodies")


def validate(record, retained=False):
    count = record["count"]
    reprove = record["schema"] == "pel-search-replay-1"
    require(reprove == ("replacements" in record), "inconsistent replacement mode")
    require((record["schema"] == "pel-search-3" or reprove) and record["passed"] is True
            and type(count) is int and 2 <= count <= 32 and count % 2 == 0, "incomplete comparison")
    require(set(record["tools"]) == {*LANES, "pel-check", "check.py", "checkall.py"}
            and record["tools"]["before"] != record["tools"]["after"], "different producers required")
    require(record["cases"] and record["cases"].keys() == record["inputs"].keys(), "case coverage")
    require(all(digest(x) for x in record["tools"].values()), "invalid tool digest")
    if "preparation" in record:
        preparation(record)
    verified, stages = [], []
    originals = {k: v["files"][".holproof"] for k, v in record["inputs"].items()}
    changed = {}
    for i, report in enumerate(record["verification"]):
        stages.append(f"check-{i}")
        names = validate_replay(report, record["inputs"], originals)
        for name in names:
            require(report["bodies"][name]["bytes"] == record["inputs"][name]["bytes"], "wrong original size")
        verified.extend(names)
    require(sorted(verified) == sorted(record["cases"]), "missing or duplicate replays")
    for name, data in record["cases"].items():
        rows = data["trials"]
        require(len(rows) == count and data["median"] == summary(rows), "invalid medians")
        ref = record["inputs"][name]
        require(ref["bytes"] > 0 and ref["dependencies"] and set(ref["files"]) == set(FILES), "missing input")
        require(ref["sources"] and ref["name"].endswith("_body.thy")
                and all(digest(d) for d in [*ref["files"].values(), *ref["sources"].values(), ref["places"],
                                             ref["program"], ref["link"]])
                and all(k.endswith(".lib") and digest(a) and digest(b) for k, a, b in ref["dependencies"]),
                "invalid fingerprints")
        for i, pair in enumerate(rows):
            require(list(pair) == list(LANES if i % 2 == 0 else reversed(LANES)), "unbalanced trials")
            for lane, row in pair.items():
                stages.append(f"{name}-{i}/{lane}")
                require(successful(row), "bad measurement")
                expected = {k: ref["files"][k] for k in (".lib", ".holproof")}
                if lane == "after" and reprove:
                    proof = rows[0][lane]["outputs"][".holproof"]
                    if proof != originals[name]:
                        changed[name] = proof
                        expected[".holproof"] = proof
                require(row["outputs"] == expected, "different proof")
                if reprove:
                    size = rows[0][lane]["proof_bytes"] if lane == "after" and name in changed else ref["bytes"]
                    require(type(row["proof_bytes"]) is int and row["proof_bytes"] == size, "different proof size")
        require(("profile" in data) == reprove, "inconsistent profile mode")
        if reprove:
            validate_profile(data["profile"], rows)
            stages.extend(f"profile-{name}/{lane}" for lane in LANES)
    if reprove:
        checked = []
        by_name = {k: entry for entry in record["verification"] for k in entry["cases"]}
        for i, report in enumerate(record["replacements"]):
            stages.append(f"replacement-{i}")
            checked.extend(validate_replay(report, record["inputs"], changed))
            compare_replays(by_name[report["cases"][0]], report, changed)
            for name in report["cases"]:
                size = record["cases"][name]["trials"][0]["after"]["proof_bytes"]
                require(report["bodies"][name]["bytes"] == size, "wrong replacement size")
        require(sorted(checked) == sorted(changed), "missing or duplicate replacement replays")
    if retained:
        require("idle" in record and count >= 4, "expected complete idle controls")
    if "idle" in record:
        runpy.run_path(str(ROOT / "hol/runbudget.py"))["check_pauses"](record["idle"], stages)


def run(record, args, idle, tmp):
    paths = {}
    for value in args.case:
        name, sep, value = value.partition("=")
        require(sep and re.fullmatch("[a-zA-Z0-9_-]+", name) and name not in paths, "expected unique NAME=PATH")
        paths[name] = Path(value).resolve(strict=True)
    tools = {k: getattr(args, k).resolve(strict=True) for k in LANES}
    tools.update({"pel-check": args.go.resolve(strict=True), "check.py": ROOT / "hol/check.py", "checkall.py": ROOT / "hol/checkall.py"})
    record["tools"] = {k: sha(v) for k, v in tools.items()}
    if args.standard:
        require(not paths.keys() & (SUITE.keys() | exports(args.export).keys()), "redefined standard case")
        paths.update(prepare(record, tmp, args.standard.resolve(strict=True), args.export))
    else:
        require(not args.export, "--export requires --standard")
    require(paths, "specify --standard or --case")
    record["inputs"] = {k: fingerprint(p) for k, p in paths.items()}
    verify(record, args, idle, tmp, paths, tools)
    replacements = {}
    for name, path in paths.items():
        rows = []
        for i in range(args.count):
            pair = {}
            for lane in (LANES if i % 2 == 0 else reversed(LANES)):
                stage = f"{name}-{i}/{lane}"
                place = tmp / stage
                place.mkdir(parents=True)
                idle.before(stage)
                ref = record["inputs"][name]
                replace = args.reprove and lane == "after"
                pair[lane] = one(tools[lane], path, place, ref, reprove=replace)
                if replace and i == 0 and pair[lane]["outputs"][".holproof"] != ref["files"][".holproof"]:
                    replacements[name] = place / "result.holproof"
            rows.append(pair)
        values = summary(rows)
        record["cases"][name] = dict(trials=rows, median=values)
        print(name, values, flush=True)
        if args.reprove:
            record["cases"][name]["profile"] = profile_case(name, path, ref, tools, tmp, idle)
    if args.reprove:
        recheck(record, args, idle, tmp, paths, tools, replacements)
    require(record["inputs"] == {k: fingerprint(p) for k, p in paths.items()}
            and record["tools"] == {k: sha(p) for k, p in tools.items()}, "input changed during comparison")


def main():
    parser = argparse.ArgumentParser(description="Compare fresh searches on previously verified machine-code proof inputs.")
    parser.add_argument("output", type=Path)
    for name in (*LANES, "go"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--count", type=int, default=4)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--standard", type=Path, metavar="BEFORE_BIN")
    parser.add_argument("--reprove", action="store_true", help="replay changed proofs under identical libraries and linked bytes")
    parser.add_argument("--case", action="append", default=[], metavar="NAME=BODY")
    parser.add_argument("--export", action="append", default=[], metavar="NAME=LIBRARY/EXPORT/FUNCTION")
    args, idle = W["options"](parser)
    require(2 <= args.count <= 32 and args.count % 2 == 0 and args.jobs >= 1, "invalid trial settings")
    output = args.output.resolve()
    output.mkdir(parents=True)
    schema = "pel-search-replay-1" if args.reprove else "pel-search-3"
    record = dict(schema=schema, system=platform.system(), machine=platform.machine(), cpus=os.cpu_count(),
                  count=args.count, cases={}, passed=False)
    try:
        with W["workspace"](output, record, True) as tmp:
            run(record, args, idle, tmp)
        idle.record(record)
        validate(dict(record, passed=True))
        record["passed"] = True
    finally:
        idle.record(record)
        (output / "result.json").write_text(json.dumps(record, indent=2, allow_nan=False) + "\n")


if __name__ == "__main__":
    main()
