import argparse
import hashlib
import json
import os
from pathlib import Path
import runpy
import statistics
import sys


ROOT = Path(__file__).resolve().parents[2]
D = runpy.run_path(str(ROOT / "hol/devloop.py"))
W = runpy.run_path(str(ROOT / "hol/benchwork.py"))
require = D["require"]
CASES = ("integerlib/accum", "integerlib/join", "branchlib/clip", "wordlib/get", "wordlib/put", "calllib/byte_pair")
LANES = ("before", "after")
METRICS = ("wall_s", "cpu_s", "peak_mib", "maxrss_mib", "link_overlap_s")


def inputs(name):
    src = ROOT / "examples" / (name + ".pel")
    main = D["replaced"](src.read_text(), "fn " + src.stem + "(", "fn main(")
    files = {"main.pel": main.encode()}
    if name == "calllib/byte_pair":
        files["get_byte.pel"] = (src.parent / "get_byte.pel").read_bytes()
    driver = 'path = "driver"\n' if src.parent.name in ("wordlib", "calllib") else ""
    files["pel.toml"] = (driver + 'exact = true\n\ntarget = "function"\n').encode()
    return files


def fixture(project, name):
    project.mkdir()
    for path, data in inputs(name).items():
        (project / path).write_bytes(data)


def overlap(profile):
    spans = {}
    for text in profile.read_text().splitlines():
        row = text.split("\t")
        if row[0] != "prover" or Path(row[1]).parent.name != "build":
            continue
        name = Path(row[1]).stem
        if name == "program" or name.endswith(("_facts", "_steps")):
            require(name not in spans and row[-1] == "ok", "unexpected proof " + name)
            start, elapsed = map(float, row[2:4])
            spans[name] = (start, start + elapsed)
    a, b = spans.pop("program")
    require("main_facts" in spans and b > a, "missing link or uniqueness proof")
    return round(max(0, max(min(b, y) - max(a, x) for x, y in spans.values())), 3)


def build(tools, project, label, env, interval):
    profile = project.parent / (label + ".tsv")
    log = project.parent / (label + ".log")
    row = D["measure"]([tools / "pel", "build", project], log=log, env=env | dict(PEL_PROFILE=str(profile)),
                       cwd=ROOT, interval=interval)
    if row["status"] != 0:
        raise ValueError(f"build failed at {label}\n" + log.read_text()[-720:])
    row.update(D["artifact"](project, shape="arm64"), sources=D["sources"](project))
    row.update(D["profile"](profile, log.read_text()))
    return row


def proposals(profile):
    data = {}
    for line in profile.read_text().splitlines():
        fields = line.split("\t")
        if fields[0] == "proposal":
            _, name, kind, size = fields
            require(name not in data and int(size) > 0, "invalid proposal")
            data[name] = dict(kind=kind, instructions=int(size))
    return data


def confirm_proposals(case, pair):
    first, last = (pair[k]["build"] for k in LANES)
    bodies = set(first["bodies"]["searched"])
    require(bodies and first["proposals"].keys() == last["proposals"].keys() == bodies,
            "missing proposals in " + case)
    drafts = {name + "_draft" for name in bodies}
    original = {name: row["instructions"] for name, row in first["proposals"].items()}
    for lane, expected in zip(LANES, ("theory", "native")):
        fresh = pair[lane]["build"]
        restored = pair[lane]["repeat"]
        require(fresh["proposals"] == restored["proposals"] ==
                {name: dict(kind=expected, instructions=n) for name, n in original.items()}
                and all(type(n) is int and n > 0 for n in original.values()), "different proposals in " + case)
        require(not drafts.intersection(fresh["proof_sha256"]), "intermediate proof in output")
        for phase in (fresh, restored):
            D["budgeting"]["check_counts"]("proofs", phase["proofs"])
            require(phase["proofs"]["count"] == fresh["proofs"]["count"], "different requests on repeat")
    a, b = (data["proofs"] for data in (first, last))
    require(not drafts.intersection(b["searched"])
            and sorted(a["searched"]) == sorted([*b["searched"], *drafts])
            and a["count"] == b["count"] + len(drafts) and a["hits"] == b["hits"] == 0
            and first["prover_processes"] == last["prover_processes"] + len(drafts),
            "changed proof work beyond instruction proposals in " + case)


def tool_pair(a, b, mode):
    names = set(D["TOOLS"])
    require(set(a["tools"]) == set(b["tools"]) == names and a["replay_tools"] == b["replay_tools"]
            and set(a["replay_tools"]) == {"check.py", "checkall.py", "guard.py"}
            and {k for k in names if a["tools"][k] != b["tools"][k]} == (set() if mode else {"pel"}),
            "unexpected tool change")


def one(tools, directory, case, interval, preview=None):
    project = directory / "project"
    fixture(project, case)
    env = {k: v for k, v in os.environ.items() if not k.startswith("PEL_")}
    env.update(PEL_JOBS="2", PEL_CACHE=str(directory.parent / "cache"), PEL_OPT="integer",
               PEL_FAST="1", PEL_OLD="0", PEL_NO_DIAGNOSE="1")
    if preview:
        env["PEL_PREVIEW"] = preview
    entries = Path(env["PEL_CACHE"]) / "proofs-v1"
    if entries.is_dir():
        entries.rename(directory / "prior")
    fresh = build(tools, project, "build", env, interval)
    fresh["link_overlap_s"] = overlap(directory / "build.tsv")
    repeat = build(tools, project, "repeat", env | dict(PEL_NO_SEARCH="1"), interval)
    if preview:
        fresh["proposals"] = proposals(directory / "build.tsv")
        repeat["proposals"] = proposals(directory / "repeat.tsv")
    require(repeat["prover_processes"] == 0 and repeat["proofs"]["rate"] == repeat["auxiliary"]["rate"] == 1,
            "repeated build missed the proof cache")
    require(all(fresh[k] == repeat[k] for k in ("sources", "code", "proof_sha256")), "different repeated build")
    return dict(build=fresh, repeat=repeat)


def summary(rows):
    return {lane: {step: {k: statistics.median(row[lane][step][k] for row in rows)
                          for k in METRICS if k in rows[0][lane][step]}
                   for step in ("build", "repeat")} for lane in LANES}


def validate_case(case, rows, preview=False):
    first = rows[0]["before"]["build"]
    for index, row in enumerate(rows):
        if preview:
            confirm_proposals(case, row)
        require(list(row) == list(LANES if index % 2 == 0 else reversed(LANES)), "unbalanced comparison")
        for lane in LANES:
            for key in ("build", "repeat"):
                data = row[lane][key]
                ref = rows[0][lane]["build"] if preview else first
                require(data["status"] == 0 and all(first[k] == data[k] for k in ("sources", "code", "proof_sha256")),
                        "different code or proof in " + case)
                for name in ("proofs", "bodies", "auxiliary"):
                    D["budgeting"]["check_counts"](name, data[name])
                    require(data[name]["rate"] == 1 if key == "repeat" else data[name] == ref[name], f"work differs in {case} {key} {name}")
                if key == "repeat":
                    require(data["prover_processes"] == 0, "unexpected prover during replay")
                elif lane == "after" and first["bodies"]["count"] == 1:
                    require(data["link_overlap_s"] <= 0.001, "overlap in a single unit")


def validate(result, *, retained=False):
    count, interval = result["count"], result["interval"]
    preview = result["schema"] == "pel-proposal-cost-1"
    require((preview or result["schema"] == "pel-link-cost-1") and result["passed"] is True
            and type(count) is int and 2 <= count <= 32 and count % 2 == 0
            and type(interval) in (int, float) and .001 <= interval <= .1, "invalid comparison")
    require(set(result["cases"]) == set(CASES) and all(set(result[k]) == set(LANES)
            for k in ("warmup", "kits", "checks")), "missing lane or case")
    a, b = (result["kits"][lane] for lane in LANES)
    tool_pair(a, b, preview)
    for lane in LANES:
        check = result["checks"][lane]
        D["budgeting"]["check_replay"](lane, check["replay"], "all")
        require(check["process"]["status"] == 0 and check["replay"] == result["checks"]["before"]["replay"]
                and set(result["warmup"][lane]) == set(CASES), "different replay or warmup")
    stages = []
    for case in CASES:
        data = result["cases"][case]
        rows, name = data["trials"], Path(case).name
        require(len(rows) == count, "wrong trial count")
        validate_case(case, rows, preview)
        require(summary(rows) == data["summary"], "incorrect medians")
        ref = rows[0]["before"]["build"]
        sources = {p: hashlib.sha256(data).hexdigest() for p, data in inputs(case).items()}
        require(ref["code"].keys() == {"arm64-function"} and ref["proof_sha256"] and ref["sources"] == sources
                and ref["bodies"]["count"] > 0 and ref["proofs"]["hits"] == ref["auxiliary"]["hits"] == 0,
                "expected fresh proofs")
        if preview:
            warmup = {lane: result["warmup"][lane][case] for lane in LANES}
            for lane in LANES:
                require(warmup[lane]["repeat"]["prover_processes"] == 0, "warmup repeat required proof search")
        for lane in LANES:
            ref = rows[0][lane]["build"]
            stages.append("warm-" + name + "/" + lane)
            for step in ("build", "repeat"):
                warm = result["warmup"][lane][case][step]
                if preview:
                    require(warm["proposals"] == ref["proposals"], "different warmup proposals")
                require(warm["status"] == 0 and all(warm[k] == ref[k] for k in ("code", "proof_sha256", "sources")),
                        "different results during warmup")
            for i, row in enumerate(rows):
                stages.append(f"{name}-{i}/{lane}")
                pair = row[lane]
                for step in ("build", "repeat"):
                    r = pair[step]
                    if preview:
                        require(r["proposals"] == ref["proposals"], "inconsistent proposals")
                    require(r["sample_interval_s"] == interval and r["peak_mib"] == max(r["group_rss_mib"], r["maxrss_mib"])
                            and all(type(r[k]) in (int, float) and 0 <= r[k] < float("inf")
                                    for k in METRICS if k != "link_overlap_s"), "invalid measurement")
                    require(all(r[k]["count"] == ref[k]["count"] for k in ("proofs", "bodies", "auxiliary")),
                            "request count changed")
                require(0 <= pair["build"]["link_overlap_s"] <= pair["build"]["wall_s"]
                        and pair["build"]["prover_processes"] == ref["proofs"]["count"] + ref["auxiliary"]["count"],
                        "different prover work")
    if retained:
        require(count >= 6 and interval == .005 and "idle" in result, "missing full comparison")
    if "idle" in result:
        stages.extend("check/" + lane for lane in LANES)
        runpy.run_path(str(ROOT / "hol/runbudget.py"))["check_pauses"](result["idle"], stages)


def run(args, idle, folder, result):
    preview = args.proposals is not None
    modes = dict(before="theory", after="native") if preview else {}
    bins = {k: (args.proposals or getattr(args, k)).resolve(strict=True) for k in LANES}
    result["kits"] = {k: D["identity"](v) for k, v in bins.items()}
    a, b = result["kits"].values()
    tool_pair(a, b, preview)
    for lane in LANES:
        (folder / lane).mkdir()
    result["warmup"] = {}
    for lane in LANES:
        warm = result["warmup"][lane] = {}
        for case in CASES:
            section = "warm-" + Path(case).name
            place = folder / lane / section
            place.mkdir()
            idle.before(section + "/" + lane)
            warm[case] = one(bins[lane], place, case, args.interval, modes.get(lane))
    roots = {k: [] for k in LANES}
    for case in CASES:
        name = Path(case).name
        rows = []
        for i in range(args.count):
            row = {}
            for lane in (LANES if i % 2 == 0 else reversed(LANES)):
                section = f"{name}-{i}"
                place = folder / lane / section
                place.mkdir()
                idle.before(section + "/" + lane)
                row[lane] = one(bins[lane], place, case, args.interval, modes.get(lane))
                if i == 0:
                    roots[lane].append(place / "project/build")
            rows.append(row)
        validate_case(case, rows, preview)
        for lane in LANES:
            initial = result["warmup"][lane][case]["build"]
            require(all(initial[k] == rows[0][lane]["build"][k] for k in ("sources", "code", "proof_sha256")),
                    "different outputs after warming the model")
        result["cases"][case] = dict(trials=rows, summary=summary(rows))
        print(case, *(result["cases"][case]["summary"][k]["build"] for k in LANES), flush=True)
    for lane, tools in bins.items():
        idle.before("check/" + lane)
        place = folder / lane
        trial = D["Trial"](place / "replay", tools, 2, {})
        cmd = (sys.executable, "-I", "-B", trial.checkers / "checkall.py", "--go", tools / "pel-check",
               "--py", "all", "--jobs", "2", "--log", place / "verified", *roots[lane])
        replay = trial.run("all", *cmd).strip().splitlines()[-1]
        D["budgeting"]["check_replay"](lane, replay, "all")
        result.setdefault("checks", {})[lane] = dict(replay=replay, process=trial.rows["all"])
    require(result["checks"]["before"]["replay"] == result["checks"]["after"]["replay"]
            and result["kits"] == {k: D["identity"](v) for k, v in bins.items()}, "different proof replay or kits")


def main():
    parser = argparse.ArgumentParser(description="Measure proof overlap, peak RSS and elapsed time on fresh and repeated builds.")
    parser.add_argument("output", type=Path)
    for lane in LANES:
        parser.add_argument("--" + lane, type=Path)
    parser.add_argument("--proposals", type=Path, metavar="BIN", help="compare theory and compiler instruction proposals using one kit")
    parser.add_argument("--interval", type=float, default=.005)
    parser.add_argument("--count", type=int, default=6)
    args, idle = W["options"](parser)
    if not all((getattr(args, k) is None) == (args.proposals is not None) for k in LANES):
        parser.error("use --before and --after together or --proposals alone")
    require(0.001 <= args.interval <= 0.1 and 2 <= args.count <= 32 and args.count % 2 == 0, "invalid settings")
    folder = args.output.resolve()
    folder.mkdir(parents=True)
    schema = "pel-proposal-cost-1" if args.proposals else "pel-link-cost-1"
    result = dict(schema=schema, count=args.count, interval=args.interval, cases={}, passed=False)
    try:
        with W["workspace"](folder, result, True) as tmp:
            run(args, idle, tmp, result)
        idle.record(result)
        validate(dict(result, passed=True))
        result["passed"] = True
    finally:
        idle.record(result)
        (folder / "result.json").write_text(json.dumps(result, indent=2, allow_nan=False) + "\n")


if __name__ == "__main__":
    main()
