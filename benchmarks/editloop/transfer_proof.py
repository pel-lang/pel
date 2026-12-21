import argparse
import json
import math
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
RECORD = ROOT / "hol/fixtures/transfers.json"
STEPS = ROOT / "prover/theories/transfersteps.thy"
POLICY = ROOT / "hol/clients/entries.policy"
WORK = runpy.run_path(str(ROOT / "hol/benchwork.py"))
TOOLS = runpy.run_path(str(ROOT / "hol/fieldcheck.py"))
CHECK = runpy.run_path(str(ROOT / "hol/loopbudget.py"))["check_replay"]
measure = runpy.run_path(str(ROOT / "hol/measure.py"))["measure"]
require, sha = TOOLS["require"], TOOLS["sha"]
MODES = ("initial", "bytes", "points")
SCHEMA = "pel-transfer-proof-1"


def functions(quick):
    return [op + suffix for suffix in (("wire",) if quick else ("wire", "item"))
            for op in ("get", "set", "push")]


def inputs():
    files = [Path(__file__).resolve(), STEPS, STEPS.with_name("loadsteps.thy"), POLICY, RECORD, ROOT / "lib/copy_from.pel",
             *(ROOT / "hol" / n for n in ("checkall.py", "check.py", "measure.py", "benchwork.py"))]
    for project in ("entries", "slots"):
        folder = ROOT / "examples" / project
        files.extend(p for p in folder.iterdir() if p.suffix in (".json", ".toml", ".pel", ".peli"))
    return {p.relative_to(ROOT).as_posix(): sha(p) for p in files}


def prepare(root, tools, env):
    for project in ("entries", "slots"):
        shutil.copytree(ROOT / "examples" / project, root / project, ignore=shutil.ignore_patterns("build"))
    built = json.loads(subprocess.check_output(
        [tools / "pel", "build", "--lib", root / "entries", "--policy", POLICY, "-o", root / "kit",
         "--jobs", "1", "--json"], cwd=root, env=env))
    require(built["verified"] and built["policy_sha256"] == sha(POLICY), "unverified transfer input")
    paths = {p.parent.name: p for p in (root / "entries").glob("build/library-1/*/*/build")}
    for name, folder in paths.items():
        require(sha(folder / "program.bin") == built["body_sha256"]["entries_" + name], "wrong original image")
    return paths


def deps(src):
    return [Path(x) for x in src.with_suffix(".uses").read_text().splitlines()]


def listing(out, libraries):
    out.with_suffix(".uses").write_text("".join(str(p) + "\n" for p in libraries))


def compile_theory(prover, out, libraries):
    return [prover, *[x for f in libraries for x in ("--use", f)],
            "--save", out.with_suffix(".lib"), out, "--export", out.with_suffix(".holproof")]


def rules(root, prover, source, env, baseline, expected):
    live, = [p for p in deps(source / "combined_entry_body.lib") if p.name == "transfersteps.lib"]
    require(sha(live.with_suffix(".thy")) == sha(STEPS), "different transfer theory in tool")
    load, = [p for p in deps(live) if p.name == "loadsteps.lib"]
    require(sha(load.with_suffix(".thy")) == sha(STEPS.with_name("loadsteps.thy")), "different load rules in tool")
    place = root / "rules"
    place.mkdir()
    theory = place / "transfersteps.thy"
    shutil.copyfile(baseline, theory)
    require(sha(theory) == expected and expected != sha(STEPS), "wrong baseline transfer rules")
    uses = [p for p in deps(live) if p.name != "withinsteps.lib"]
    listing(theory, uses)
    subprocess.run(compile_theory(prover, theory, uses), env=env, cwd=place, check=True, stdout=subprocess.PIPE)
    return dict(initial=theory.with_suffix(".lib"), bytes=live, points=live)


def script(source, mode):
    early = "{ unfold [pel_combined_entry_ensures_def, diff_cancel]; simp [UPDATE_def, sq_at_put_if, sq_len_put]; conjs >> { assumption | arith | { intro; repeat { apply transfer_point"
    original = "{ unfold [pel_combined_entry_ensures_def]; simp [UPDATE_def, sq_at_put_if, sq_len_put];"
    require(source.count(early) == 1, "missing conditional access proof")
    i = source.index(early)
    j = source.index(original, i)
    return source if mode == "points" else source[:i] + source[j:]


def prove(name, folder, place, steps, mode, prover, env):
    place.mkdir(parents=True)
    body = place / "combined_entry_body.thy"
    template = (folder / body.name).read_text()
    body.write_text(script(template, mode))
    files = (body, place / "combined_entry_facts.thy", place / "program.thy")
    local = {p.with_suffix(".lib").name: p.with_suffix(".lib") for p in files if p.name != "program.thy"}
    local[steps.name] = steps
    for p in files:
        listing(p, [local.get(f.name, f) for f in deps(folder / p.name)])
        if p != body:
            shutil.copyfile((folder / p.name).with_suffix(".holproof"), p.with_suffix(".holproof"))
    cost = measure(compile_theory(prover, body, deps(body)), log=place / "prover.log", env=env, cwd=place)
    if cost["status"] != 0:
        detail = (place / "prover.log").read_text(errors="replace")[:480]
        raise ValueError(f"failed to prove {name} in {mode} ({detail})")
    trace = body.with_suffix(".holproof")
    image = folder / "program.bin"
    print(name, mode, cost["wall_s"], cost["cpu_s"], cost["maxrss_mib"], trace.stat().st_size, flush=True)
    return dict(cost=cost, face=sha(folder / "main_face.thy"), machine=sha(image),
                code=sha(folder / "combined_entry_code.thy"), body=sha(body), proof=sha(trace),
                proof_bytes=trace.stat().st_size, link=sha(place / "program.holproof"),
                linked_bytes=image.stat().st_size)


def check(root, mode, paths, data, tools, env):
    command = [sys.executable, "-IB", ROOT / "hol/checkall.py", "--go", tools / "pel-check",
               "--py", "all", "--log", root / (mode + "-logs"), "--jobs", "1"]
    for name in data["bodies"]:
        command.extend(["--image", root / mode / name / "program.holproof", "program_machine", paths[name] / "program.bin"])
    out = subprocess.check_output([*command, root / mode], cwd=root, env=env, text=True)
    summary = out.strip().splitlines()[-1]
    CHECK(mode, summary, "all")
    return summary


def summary(bodies):
    costs = [x["cost"] for x in bodies.values()]
    return dict(wall_s=round(sum(c["wall_s"] for c in costs), 6),
                cpu_s=round(sum(c["cpu_s"] for c in costs), 6),
                peak_mib=max(c["maxrss_mib"] for c in costs),
                bytes=sum(x["proof_bytes"] for x in bodies.values()), proofs=len(costs))


def run(root, tools, quick, env, idle, baseline, expected):
    paths = prepare(root, tools, env)
    steps = rules(root, tools / "pel-prover", paths["getwire"], env, baseline, expected)
    result = dict(schema=SCHEMA, inputs=inputs(), quick=quick, modes={}, tools={
        name: sha(tools / name) for name in ("pel", "pel-prover", "pel-check")})
    for mode in MODES:
        idle.before("transfer " + mode)
        bodies = {}
        for name in functions(quick):
            bodies[name] = prove(name, paths[name], root / mode / name, steps[mode], mode, tools / "pel-prover", env)
        row = dict(bodies=bodies, rules=sha(steps[mode].with_suffix(".thy")), totals=summary(bodies))
        row["independent"] = check(root, mode, paths, row, tools, env)
        result["modes"][mode] = row
    idle.record(result)
    return result


def validate(data, expected, retained=False):
    quick = data["quick"]
    require(data["schema"] == SCHEMA and type(quick) is bool and (not retained or not quick)
            and data["inputs"] == inputs() and data["tools"].keys() == {"pel", "pel-check", "pel-prover"}
            and all(re.fullmatch("[0-9a-f]{64}", s) for s in data["tools"].values()), "different proof inputs")
    batches = data["modes"]
    require(re.fullmatch("[0-9a-f]{64}", expected) and expected != sha(STEPS)
            and set(batches) == set(MODES) and batches["initial"]["rules"] == expected
            and batches["bytes"]["rules"] == batches["points"]["rules"] == sha(STEPS), "wrong proof controls")
    for mode, batch in batches.items():
        CHECK(mode, batch["independent"], "all")
        require(batch["bodies"].keys() == set(functions(quick)), "partial proof workload")
        for name, body in batch["bodies"].items():
            cost = body["cost"]
            require(cost["status"] == 0 and all(math.isfinite(cost[k]) and cost[k] > 0 for k in
                    ("wall_s", "cpu_s", "maxrss_mib")) and body["proof_bytes"] > 0 and body["linked_bytes"] > 0
                    and all(re.fullmatch("[0-9a-f]{64}", body[k]) for k in ("code", "body", "machine", "link", "face", "proof")),
                    "invalid measurements for " + name)
        require(summary(batch["bodies"]) == batch["totals"], "incorrect proof cost")
    evidence = json.loads(RECORD.read_bytes())["transfers"]["entries"]["verified"]
    for name in functions(quick):
        a, b, c = [batches[mode]["bodies"][name] for mode in MODES]
        require(all(a[k] == b[k] == c[k] for k in ("code", "machine", "link", "face", "linked_bytes"))
                and a["body"] == b["body"] != c["body"]
                and len({a["proof"], b["proof"], c["proof"]}) == 3, "changed code or repeated proof")
        if retained:
            symbol = "entries_" + name
            record = evidence["functions"][symbol]
            require(c["machine"] == evidence["code"][symbol] and c["link"] == record["proofs"]["program"]
                    and c["proof"] == record["proofs"]["combined_entry_body"]
                    and c["proof_bytes"] == record["bodies"]["combined_entry_body"]
                    and c["linked_bytes"] == record["bytes"], "different retained transfer proof")
    return {mode: batch["totals"] for mode, batch in batches.items()}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("--bin", type=Path, required=True)
    parser.add_argument("--baseline", type=Path, required=True, help="reference transfersteps.thy")
    parser.add_argument("--expect", required=True, help="SHA-256 of the reference theory")
    parser.add_argument("--quick", action="store_true")
    parser.add_argument("--keep-work", action="store_true")
    args, idle = WORK["options"](parser)
    require(sha(args.baseline) == args.expect and args.expect != sha(STEPS), "wrong baseline transfer rules")
    output = args.output.resolve()
    output.mkdir(parents=True)
    env = {k: v for k, v in os.environ.items() if not k.startswith("PEL_")}
    env.update(PEL_OPT="guided", PEL_FACTS="transfer", PEL_FAST="1", PEL_JOBS="1", RUST_MIN_STACK="67108864")
    data = {}
    with WORK["workspace"](output, data, not args.keep_work) as root:
        env["PEL_CACHE"] = str(root / "cache")
        data.update(run(root, args.bin.resolve(), args.quick, env, idle, args.baseline.resolve(), args.expect))
    print(validate(data, args.expect), flush=True)
    (output / "result.json").write_text(json.dumps(data, sort_keys=True, indent=2) + "\n")


if __name__ == "__main__":
    main()
