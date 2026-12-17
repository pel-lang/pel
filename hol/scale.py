import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import runpy
import sys

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "examples/checker"
PY = (sys.executable, "-I", "-B")
measure = runpy.run_path(str(ROOT / "hol/measure.py"))["measure"]
budgeting = runpy.run_path(str(ROOT / "hol/loopbudget.py"))


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(path):
    digest = hashlib.sha256()
    with path.open("rb") as f:
        for block in iter(lambda: f.read(1 << 20), b""):
            digest.update(block)
    return digest.hexdigest()


def scripts(build):
    sizes = {}
    count = total = 0
    for f in build.glob("*.goals/*.script"):
        st = f.stat()
        total += st.st_size
        sizes[st.st_dev, st.st_ino] = st.st_size
        count += 1
    return dict(files=count, distinct_files=len(sizes), apparent_bytes=total, stored_bytes=sum(sizes.values()))


def profile(path, log):
    rows = [line.split("\t") for line in path.read_text().splitlines()]
    stages = [(r[1], float(r[2])) for r in rows if r[0] == "stage"]
    runs = [(r[1], float(r[3]), r[4]) for r in rows if r[0] == "run"]
    proof = budgeting["counts"](runs)
    other = budgeting["counts"]([(r[1], float(r[3]), r[4]) for r in rows if r[0] == "aux"])
    peak = re.search(r"guard: peak (\d+) MB", log)
    require(stages and stages[0][0] == "start" and stages[-1][0] == "end" and peak,
            f"incomplete build profile in {path}")
    bodies = [(name[:-5], status) for name, _, status in runs if name.endswith("_body")]
    proposals = [r for r in rows if r[0] == "proposal"]
    require(all(len(r) == 4 for r in proposals) and len({r[1] for r in proposals}) == len(proposals),
            "duplicate or malformed instruction proposal")
    return dict(peak_mb=int(peak[1]),
                proposals={r[1]: int(r[3]) for r in sorted(proposals)},
                proposal_methods=sorted({r[2] for r in proposals}),
                draft_runs=sum(n.endswith("_draft") for n, _, _ in runs),
                proof_requests=proof["count"], proof_hits=proof["hits"],
                link_groups={n: s for n, _, s in runs if re.fullmatch(r"program_(pack\d+|support)", n)},
                auxiliary_requests=other["count"], auxiliary_hits=other["hits"],
                shared_bodies=sorted(n for n, s in bodies if s == "shared"),
                rebindings=budgeting["rebindings"](rows),
                prover_processes=sum(r[0] == "prover" for r in rows),
                seconds={end: round(b - a, 3) for (_, a), (end, b) in zip(stages, stages[1:])},
                slowest=sorted(runs, key=lambda r: -r[1])[:10],
                proved_bodies=sorted(n for n, s in bodies if s == "proved"),
                reused_bodies=sorted(n for n, s in bodies if s in budgeting["HITS"]),
                timeouts=[n for n, s in bodies if s == "timeout"],
                failed_attempts=[n for n, s in bodies if s in ("failed", "timeout")])


def replay_summary(text, crosscheck, complete=False):
    line = text.strip().splitlines()[-1]
    match = re.fullmatch(r"checked: (\d+) traces, (\d+) inferences, \d+ bytes by check.go; "
                         r"(\d+) traces, (\d+) inferences, \d+ bytes by check.py; unchecked: 0", line)
    require(match and min(int(x) for x in match.groups()[:4 if crosscheck else 2]) > 0,
            "incomplete independent replay")
    if complete:
        counts = re.findall(r"(\d+) traces, (\d+) inferences, (\d+) bytes", line)
        require(len(counts) == 2 and counts[0] == counts[1] and int(counts[0][2]) > 0, "whole-project replays differ")
    return line


def agreement(text):
    require(text.count("differences 0") == 2 and text.count("mutations 300") == 2 and
            len(re.findall(r"^b\w+ .* accepted \d+, pel-check \d+ steps$", text, re.M)) >= 5,
            "missing checker comparisons")
    return text.splitlines()


def check(work, tools, jobs, result, strict=False, idle=None):
    project = work / "checker"
    project.mkdir()
    for path in sorted(SOURCE.iterdir()):
        if path.suffix in (".pel", ".peli") or path.name == "pel.toml":
            shutil.copyfile(path, project / path.name)
    result["sources"] = {p.name: sha(p) for p in sorted(project.iterdir())}
    result["tools"] = {p: sha(tools / p) for p in ("pel", "pel-prover", "pel-check")}
    env = {k: v for k, v in os.environ.items() if not k.startswith("PEL_")}
    env.update(PEL_CACHE=str(work / "cache"), PEL_JOBS=str(jobs))
    if "reuse_regs" in result:
        env["PEL_REUSE_REGS"] = result["reuse_regs"]

    def run(name, *cmd, reject=None, **settings):
        if idle is not None:
            idle.before(name)
        log = work / (name + ".log")
        print(f"Running {name}", flush=True)
        metrics = measure(cmd, cwd=ROOT, env=env | settings, log=log, timeout=14400, interval=0.1)
        result.setdefault("measurements", {})[name] = metrics
        status = metrics["status"]
        elapsed = round(metrics["wall_s"], 3)
        result["seconds"][name] = elapsed
        text = log.read_text()
        if reject is None:
            require(status == 0, f"{name} failed with status {status}, see {log}")
        else:
            require(status == 1 and reject in text, f"{name} did not reject the changed source, see {log}")
        print(f"Passed {name} in {elapsed} s", flush=True)
        return text

    build = project / "build"
    command = (*PY, "hol/guard.py", tools / "pel", "build", project)
    profiles = result["profiles"] = {}

    def compile_project(name, **settings):
        path = work / f"{name}.tsv"
        log = run(name, *command, PEL_PROFILE=str(path), **settings)
        row = profiles[name] = profile(path, log)
        if strict:
            budgeting["check_proposals"](row, budgeting["scale_bodies"](row, len(row["proposals"])))
            require(not any(build.glob("*_draft.*")), "unexpected draft library")
        print(f"  hits {row['proof_hits']}/{row['proof_requests']} proofs, "
              f"{row['auxiliary_hits']}/{row['auxiliary_requests']} auxiliary, "
              f"{row['prover_processes']} prover processes", flush=True)
        return log

    cold = compile_project("cold", PEL_FAST="1", PEL_NO_DIAGNOSE="1")
    report = json.loads((build / "report.json").read_text())
    require(report["contract_theorem"] == "program_machine_code" and not report["assumptions"] and
            not report["given"], "unexpected contract, assumptions or supplied proofs")
    exe = build / project.name
    files = [exe, build / (project.name + ".linux"), build / "program.holproof", build / "program.bin"]
    original = {p.name: sha(p) for p in files}
    result["original"] = original
    result["program_sha256"] = original[exe.name]

    def group_hashes():
        return {p.name: sha(p) for p in sorted(build.glob("program_*.holproof"))
                if re.fullmatch(r"program_(pack\d+|support)\.holproof", p.name)}

    groups = result["link_groups"] = group_hashes()

    def measure_link(prefix, report):
        code = report["linked_bytes"]
        proof = (build / "program.holproof").stat().st_size + sum((build / p).stat().st_size for p in groups)
        result[prefix + "linked_bytes"] = code
        result[prefix + "link_proof_bytes"] = proof
        require(0 < proof <= 2048 * code, "checker link proof exceeded 2048 bytes per byte of code")

    measure_link("", report)
    bodies = {p.name: sha(p) for p in build.glob("*_body.holproof")}
    result["functions"] = len(bodies)
    counted = re.search(r"checking (\d+) function", cold)
    require(counted and int(counted[1]) == len(bodies) >= 205, "missing function proofs")
    paths = re.findall(r"^  (\w+): separation logic$", cold, re.M)
    require(set(paths) == {p.removesuffix("_body.holproof") for p in bodies},
            "expected separation logic for every body proof")
    require(profiles["cold"]["proved_bodies"] == sorted(paths) and not profiles["cold"]["failed_attempts"],
            "each checker function must prove on its first attempt")
    result["alternate_scripts"] = re.findall(r"^  (\w+): old script \(", cold, re.M)
    result["paths_not_joined"] = re.findall(r"^  (\w+): driver, paths not joined \(", cold, re.M)
    result["loop_join_retries"] = re.findall(r"^  (\w+): driver, paths joined before loop head \(", cold, re.M)
    loops = result["loop_obligations"] = {}
    for name in ("args", "hy_copy", "hy_fill", "hy_merge", "in_env", "it_env"):
        with (build / f"{name}_body.labels.tsv").open() as labels:
            loops[name] = sum(line.split("\t", 8)[7] == "running" for line in labels)
        require(loops[name] > 0 and name in profiles["cold"]["proved_bodies"] and
                name not in profiles["cold"]["failed_attempts"], f"{name} did not prove on the first attempt")
    require(loops["hy_merge"] <= 1000, "hy_merge exceeded 1000 recorded obligations")
    result["scripts"] = scripts(build)
    require(result["scripts"]["stored_bytes"] < result["scripts"]["apparent_bytes"] // 2,
            "expected repeated scripts to share storage on a filesystem with hard links")
    names = sorted(p.removesuffix("_body.holproof") for p in bodies)
    warm = compile_project("warm", PEL_NO_SEARCH="1")
    require(profiles["warm"]["reused_bodies"] == names and not profiles["warm"]["proved_bodies"] and
            all(sha(p) == original[p.name] for p in files) and all(sha(build / p) == digest for p, digest in bodies.items()),
            "the executable or a proof changed on a warm build")
    require(group_hashes() == groups, "a link group changed on a warm build")
    result["reused"] = warm.count("meets its contract (unchanged)")
    require(result["reused"] >= len(bodies), "a body proof was not reused")
    folder = build / "in_env_body.goals"
    script = max(folder.glob("*.script"), key=lambda p: p.stat().st_size)
    run("goal", tools / "pel", "goal", project, "in_env", script.stem)
    goal = (project / f"in_env.{script.stem}.goal.thy").read_bytes()
    require(goal.endswith(script.with_suffix(".thy").read_bytes() + script.read_bytes() + b"qed\n"),
            "the extracted goal does not contain the stored statement and tactics")
    result["goal"] = dict(label=script.stem, bytes=len(goal))
    for label, flags in (("roundtrip", ()), ("translations", ("--attack",))):
        result[label] = run(label, *PY, "hol/roundtrip.py", "--quiet", *flags, project, build).strip()
    result["agreement"] = agreement(run("agreement", "sh", "examples/checker/traces.sh", exe, work / "traces", tools))
    def measure_image(phase):
        image = (build / "program.bin").read_bytes()
        sources = (build / "program.lib").read_text()
        chunks = re.findall(r"^read d pel_(\w+)_machine ([0-9a-f]{64})$", sources, re.M)
        reads = dict(chunks)
        require(len(reads) == len(chunks) and set(reads) == set(names),
                f"{phase} did not bind every function's machine definition")
        offsets = {}
        for path in files[:2]:
            executable = path.read_bytes()
            require(image and executable.count(image) == 1, f"{path.name} did not embed the checked image once")
            offsets[path.name] = executable.index(image)
        return dict(bytes=len(image), sha256=hashlib.sha256(image).hexdigest(), offsets=offsets,
                    get=reads.pop("get"), other=len(reads),
                    others_sha256=hashlib.sha256(json.dumps(reads, sort_keys=True).encode()).hexdigest())

    images = result["images"] = {"original": measure_image("original")}
    replay = (*PY, "hol/checkall.py", "--go", tools / "pel-check", "--jobs", str(min(2, jobs)),
              "--image", build / "program.holproof", "program_machine", build / "program.bin")
    all_proofs = result.get("crosscheck_all", False)
    selected = "all" if all_proofs else "in_env_body"
    result["replay"] = replay_summary(run("replay", *replay, "--py", selected, "--log", work / "replay", build), True, all_proofs)
    source = project / "get.pel"
    text = source.read_text()
    before = """    if i >= h.len() {
        return 0;
    }
    let x = h[i] % 4294967296;
    return x as u32;"""
    after = """    if i < h.len() {
        let x = h[i] % 4294967296;
        return x as u32;
    }
    return 0;"""
    require(text.count(before) == 1, "the single-function edit does not apply")
    edited = text.replace(before, after)
    def implementation(label, source_text, output, prefix, traces, group_key):
        source.write_text(source_text)
        compile_project(label)
        measure_link(prefix, json.loads((build / "report.json").read_text()))
        edit = profiles[label]
        require(edit["proved_bodies"] == ["get"] and
                edit["reused_bodies"] == [n for n in names if n != "get"] and not edit["failed_attempts"],
                "the implementation edit should reprove just get")
        changed = sorted(p for p, digest in bodies.items() if sha(build / p) != digest)
        require(changed == ["get_body.holproof"], "unexpected body proof changes")
        digests = result[output] = {p.name: sha(p) for p in files}
        current = group_hashes()
        require(current.keys() == groups.keys(), "a link group disappeared")
        result[group_key] = sorted(p for p in groups if groups[p] != current[p])
        images[output] = measure_image(output)
        require(all((original[k] == v) == (k == "program.holproof" and label == "edit")
                    for k, v in digests.items()), "unexpected executable or placement proof change")
        result[label + "_agreement"] = agreement(run(label + "_agreement", "sh", "examples/checker/traces.sh",
                                                    exe, work / traces, tools))
        result[label + "_replay"] = replay_summary(run(label + "_replay", *replay,
                                                        "--log", work / (label + "_replay"), build), False)

    implementation("edit", edited, "edited", "edited_", "edited-traces", "changed_groups")
    if strict:
        shifted = text.replace("return x as u32;", "return (x + 1 - 1) as u32;")
        require(shifted != text, "the size-changing edit does not apply")
        implementation("shift", shifted, "shifted", "shifted_", "shifted-traces", "shifted_groups")
        budgeting["scale_layout"](result)
    source.write_text(edited.replace("return 0;", "return 1;"))
    rejection = compile_project("invalid", reject="postcondition does not follow", PEL_FAST="1", PEL_NO_DIAGNOSE="1")
    require("get: no proof" in rejection and "get" in profiles["invalid"]["failed_attempts"] and
            not any((build / p).exists() for p in ("report.json", "report.txt", "report.sha256", "get_body.holproof")),
            "a failed edit must invalidate its body proof and the build receipt")
    source.write_text(text)
    compile_project("restore")
    result["restored"] = {p.name: sha(p) for p in files}
    require(measure_image("restored") == images["original"], "restoration did not recover byte dependencies")
    require(result["restored"] == original and all(sha(build / p) == digest for p, digest in bodies.items()),
            "restoring the implementation did not recover the original outputs and proofs")
    require(group_hashes() == groups, "link groups did not recover the original proofs")
    if strict:
        for phase in ("warm", "restore"):
            row = profiles[phase]
            require(row["prover_processes"] == 0 and row["proof_hits"] == row["proof_requests"]
                    and row["auxiliary_requests"] == row["auxiliary_hits"], f"unexpected proof work in {phase}")
    require(sha(source) == result["sources"][source.name], "source not restored")
    run("receipt", tools / "pel", "report", project, "--json")


def compare(before, after):
    for k in ("crosscheck_all", "reuse_regs"):
        require(before.get(k) == after.get(k), f"scale setting {k} differs")
    require(before["passed"] and before["jobs"] == after["jobs"] and before["sources"] == after["sources"],
            "reference is incomplete or uses different inputs")
    for phase in ("original", "edited", "restored"):
        for name in ("checker", "checker.linux"):
            require(before[phase][name] == after[phase][name], f"{name} differs from reference in {phase}")
    metrics = ("wall_s", "cpu_s", "peak_mib")
    return {name: {k: round(after["measurements"][name][k] / row[k], 4) for k in metrics if row[k] > 0}
            for name, row in before["measurements"].items()}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("--compact", action="store_true", help="retain results, log files and measurements only")
    parser.add_argument("--bin", type=Path, default=ROOT / "target/release")
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--strict", action="store_true")
    parser.add_argument("--reuse-regs", choices=("0", "1", "2", "3", "4"))
    parser.add_argument("--crosscheck-all", action="store_true", help="also replay every original trace with Python")
    parser.add_argument("--against", type=Path)
    parser.add_argument("--budget", type=Path, nargs="?", const=ROOT / "hol/scale.json")
    scratch = runpy.run_path(str(ROOT / "hol/benchwork.py"))
    args, idle = scratch["options"](parser)
    if args.budget:
        args.strict = True
        if args.jobs != json.loads(args.budget.read_text())["jobs"]:
            parser.error("the job count must match the scale budget")
    work = args.output.resolve()
    if args.jobs < 1 or work.exists():
        parser.error("choose a new output directory and a positive number of jobs")
    work.mkdir(parents=True)
    result = dict(passed=False, seconds={}, jobs=args.jobs, strict=args.strict, schema="pel-scale-3" if args.strict else "pel-scale-1",
                  python_checker=sha(ROOT / "hol/check.py"),
                  replay_tools={name: sha(ROOT / "hol" / name) for name in ("check.py", "checkall.py", "guard.py")})
    if args.crosscheck_all:
        result["crosscheck_all"] = True
    if args.reuse_regs is not None:
        result["reuse_regs"] = args.reuse_regs
    workspace = scratch["workspace"]
    try:
        with workspace(work, result, args.compact) as temp:
            check(temp, args.bin.resolve(), args.jobs, result, args.strict, idle)
            for name, digest in result["replay_tools"].items():
                require(digest == sha(ROOT / "hol" / name), f"{name} changed during measurement")
            for name, digest in result["tools"].items():
                require(digest == sha(args.bin.resolve() / name), f"{name} changed during measurement")
            if args.against:
                result["control_sha256"] = sha(args.against)
                result["ratio_to_control"] = compare(json.loads(args.against.read_text()), result)
            if args.budget:
                result["budget"] = budgeting["assess_scale"](result, json.loads(args.budget.read_text()))
                result["budget"]["sha256"] = sha(args.budget)
                require(result["budget"]["passed"], "scale budget exceeded\n" + "\n".join(result["budget"]["failures"]))
                print(f"Passed {len(result['budget']['checks'])} scale budgets")
            result["passed"] = True
    except (OSError, ValueError, KeyError, TypeError) as exc:
        result["error"] = str(exc)
        sys.exit(str(exc))
    finally:
        idle.record(result)
        (work / "result.json").write_text(json.dumps(result, indent=2) + "\n")
    print(f"Passed scale checks in {work}")


if __name__ == "__main__":
    main()
