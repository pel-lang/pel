import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import runpy
import shutil
import statistics
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
measure = runpy.run_path(str(ROOT / "hol/measure.py"))["measure"]
CRATES = ("pel", "prover", "hol", "digest", "optimizer", "core")
EDITS = {
    "compiler": ("pel/src/instance.rs", "names a generated instance", "names a compiler-generated instance"),
    "prover": ("prover/src/simp.rs", "simp ran out of fuel", "simplifier ran out of fuel"),
    "kernel": ("hol/src/trace.rs", 'format!("{}: {e}", path.display())', 'format!("trace {}: {e}", path.display())'),
}
TARGETS = {"pel/lib", "pel/bin", "pel_digest/lib", "pel_optimizer/lib",
           "pel_hol/lib", "pel_prover/lib", "pel-prover/bin", "pel-cpu/bin"}
COSTS = ("wall_s", "cpu_s", "peak_mib")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sources(root, dest):
    paths = [root / "Cargo.toml", root / "Cargo.lock", root / "hol/tests/forge.md"]
    for crate in CRATES:
        paths.append(root / crate / "Cargo.toml")
        paths.extend((root / crate / "src").rglob("*"))
    paths.extend((root / "prover/theories").rglob("*.thy"))
    paths.extend((root / "lib").glob("*"))
    names = {}
    for path in sorted(paths):
        if not path.is_file():
            continue
        name = path.relative_to(root)
        target = dest / name
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(path, target)
        names[str(name)] = hashlib.sha256(target.read_bytes()).hexdigest()
    return names


def target_bytes(directory):
    sizes = {}
    for path in (directory / "target").rglob("*"):
        if path.is_file() and not path.is_symlink():
            stat = path.stat()
            sizes[stat.st_dev, stat.st_ino] = stat.st_size
    return sum(sizes.values())


def build_step(directory, profile, jobs, env, name, packages, expected):
    command = ["cargo", "build", "--offline", "--locked", "--profile", profile, "--jobs", str(jobs),
               "--message-format", "json-render-diagnostics"]
    for package in packages:
        command.extend(["-p", package])
    log = directory / f"{name}.log"
    row = measure(command, log=log, cwd=directory, env=env)
    require(row["status"] == 0, f"build failed, see {log}")
    targets, binaries = {}, {}
    for line in log.read_text().splitlines():
        if not line.startswith("{"):
            continue
        item = json.loads(line)
        if item.get("reason") != "compiler-artifact":
            continue
        target = item["target"]
        key = target["name"] + "/" + target["kind"][0]
        require(key not in targets, f"duplicate Cargo target {key}")
        targets[key] = item["fresh"]
        if item["executable"]:
            binaries[key] = hashlib.sha256(Path(item["executable"]).read_bytes()).hexdigest()
    require(targets.keys() == expected and all(type(v) is bool for v in targets.values()),
            f"unexpected Cargo targets {targets}")
    require(binaries.keys() == {k for k in targets if k.endswith("/bin")}, "missing executable")
    row.update(targets=targets, fresh=sum(targets.values()), count=len(targets), binaries=binaries)
    print(f"{profile:10} {name:10} wall {row['wall_s']:8.3f} s  CPU {row['cpu_s']:8.3f} s  "
          f"RSS {row['peak_mib']:8.1f} MiB  reused {row['fresh']}/{row['count']}", flush=True)
    return row


def optimizer_edits(source):
    guard = 'ins.op == "Branch" && ins.to == Some(i + 1) && i + 2 < n'
    anchor = "fn shrink("
    require(source.count(guard) == 1 and source.count(anchor) == 1, "optimizer edit no longer applies")
    function = "fn fallthrough(ins: &Ins, i: usize, n: usize) -> bool {\n    " + guard + "\n}\n\n"
    return dict(guard=source.replace(guard, guard.replace("i + 2", "i + 3")),
                helper=source.replace(guard, "fallthrough(ins, i, n)").replace(anchor, function + anchor))


def build(directory, profile, jobs, env, rows, idle=None):
    binaries = {}

    def run(name, changed):
        if idle is not None:
            idle.before(directory.name + "/" + name)
        row = rows[name] = build_step(directory, profile, jobs, env, name, ("pel", "pel-prover"), TARGETS)
        updated = {key for key, value in row["binaries"].items() if binaries.get(key) != value}
        binaries.update(row["binaries"])
        require(changed <= updated <= changed | ({"pel-cpu/bin"} if "pel-prover/bin" in changed else set()),
                f"unexpected binaries changed in {name}: {sorted(updated)}")
        row["changed"] = sorted(updated)
        if name == "kernel":
            row["target_bytes"] = target_bytes(directory)

    run("cold", {k for k in TARGETS if k.endswith("/bin")})
    run("warm", set())
    require(not rows["cold"]["fresh"] and rows["warm"]["fresh"] == len(TARGETS), "incorrect cold or warm build")
    for name, (file, old, new) in EDITS.items():
        path = directory / file
        text = path.read_text()
        require(text.count(old) == 1, f"edit no longer applies to {file}")
        path.write_text(text.replace(old, new))
        run(name, {"pel/bin"} if name == "compiler" else {"pel-prover/bin"})
        if name == "compiler":
            leaf = directory / "optimizer/src/leaf.rs"
            leaf.write_text(optimizer_edits(leaf.read_text())["helper"])
            run("optimizer", {"pel/bin"})


def environment():
    return {k: v for k, v in os.environ.items() if not k.startswith(("PEL_", "CARGO_PROFILE_", "RUSTC_WRAPPER"))
            and k not in ("CARGO_TARGET_DIR", "CARGO_INCREMENTAL", "RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS",
                          "RUSTC_WORKSPACE_WRAPPER", "CARGO_BUILD_RUSTC_WRAPPER")}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("--compact", action="store_true", help="retain results, log files and measurements only")
    parser.add_argument("--profile")
    parser.add_argument("--against")
    parser.add_argument("--repeat", type=int, default=1)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--budget", type=Path, nargs="?", const=ROOT / "hol/toolbench.json")
    scratch = runpy.run_path(str(ROOT / "hol/benchwork.py"))
    args, idle = scratch["options"](parser)
    limits = json.loads(args.budget.read_text()) if args.budget else None
    if args.profile is None:
        args.profile = limits["profile"] if limits else "release"
    if limits and (args.jobs != limits["jobs"] or args.profile != limits["profile"]):
        parser.error("the profile and job count must match the toolchain budget")
    output = args.output.resolve()
    if min(args.jobs, args.repeat) <= 0 or output.exists() or args.against == args.profile:
        parser.error("use a new directory, different profiles and positive jobs and repeat counts")
    output.mkdir(parents=True)
    env = environment()
    versions = {p: subprocess.check_output([p, "--version"], text=True, env=env).strip() for p in ("rustc", "cargo")}
    profiles = [p for p in (args.against, args.profile) if p]
    series = {p: [] for p in profiles}
    result = dict(schema="pel-toolbench-2", passed=False, jobs=args.jobs, versions=versions,
                  system=platform.platform(), cpus=os.cpu_count(), trials=series)
    workspace = scratch["workspace"]
    try:
        with workspace(output, result, args.compact) as temp:
            snapshot = temp / "sources"
            result["sources"] = sources(ROOT, snapshot)
            for n in range(args.repeat):
                for index in range(len(profiles))[::1 if n % 2 == 0 else -1]:
                    directory = temp / f"trial-{n+1}-{index+1}"
                    profile = profiles[index]
                    rows = {}
                    series[profile].append(rows)
                    require(sources(snapshot, directory) == result["sources"], "unequal build inputs")
                    build(directory, profile, args.jobs, env, rows, idle)
            result["median"] = {
                p: {name: {k: statistics.median(t[name][k] for t in trials) for k in COSTS} for name in trials[0]}
                for p, trials in series.items()
            }
            if args.budget:
                contents = args.budget.read_bytes()
                check = runpy.run_path(str(ROOT / "hol/loopbudget.py"))["assess_tools"]
                result["budget"] = check(result, json.loads(contents))
                result["budget"]["sha256"] = hashlib.sha256(contents).hexdigest()
                require(result["budget"]["passed"], "toolchain budget exceeded\n" + "\n".join(result["budget"]["failures"]))
                print(f"Passed {len(result['budget']['checks'])} toolchain budgets")
            result["passed"] = True
    except (OSError, ValueError, KeyError) as error:
        result["error"] = str(error)
        sys.exit(str(error))
    finally:
        idle.record(result)
        (output / "result.json").write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    main()
