import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import runpy
import statistics
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
bench = runpy.run_path(str(ROOT / "hol/toolbench.py"))
require = bench["require"]
PHASES = ("cold", "warm", "guard", "helper", "restore")
FORMS = ("module", "crate")


def module(root, env):
    def edit(name, before, after):
        path = root / name
        text = path.read_text()
        require(text.count(before) == 1, f"module conversion no longer applies to {name}")
        path.write_text(text.replace(before, after))

    edit("Cargo.toml", ', "optimizer"', "")
    edit("pel/Cargo.toml", 'pel-optimizer = { path = "../optimizer" }\n', "")
    edit("pel/src/lib.rs", "pub mod opt;", "mod pel_optimizer;\npub mod opt;")
    bridge = root / "pel/src/opt.rs"
    bridge.write_text(bridge.read_text().replace("use pel_optimizer::", "use crate::pel_optimizer::"))
    base = root / "pel/src/pel_optimizer"
    (root / "optimizer/src").rename(base)
    (base / "lib.rs").rename(base / "mod.rs")
    subprocess.run(["cargo", "generate-lockfile", "--offline"], cwd=root, env=env, check=True)
    return base


def measure(folder, output, layout, jobs, env):
    targets = {"pel/bin", "pel/lib", "pel_digest/lib"}
    if layout == "crate":
        targets.add("pel_optimizer/lib")
        base = folder / "optimizer/src"
    else:
        base = module(folder, env)
    leaf = base / "leaf.rs"
    original = leaf.read_text()
    edits = bench["optimizer_edits"](original)
    variants = dict(cold=original, warm=original, **edits, restore=original)
    rows = {}
    for phase, text in variants.items():
        if leaf.read_text() != text:
            leaf.write_text(text)
        row = bench["build_step"](folder, "iterate", jobs, env, phase, ["pel"], targets)
        rows[phase] = row
        row["source"] = hashlib.sha256(leaf.read_bytes()).hexdigest()
        (folder / (phase + ".log")).rename(output / (phase + ".log"))
    rows["restore"]["target_bytes"] = bench["target_bytes"](folder)
    return rows


def summary(trials):
    costs = bench["COSTS"]
    require(set(trials) == set(FORMS) and len(trials["crate"]) == len(trials["module"]) > 0, "missing layout")
    sources = {}
    medians = {}
    for layout, records in trials.items():
        targets = {"pel/bin", "pel/lib", "pel_digest/lib"}
        if layout == "crate":
            targets.add("pel_optimizer/lib")
        for record in records:
            require(record.keys() == set(PHASES), "missing optimizer phase")
            last = None
            for phase in PHASES:
                row = record[phase]
                require(row["status"] == 0 and all(row[k] > 0 for k in costs), f"unmeasured {phase}")
                require(sources.setdefault(phase, row["source"]) == row["source"], "unequal optimizer edits")
                fresh = targets if phase == "warm" else set() if phase == "cold" else {"pel_digest/lib"}
                require(row["targets"] == {key: key in fresh for key in targets} and row["fresh"] == len(fresh)
                        and row["count"] == len(targets), f"unexpected invalidation in {layout} {phase}")
                binary = row["binaries"]["pel/bin"]
                require((binary == last) == (phase == "warm"), f"unexpected executable in {layout} {phase}")
                last = binary
        medians[layout] = {phase: {k: statistics.median(t[phase][k] for t in records) for k in costs}
                           for phase in PHASES}
    require(len(set(sources.values())) == 3 and sources["cold"] == sources["warm"] == sources["restore"],
            "missing source edits")
    return medians


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("--repeat", type=int, default=3)
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    output = args.output.resolve()
    if min(args.repeat, args.jobs) < 1 or output.exists():
        parser.error("use a new directory and positive jobs and repeat counts")
    output.mkdir(parents=True)
    env = bench["environment"]()
    versions = {p: subprocess.check_output([p, "--version"], text=True, env=env).strip() for p in ("rustc", "cargo")}
    sources = bench["sources"](ROOT, output / "sources")
    trials = {k: [] for k in FORMS}
    result = dict(schema="pel-optimizer-build-1", jobs=args.jobs, versions=versions,
                  system=platform.platform(), cpus=os.cpu_count(), trials=trials, sources=sources)
    for i in range(args.repeat):
        for layout in FORMS[::1 if i % 2 == 0 else -1]:
            dest = output / f"{layout}-{i+1}"
            dest.mkdir()
            print(dest.name, flush=True)
            with tempfile.TemporaryDirectory(dir=dest) as tmp:
                folder = Path(tmp)
                require(bench["sources"](output / "sources", folder) == sources, "build inputs differ")
                trials[layout].append(measure(folder, dest, layout, args.jobs, env))
            (output / "partial.json").write_text(json.dumps(result, indent=2, allow_nan=False) + "\n")
    result.update(passed=True, median=summary(trials))
    (output / "result.json").write_text(json.dumps(result, indent=2, allow_nan=False) + "\n")


if __name__ == "__main__":
    main()
