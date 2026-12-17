import argparse
import json
from pathlib import Path
import runpy
import shutil
import subprocess


HERE = Path(__file__).resolve()
ROOT = HERE.parents[2]
RECORD = ROOT / "experiments/devloop/recursion-m88"
REPLAY = runpy.run_path(str(HERE.with_name("replay_motion.py")))
MOTION = REPLAY["motion"]
require = MOTION["require"]


def baseline(output, tools):
    output.mkdir(parents=True)
    source = output / "source"
    source.mkdir()
    for name in ("Cargo.toml", "Cargo.lock"):
        shutil.copyfile(ROOT / name, source / name)
    ignore = shutil.ignore_patterns("build", "target", ".DS_Store", "__pycache__")
    for name in ("digest", "hol", "lib", "optimizer", "pel", "prover"):
        shutil.copytree(ROOT / name, source / name, ignore=ignore)
    subprocess.run(["patch", "-s", "-f", "-p0", "-i", RECORD / "before.patch"], cwd=source, check=True)
    for key, digest in json.loads((RECORD / "before.json").read_bytes()).items():
        require(MOTION["src"]["sha"](source / key) == digest, f"unexpected restored source {key}")
    target = output / "target"
    subprocess.run(["cargo", "build", "--locked", "--offline", "--release", "--target-dir", target,
                    "--bin", "pel", "--bin", "pel-prover"], cwd=source, check=True)
    dest = output / "bin"
    dest.mkdir()
    for tool in ("pel", "pel-prover"):
        shutil.copy2(target / "release" / tool, dest / tool)
    shutil.copy2(tools / "pel-check", dest / "pel-check")
    (output / "share").symlink_to(tools.parent / "share", target_is_directory=True)


def compare(before, after):
    for data in (before, after):
        REPLAY["validate"](data, recursion=True)
        require(tuple(data["projects"]) == REPLAY["recursive"]["PROJECTS"], "incomplete recursive edit workload")
    require(before["jobs"] == after["jobs"] and before["mode"] == after["mode"] and
            before["tools"]["pel-check"] == after["tools"]["pel-check"] and
            before["python_checker"] == after["python_checker"] and
            all(before["tools"][k] != after["tools"][k] for k in ("pel", "pel-prover")),
            "different workload or verifier, or repeated build")
    for project, cases in before["projects"].items():
        for key, a in cases.items():
            b = after["projects"][project][key]
            require(all(a.get(k) == b.get(k) for k in ("inputs", "stages", "claims")),
                    f"different recursive program or contract at {project}/{key}")
    return {group: {side: data["summary"][group] for side, data in (("before", before), ("after", after))}
            for group in before["summary"]}


def main():
    parser = argparse.ArgumentParser()
    sub = parser.add_subparsers(dest="command", required=True)
    build = sub.add_parser("baseline")
    build.add_argument("output", type=Path)
    build.add_argument("--bin", type=Path, required=True)
    check = sub.add_parser("compare")
    check.add_argument("before", type=Path)
    check.add_argument("after", type=Path)
    args = parser.parse_args()
    if args.command == "baseline":
        baseline(args.output.resolve(), args.bin.resolve())
        return
    data = compare(json.loads(args.before.read_bytes()), json.loads(args.after.read_bytes()))
    print(json.dumps(data, indent=2, allow_nan=False))


if __name__ == "__main__":
    main()
