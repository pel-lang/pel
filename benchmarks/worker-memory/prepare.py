import argparse
from pathlib import Path
import shutil
import subprocess


ROOT = Path(__file__).resolve().parents[2]
RECORD = ROOT / "experiments/devloop/worker-m88"


def restore(output):
    source = output / "source"
    source.mkdir(parents=True)
    for name in ("Cargo.toml", "Cargo.lock"):
        shutil.copyfile(ROOT / name, source / name)
    ignore = shutil.ignore_patterns("build", "target", ".DS_Store", "__pycache__")
    for name in ("digest", "hol", "lib", "optimizer", "pel", "prover"):
        shutil.copytree(ROOT / name, source / name, ignore=ignore)
    subprocess.run(["patch", "-s", "-f", "-p0", "-i", RECORD / "before.patch"], cwd=source, check=True)
    return source


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("--bin", type=Path, required=True)
    args = parser.parse_args()
    output = args.output.resolve()
    tools = args.bin.resolve()
    output.mkdir()
    source = restore(output)
    target = output / "target"
    subprocess.run(["cargo", "build", "--locked", "--offline", "--release", "--target-dir", target,
                    "-p", "pel", "--bin", "pel"], cwd=source, check=True)
    dest = output / "bin"
    dest.mkdir()
    shutil.copy2(target / "release/pel", dest / "pel")
    for name in ("pel-prover", "pel-check", "pel-verify"):
        shutil.copy2(tools / name, dest / name)
    (output / "share").symlink_to(tools.parent / "share", target_is_directory=True)


if __name__ == "__main__":
    main()
