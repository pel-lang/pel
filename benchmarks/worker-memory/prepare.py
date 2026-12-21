import argparse
from pathlib import Path
import shutil
import subprocess


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("--source", type=Path, required=True, help="Pel checkout to compile as the baseline")
    parser.add_argument("--bin", type=Path, required=True)
    args = parser.parse_args()
    output = args.output.resolve()
    tools = args.bin.resolve()
    output.mkdir()
    source = args.source.resolve()
    target = output / "target"
    subprocess.run(["cargo", "build", "--locked", "--offline", "--release", "--manifest-path", source / "Cargo.toml",
                    "--target-dir", target,
                    "-p", "pel", "--bin", "pel"], cwd=source, check=True)
    dest = output / "bin"
    dest.mkdir()
    shutil.copy2(target / "release/pel", dest / "pel")
    for name in ("pel-prover", "pel-check", "pel-verify"):
        shutil.copy2(tools / name, dest / name)
    (output / "share").symlink_to(tools.parent / "share", target_is_directory=True)


if __name__ == "__main__":
    main()
