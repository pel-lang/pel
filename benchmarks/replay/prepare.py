import argparse
import os
from pathlib import Path
import runpy
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
bench = runpy.run_path(str(HERE / "compare.py"))
native = runpy.run_path(str(HERE.parent / "native/suite.py"))
EXAMPLES = ROOT / "examples"
CASES = {
    "nested": (ROOT / "hol/clients/nested.policy", "values"),
    "vectors": (ROOT / "hol/clients/vectors.policy", None),
    "compiled": (HERE.parent / "native/pel.policy", None),
    "hand": (HERE.parent / "native/hand.policy", None),
}


def baseline(work):
    target = work / "baseline/hol"
    target.mkdir(parents=True)
    for name in bench["SOURCES"]:
        shutil.copyfile(ROOT / "hol" / name, target / name)
    delta = ROOT / "experiments/devloop/replay-m88/before.patch"
    subprocess.run(["patch", "-s", "-f", "-p0", "-i", delta], cwd=target.parent, check=True)
    return target.parent


def inputs(work, tools):
    env = {k: v for k, v in os.environ.items() if not k.startswith("PEL_")}
    env.update(PEL_CACHE=str(work / "cache"), PEL_JOBS="2")
    skip = shutil.ignore_patterns("build", "target", ".DS_Store", "__pycache__")
    shutil.copytree(EXAMPLES / "vec", work / "vec", ignore=skip)
    result = {}
    for case, (policy, mode) in CASES.items():
        src = work / case
        if case in ("compiled", "hand"):
            native["prepare"](src, "hand" if case == "hand" else "pel")
        else:
            shutil.copytree(EXAMPLES / case, src, ignore=skip)
        dest = work / (case + ".kit")
        with (work / (case + ".json")).open("wb") as out:
            subprocess.run([tools / "pel", "build", "--lib", src, "--policy", policy, "-o", dest, "--json"],
                           env=env if mode is None else dict(env, PEL_OPT=mode), stdout=out, check=True)
        result[case] = bench["inventory"](dest, policy)
        print(case, len(result[case]["files"]), flush=True)
    return result


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("--bin", required=True, type=Path)
    args = parser.parse_args()
    out = args.output.resolve()
    out.mkdir(parents=True)
    baseline(out)
    files = inputs(out, args.bin.resolve())
    (out / "inputs.json").write_bytes(bench["canonical"](files))


if __name__ == "__main__":
    main()
