import argparse
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import statistics
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
measure = runpy.run_path(str(ROOT / "hol/measure.py"))["measure"]
SHAPES = ("predicates", "tails", "copies", "loop")
COUNTS = (8, 32, 128, 512)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def single(path):
    text = path.read_text()
    stops = [("conjunction(code, &flow, &mut gone, i);", "if gone[i + 3] { break; }"),
             ("gone[i - k..i].fill(true);", "break;")]
    for anchor, step in stops:
        require(text.count(anchor) == 1, f"cannot change grouping at {anchor}")
        text = text.replace(anchor, anchor + " " + step)
    path.write_text(text)


def bench(root, variant):
    dest = root / variant
    src = dest / "src"
    shutil.copytree(ROOT / "optimizer/src", src)
    if variant == "single":
        single(src / "leaf.rs")
    flags = ["rustc", "--edition", "2021", "-Copt-level=2", "-Coverflow-checks=yes"]
    subprocess.run([*flags, "--crate-name", "pel_optimizer", "--crate-type", "rlib", "src/lib.rs",
                    "-o", "libpel_optimizer.rlib"], cwd=dest, check=True)
    subprocess.run([*flags, "--extern", "pel_optimizer=libpel_optimizer.rlib", HERE / "flow.rs", "-o", "run"],
                   cwd=dest, check=True)
    log = dest / "run.log"
    cost = measure(["./run", "output"], log=log, cwd=dest, env=os.environ, interval=0.005)
    require(cost["status"] == 0, f"optimizer failed, see {log}")
    samples = {}
    for line in log.read_text().splitlines():
        name, count, size, left, middle, raw = line.split(maxsplit=5)
        filename = name + "-" + count
        output = dest / "output" / (filename + ".txt")
        require(filename not in samples and len(output.read_bytes().splitlines()) == int(left), "invalid output")
        samples[filename] = dict(input=int(size), output=int(left), sha256=sha(output),
                                 ns=int(middle), samples=json.loads(raw))
    sources = {str(p.relative_to(src)): sha(p) for p in sorted(src.rglob("*.rs"))}
    return dict(cost=cost, groups=samples, sources=sources)


def compare(data):
    series = data["trials"]
    require(set(series) == {"single", "batch"}, "missing experiment")
    a, b = (series[k]["groups"] for k in ("single", "batch"))
    names = [f"{case}-{count}" for case in SHAPES for count in COUNTS]
    require(a.keys() == b.keys() == set(names), "missing code shape")
    for name in names:
        x, y = a[name], b[name]
        for row in (x, y):
            samples = row["samples"]
            require(len(samples) == 6 and min(samples) > 0 and statistics.median(samples[1:]) == row["ns"],
                    f"bad samples for {name}")
            require(row["input"] > row["output"] > 0, "no rewrite")
        require(all(x[k] == y[k] for k in ("input", "output", "sha256")), f"different instructions for {name}")
    return {name: a[name]["ns"] / b[name]["ns"] for name in names}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    out = args.output.resolve()
    out.mkdir(parents=True)
    data = dict(schema="pel-flow-1", rustc=subprocess.check_output(["rustc", "-V"], text=True).strip(),
                source=sha(HERE / "flow.rs"), trials={k: bench(out, k) for k in ("single", "batch")})
    data["speedup"] = compare(data)
    (out / "result.json").write_text(json.dumps(data, indent=2, allow_nan=False) + "\n")
    for name, ratio in data["speedup"].items():
        row = data["trials"]["batch"]["groups"][name]
        print(f"{name:<18} {row['input']:4d} -> {row['output']:4d}    {row['ns']/1e6:.4f} ms   {ratio:.2f}x")


if __name__ == "__main__":
    main()
