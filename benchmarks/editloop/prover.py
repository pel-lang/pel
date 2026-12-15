import argparse
import json
import os
from pathlib import Path
import re
import runpy
from statistics import median
import subprocess
import time


HERE = Path(__file__).resolve().parent
common = runpy.run_path(str(HERE / "workload.py"))
sha, require = common["sha"], common["require"]


def commands(build, name, work):
    for part in ("draft", "code", "body"):
        target = name + "_" + part
        imports = (build / (target + ".uses")).read_text().splitlines()
        args = [arg for path in imports for arg in ("--use", path)]
        args.extend(("--save", str(work / (target + ".lib")), str(build / (target + ".thy")),
                     "--export", str(work / (target + ".holproof"))))
        yield part, target, args


def timing(text):
    pairs = re.findall(r"\[([^]]+)\] x[0-9]+ ([0-9.]+)s", text)
    values = {k: float(s) for k, s in pairs}
    wanted = ("read imports", "import digests", "declaration scan", "prepare script", "load libraries",
              "script proof", "write trace", "save library", "summarize reads")
    require(values.keys() >= set(wanted), "missing prover stages")
    return {k: values[k] for k in wanted}


def outputs(work, target):
    return {ext: sha(work / (target + "." + ext)) for ext in ["holproof", "lib"]}


def trial(tool, build, name, work, rounds):
    env = {k: v for k, v in os.environ.items() if not k.startswith("PEL_")}
    stats = work / "stats"
    env.update(PEL_STATS=str(stats), PEL_FAST="1")
    cases = list(commands(build, name, work))
    rows = {part: [] for part, _, _ in cases}
    proofs = {}
    for i in range(rounds):
        for part, target, args in cases:
            log = work / f"{part}-{i}.log"
            with log.open("wb") as out:
                start = time.monotonic()
                process = subprocess.Popen([tool, *args], env=env, stdout=out, stderr=subprocess.STDOUT)
                _, status, usage = os.wait4(process.pid, 0)
                elapsed = time.monotonic() - start
                process.returncode = os.waitstatus_to_exitcode(status)
                require(process.returncode == 0, f"failed to prove {part}, see {log}")
            record = outputs(work, target)
            require(record == proofs.setdefault(part, record), f"non-reproducible proof for {part}")
            if part != "draft":
                require(record == outputs(build, target), f"built evidence differs for {part}")
            values = timing(stats.read_text().splitlines()[-1])
            values.update(wall_s=round(elapsed, 6), cpu_s=round(usage.ru_utime + usage.ru_stime, 6))
            rows[part].append(values)
    medians = {p: {k: median(x[k] for x in data) for k in data[0]} for p, data in rows.items()}
    return dict(schema="pel-edit-prover-1", tool=sha(tool), name=name, proofs=proofs, rounds=rounds,
                rows=rows, medians=medians, passed=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("work", type=Path)
    parser.add_argument("--prover", type=Path, required=True)
    parser.add_argument("--build", type=Path, required=True)
    parser.add_argument("--name", required=True)
    parser.add_argument("--rounds", type=int, default=5)
    args = parser.parse_args()
    require(1 <= args.rounds <= 100 and re.fullmatch(r"[a-zA-Z_]\w*", args.name), "invalid parameters")
    work = args.work.resolve()
    work.mkdir(parents=True)
    result = trial(args.prover.resolve(), args.build.resolve(), args.name, work, args.rounds)
    (work / "result.json").write_text(json.dumps(result, indent=2, allow_nan=False) + "\n")
    for name, times in result["medians"].items():
        print(name, times)


if __name__ == "__main__":
    main()
