import argparse
import json
import os
from pathlib import Path
import re
import runpy
from statistics import median
import struct
import subprocess
import sys
import time


HERE = Path(__file__).resolve().parent
stages = runpy.run_path(str(HERE / "prover.py"))
sample = runpy.run_path(str(HERE / "monitor.py"))["sample"]
sha, require = stages["sha"], stages["require"]


def frame(fields):
    values = [s.encode() for s in fields]
    return struct.pack(">I", len(values)) + b"".join(struct.pack(">I", len(s)) + s for s in values)


def receive(stream):
    def read(length):
        data = stream.read(length)
        require(len(data) == length, "incomplete worker reply")
        return data

    def number():
        return struct.unpack(">I", read(4))[0]

    require(number() == 3, "invalid worker response size")
    status, out, err = [read(number()).decode() for _ in range(3)]
    require(status in ("ok", "failed"), "invalid worker response")
    return status == "ok", out, err


def worker_call(worker, args, options=()):
    data = frame([str(len(args)), *args, *options])
    before = sample(worker.pid)[0]
    begin = time.monotonic()
    worker.stdin.write(data)
    worker.stdin.flush()
    result = receive(worker.stdout)
    elapsed = time.monotonic() - begin
    return result, elapsed, sample(worker.pid)[0] - before


def one_shot(tool, args, env):
    begin = time.monotonic()
    proc = subprocess.Popen([tool, *args], env=env, stdout=subprocess.DEVNULL)
    _, raw, usage = os.wait4(proc.pid, 0)
    elapsed = time.monotonic() - begin
    proc.returncode = os.waitstatus_to_exitcode(raw)
    require(proc.returncode == 0, "fresh prover failed")
    return elapsed, usage.ru_utime + usage.ru_stime


def probes(worker, work, target, args, old):
    failed = []
    passed = []

    def call(label, invocation, ok=True, message=None, options=()):
        (result, stdout, stderr), _, _ = worker_call(worker, invocation, options)
        require(result == ok, f"{label} returned {result}, {stderr[-280:]}")
        if message:
            require(message in stderr + stdout, f"{label} unexpected evidence {stderr[-280:]}")
        (passed if result else failed).append(label)

    lib = work / (target + ".lib")
    source = Path(args[args.index("--save") + 2])
    require(source.name == target + ".thy", "missing theory")
    imports = args[:args.index("--save")]
    fact = next(line.split(" ")[1] for line in lib.read_text().splitlines() if line.startswith("fact "))
    call("not_in_next_request", ["--require", fact], False, "missing local theorem")
    call("theory", [*imports, str(source), "--require", fact, "--export", str(work / "test.holproof"), fact])
    call("same_theory", [*imports, str(source), "--require", fact, "--export", str(work / "test.holproof"), fact], options=("PEL_LABEL_CERT", "PEL_FOCUS"))
    call("empty_after_success", ["--require", fact], False, "missing local theorem")
    call("unchanged", [*imports, "--still", str(lib)])
    require(stages["outputs"](work, target) == old, "unchanged check rewrote exports")
    copied = work / "held.lib"
    raw = Path(imports[-1]).read_bytes()
    require(raw.startswith(b"needs "), "expected an import with declared dependencies")
    copied.write_bytes(raw)
    use = [*imports[:-1], str(copied)]
    call("copy", [*use, "--still", str(lib)])
    stamp = copied.stat()
    copied.write_bytes(raw[:6] + (b"0" if raw[6] != 48 else b"1") + raw[7:])
    os.utime(copied, ns=(stamp.st_atime_ns, stamp.st_mtime_ns))
    call("same_size_same_time", [*use, "--still", str(lib)], False, "missing or different")
    call("same_size_prove", [*use, str(source)], False, "missing or different")
    copied.unlink()
    call("missing", [*use, "--still", str(lib)], False, str(copied))
    copied.write_bytes(raw)
    call("restored", [*use, *args[len(imports):]])
    require(stages["outputs"](work, target) == old, "restoring import changed exports")
    empty = work / "missing.thy"
    call("missing_file", [str(empty)], False, str(empty))
    call("after_errors", args)
    require(stages["outputs"](work, target) == old, "failing request changed next proof")
    return dict(failed=failed, passed=passed)


def summarize(rows, rounds):
    summary = {}
    for mode, parts in rows.items():
        summary[mode] = {part: {key: median(x.get(key, 0) for x in data)
                                for key in sorted(set().union(*data))} for part, data in parts.items()}
        summary[mode]["total"] = {k: median(sum(data[i][k] for data in parts.values()) for i in range(rounds))
                                  for k in ("wall_s", "cpu_s")}
    return summary


def trial(tool, build, name, work, rounds, profile):
    env = {k: v for k, v in os.environ.items() if not k.startswith("PEL_")}
    env.update(PEL_FAST="1")
    stats = work / "stats"
    if profile:
        env.update(PEL_STATS=str(stats))
    cases = list(stages["commands"](build, name, work))
    rows = {k: {part: [] for part, _, _ in cases} for k in ("process", "worker")}
    proofs = {}
    with subprocess.Popen([tool, "--worker"], env=env, stdin=subprocess.PIPE, stdout=subprocess.PIPE) as worker:
        try:
            for i in range(rounds):
                for mode in (["process", "worker"] if i % 2 == 0 else ["worker", "process"]):
                    for part, target, args in cases:
                        for suffix in (".holproof", ".lib"):
                            (work / (target + suffix)).unlink(missing_ok=True)
                        if mode == "process":
                            wall, used = one_shot(tool, args, env)
                        else:
                            (ok, stdout, stderr), wall, used = worker_call(worker, args)
                            require(ok and f"wrote {work / target}.holproof" in stdout,
                                    f"worker failed to prove {part}, {stderr[-420:]}")
                        record = stages["outputs"](work, target)
                        require(record == proofs.setdefault(part, record), f"inconsistent exports for {part}")
                        if part != "draft":
                            require(record == stages["outputs"](build, target), f"proof differs for {target}")
                        row = dict(wall_s=round(wall, 6), cpu_s=round(used, 6))
                        if profile:
                            last = stats.read_text().splitlines()[-1]
                            row.update({k: float(s) for k, s in re.findall(r"\[([^]]+)\] x[0-9]+ ([0-9.]+)s", last)})
                            for kind in ("new", "same"):
                                value = re.search(rf"\[{kind} library\] x([0-9]+)", last)
                                row[kind] = int(value.group(1)) if value else 0
                        rows[mode][part].append(row)
            part, target, args = cases[-1]
            checks = probes(worker, work, target, args, proofs[part])
            worker.stdin.close()
            pid, status, usage = os.wait4(worker.pid, 0)
            worker.returncode = os.waitstatus_to_exitcode(status)
            require(pid == worker.pid and worker.returncode == 0, "worker did not finish cleanly")
        finally:
            if worker.returncode is None:
                worker.kill()
    summary = summarize(rows, rounds)
    return dict(schema="pel-resident-prover-1", tool=sha(tool), name=name, proofs=proofs, rounds=rounds,
                peak_mib=usage.ru_maxrss / (1048576 if sys.platform == "darwin" else 1024), profile=profile,
                rows=rows, medians=summary, checks=checks, passed=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("work", type=Path)
    parser.add_argument("--prover", type=Path, required=True)
    parser.add_argument("--build", type=Path, required=True)
    parser.add_argument("--name", required=True)
    parser.add_argument("--rounds", type=int, default=7)
    parser.add_argument("--profile", action="store_true")
    args = parser.parse_args()
    require(1 <= args.rounds <= 100 and re.fullmatch(r"[a-zA-Z_]\w*", args.name), "invalid parameters")
    work = args.work.resolve()
    work.mkdir(parents=True)
    result = trial(args.prover.resolve(), args.build.resolve(), args.name, work, args.rounds, args.profile)
    (work / "result.json").write_text(json.dumps(result, indent=2, allow_nan=False) + "\n")
    print("checks", result["checks"], "peak", result["peak_mib"])
    for mode, item in result["medians"].items():
        print(mode, item["total"], "stages", {k: round(v["wall_s"], 4) for k, v in item.items()})


if __name__ == "__main__":
    main()
