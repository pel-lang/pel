import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import platform
import runpy
import statistics
import subprocess
import sys
import time


HERE = Path(__file__).resolve()
ROOT = HERE.parents[2]
ACCEPT = ROOT / "target/release/pel-accept"
SUBMISSION = ROOT / "core/check/submission.py"
REQUEST = runpy.run_path(str(SUBMISSION))["request"]


def require(ok, message):
    if not ok:
        raise ValueError(message)


def verifier_id(python):
    sources = [SUBMISSION, ROOT / "hol/check.py"] if python else [ACCEPT]
    return {
        str(path.relative_to(ROOT)): hashlib.sha256(path.read_bytes()).hexdigest()
        for path in sources
    }


def sample(profile, pin, packages, mode, python):
    verifier = [sys.executable, "-IB", SUBMISSION] if python else [ACCEPT]
    batch = mode == "batch"
    rows = []
    started = time.perf_counter_ns()
    startup_ms = 0
    worker = None
    try:
        if mode != "fresh":
            flags = ["--batch"] if batch else ["--serve", profile, pin]
            worker = subprocess.Popen(
                [*verifier, *flags],
                stdin=subprocess.PIPE,
                stdout=subprocess.PIPE,
            )
            if not batch:
                identity = json.loads(worker.stdout.readline())
                startup_ms = (time.perf_counter_ns() - started) / 1e6
                require(
                    identity["Claim"] == pin and not identity["Accepted"],
                    "wrong profile",
                )
        for index, package in enumerate(packages):
            for repeat in (False, True):
                start = time.perf_counter_ns()
                query = REQUEST(package, profile=(profile, pin) if batch else None)
                if worker:
                    worker.stdin.write(json.dumps(query).encode() + b"\n")
                    worker.stdin.flush()
                    response = json.loads(worker.stdout.readline())
                    require(not response["Error"], response["Error"])
                    result = response["Result"]
                    reused = response["ReusedSteps"]
                    files = response["ReusedFiles"]
                else:
                    result = json.loads(
                        subprocess.check_output(
                            [*verifier, "--verify", profile, pin, package]
                        )
                    )
                    reused = files = 0
                require(result["Accepted"] and result["Claim"] == pin, "wrong claim")
                for field in ("Image", "Evidence"):
                    require(result[field] == query[field], "wrong " + field)
                elapsed = (time.perf_counter_ns() - start) / 1e6
                rows.append(
                    dict(
                        index=index,
                        repeat=repeat,
                        ms=elapsed,
                        reused_steps=reused,
                        reused_files=files,
                        receipt=result,
                    )
                )
    finally:
        if worker:
            worker.stdin.close()
            require(worker.wait() == 0, "verification process failed")
    print(json.dumps(dict(startup_ms=startup_ms, rows=rows)))


def summary(rows):
    times = sorted(row["ms"] for row in rows)
    steps = sum(row["receipt"]["Steps"] for row in rows)
    reused = sum(row["reused_steps"] for row in rows)
    return dict(
        requests=len(rows),
        median_ms=statistics.median(times),
        p95_ms=times[math.ceil(len(times) * 0.95) - 1],
        reused_steps=reused,
        total_steps=steps,
        reused_fraction=reused / steps if steps else 0,
    )


def run(profile, pin, packages, out, quick, python, batch):
    measure = runpy.run_path(str(ROOT / "hol/measure.py"))["measure"]
    idle = runpy.run_path(str(ROOT / "hol/runbench.py"))["Idle"](180)
    out.mkdir(parents=True)
    tool = verifier_id(python)
    report = dict(
        host=platform.platform(),
        machine=platform.machine(),
        verifier=tool,
        implementation="python" if python else "go",
        interpreter=sys.version if python else None,
        claim=pin,
        quick=quick,
        runs=[],
    )
    expected = None
    order = ["fresh", "batch" if batch else "resident"]
    for i in range(1 if quick else 4):
        for mode in order:
            label = f"{i}-{mode}"
            idle.before(label)
            log = out / (label + ".json")
            costs = measure(
                [
                    sys.executable,
                    "-IB",
                    HERE,
                    *(["--python"] if python else []),
                    "--sample",
                    mode,
                    profile,
                    pin,
                    *packages,
                ],
                env=dict(os.environ, PATH="/nonexistent"),
                cwd=out,
                log=log,
                interval=0.005,
            )
            require(costs["status"] == 0, f"{label} failed, see {log}")
            data = json.loads(log.read_bytes())
            rows = data["rows"]
            receipts = [row["receipt"] for row in rows]
            if expected is None:
                expected = receipts
                require(receipts[::2] == receipts[1::2], "inputs changed during replay")
            require(receipts == expected, "fresh and resident results differ")
            require(
                verifier_id(python) == tool,
                "verifier changed",
            )
            first = summary(rows[::2])
            repeat = summary(rows[1::2])
            report["runs"].append(
                dict(
                    mode=mode,
                    log=log.name,
                    costs=costs,
                    startup_ms=data["startup_ms"],
                    first=first,
                    repeat=repeat,
                )
            )
            print(
                label,
                f"first {first['median_ms']:.3f} ms, repeat {repeat['median_ms']:.3f} ms",
                flush=True,
            )
        order.reverse()
    (out / "summary.json").write_text(json.dumps(idle.record(report), indent=2) + "\n")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("profile", type=Path)
    parser.add_argument("pin")
    parser.add_argument("packages", type=Path, nargs="+")
    parser.add_argument("--out", type=Path)
    parser.add_argument("--quick", action="store_true")
    parser.add_argument(
        "--python", action="store_true", help="measure the Python verifier"
    )
    parser.add_argument(
        "--batch", action="store_true", help="recheck the profile on each request"
    )
    parser.add_argument(
        "--sample", choices=("fresh", "resident", "batch"), help=argparse.SUPPRESS
    )
    args = parser.parse_args()
    if args.sample:
        sample(args.profile, args.pin, args.packages, args.sample, args.python)
    elif not args.out:
        parser.error("choose a new directory with --out")
    else:
        run(
            args.profile.absolute(),
            args.pin,
            [p.absolute() for p in args.packages],
            args.out.absolute(),
            args.quick,
            args.python,
            args.batch,
        )


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as e:
        sys.exit(str(e))
