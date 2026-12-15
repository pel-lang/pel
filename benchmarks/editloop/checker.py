import argparse
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
import time


HERE = Path(__file__).resolve().parent
validation = runpy.run_path(str(HERE / "invalidate.py"))
common = validation["common"]
require, sha = common["require"], common["sha"]
sample = runpy.run_path(str(HERE / "monitor.py"))["sample"]
distribution = runpy.run_path(str(HERE / "costs.py"))["distribution"]


def response(proc, body):
    name = body.name.removesuffix("_body.holproof")
    request = (json.dumps([str(body), name]) + "\n").encode()
    base = sample(proc.pid)[0]
    begin = time.monotonic()
    proc.stdin.write(request)
    proc.stdin.flush()
    raw = proc.stdout.readline()
    elapsed = time.monotonic() - begin
    used, rss = sample(proc.pid)
    report = json.loads(raw)
    require(report["OK"] and report["Name"] == name and report["Proof"] == sha(body), "wrong or missing proof")
    return report, dict(wall_s=round(elapsed, 6), cpu_s=round(used - base, 6), resident_mib=round(rss / 1024, 3))


def trial(before, after, src, tmp, rounds):
    body, count = validation["copy_closure"](src, tmp)
    files = list(tmp.glob("*.holproof"))
    require(len(files) == count, "incomplete graph")
    tools = {"before": before, "after": after}
    result = dict(schema="pel-edit-replay-1", body=sha(body), files=count, graph_bytes=sum(p.stat().st_size for p in files),
                  rounds=rounds, tools={k: sha(v) for k, v in tools.items()}, measurements={}, reports={})
    raw = body.read_bytes()
    change = raw.replace(b"begin\n", b"begin \n", 1)
    require(change != raw, "missing proof block")
    procs = {}
    stats = {k: dict(unchanged=[], changed=[]) for k in tools}
    try:
        for k, exe in tools.items():
            procs[k] = subprocess.Popen([exe, "--edit"], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
        for i in range(1 + 2 * rounds):
            phase = "initial" if not i else "unchanged" if i % 2 else "changed"
            if phase == "changed":
                body.write_bytes(raw.replace(b"begin\n", b"begin" + b" " * (i // 2) + b"\n", 1))
            label = phase + str(i // 2)
            for k in list(procs)[::1 if (i // 2) % 2 else -1]:
                report, costs = response(procs[k], body)
                hits = {"unchanged": count, "initial": 0, "changed": count - 1}[phase]
                require(report["Files"] == count and report["Hits"] == hits
                        and (report["Replayed"] > 0) == (hits != count) and report["Steps"] > 0,
                        "unexpected replay work")
                stable = {field: value for field, value in report.items()
                          if field not in {"Obligations", "ObligationHits", "SavedSteps", "Replayed"}}
                stable["checked_steps"] = report["Replayed"] + report.get("SavedSteps", 0)
                require(stable == result["reports"].setdefault(label, stable), "replay evidence differs")
                costs.update(replayed=report["Replayed"], saved=report.get("SavedSteps", 0),
                             obligations=report.get("Obligations", 0), hits=report.get("ObligationHits", 0))
                if phase == "initial":
                    result["measurements"][k] = dict(initial=costs, rows=stats[k])
                else:
                    stats[k][phase].append(costs)
        for k, proc in procs.items():
            proc.stdin.close()
            _, status, usage = os.wait4(proc.pid, 0)
            proc.returncode = os.waitstatus_to_exitcode(status)
            require(not proc.returncode and not proc.stdout.read(), "unexpected exit or output")
            peak = usage.ru_maxrss / (1048576 if sys.platform == "darwin" else 1024)
            summary = {phase: {f: distribution([row[f] for row in rows]) for f in rows[0]} for phase, rows in stats[k].items()}
            result["measurements"][k].update(summary=summary, peak_mib=peak, cpu_s=usage.ru_utime + usage.ru_stime)
    finally:
        for proc in procs.values():
            if proc.returncode is None:
                proc.kill()
                proc.wait()
            proc.stdin.close()
            proc.stdout.close()
    require(result["tools"] == {k: sha(v) for k, v in tools.items()}, "checker changed during measurement")
    return result


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("--before", type=Path, required=True)
    parser.add_argument("--after", type=Path, required=True)
    parser.add_argument("--body", type=Path, required=True)
    parser.add_argument("--rounds", type=int, default=20)
    args = parser.parse_args()
    require(not args.output.exists() and 2 <= args.rounds <= 1024, "choose a new output and 2 to 1024 rounds")
    with tempfile.TemporaryDirectory(prefix="editor replay ") as temp:
        report = trial(args.before.resolve(), args.after.resolve(), args.body.resolve(), Path(temp).resolve(), args.rounds)
    args.output.write_text(json.dumps(report, indent=2, allow_nan=False) + "\n")
    for key, row in report["measurements"].items():
        for stage, metrics in row["summary"].items():
            print(f"{key} {stage} wall {metrics['wall_s']['p50']:.4f} s p95 {metrics['wall_s']['p95']:.4f} s "
                  f"CPU {metrics['cpu_s']['p50']:.4f} s peak {row['peak_mib']:.1f} MiB")


if __name__ == "__main__":
    main()
