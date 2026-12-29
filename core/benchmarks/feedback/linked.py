import argparse
from collections import defaultdict
from functools import cache
from hashlib import sha256
import json
import math
import os
from pathlib import Path
import platform
import select
import signal
from statistics import median
import subprocess
import sys
import tempfile
from time import perf_counter_ns

sys.path.insert(0, str(Path(__file__).resolve().parent))
from run import ROOT, require, snapshot, timing

sys.path.insert(0, str(ROOT / "core"))
import component

SCRIPT = Path(__file__).resolve()
CASES = ("body", "unchanged", "caller", "invalid")
CONTRACT = b"""fn offset(x: usize) -> usize
    stack 0
    requires x <= 1000
    ensures result >= x, result <= x + 64;
"""


def sources(amount, argument, spaces=0):
    main = f"""use offset: offset;
use io: write_all;
fn main() -> error with io {{
    let mut bytes = allocate[u8](1)?;
    bytes[0] = offset({argument});
    write_all(1, bytes)?;
    return 0;
}}
"""
    body = " " * spaces + f"impl offset {{ return x + {amount}; }}\n"
    return {
        "offset.peli": CONTRACT,
        "offset.pel": body.encode(),
        "main.pel": main.encode(),
    }


def inputs(case, index):
    amount = {"body": index, "invalid": 64 + index}.get(case, 0)
    argument = 11 + (index if case == "caller" else 0)
    return sources(amount, argument, index if case == "unchanged" else 0), amount, argument


def digest(data):
    return sha256(data).hexdigest()


def save(root, files):
    for name, data in files.items():
        staged = root / "saving"
        staged.write_bytes(data)
        staged.replace(root / name)


def watch(root, case, count):
    save(root, sources(0, 11))
    command = ["bin/pel", "check", root, "--component", "offset", "--watch", "--json"]
    start = perf_counter_ns()
    with subprocess.Popen(command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT) as child:
        try:
            for i in range(count + 1):
                files, _, _ = inputs(case if i else "cold", i)
                if i:
                    path = "main.pel" if case == "caller" else "offset.pel"
                    start = perf_counter_ns()
                    save(root, {path: files[path]})
                require(select.select([child.stdout], [], [], 90)[0], "watch timeout")
                reply = child.stdout.readline()
                elapsed = (perf_counter_ns() - start) / 1e6
                report = json.loads(reply)
                require(child.stdout.readline().startswith(b"waiting for a change"), "unexpected output")
                key = digest(b"\0".join((root / name).read_bytes() for name in files))
                print(json.dumps(dict(index=i, id=key, wall_ms=elapsed, report=report)), flush=True)
        finally:
            child.send_signal(signal.SIGINT)
        require(not child.stdout.read() and child.wait() == 0, "unclean watch shutdown")


@cache
def rebuild(tree, amount, argument):
    with tempfile.TemporaryDirectory() as folder:
        root = Path(folder)
        save(root, sources(amount, argument))
        parts, output = root / "parts", root / "program"
        command = [tree / "bin/pel", "build", root, "--objects", parts, "-o", output]
        subprocess.run(command, check=True, stdout=subprocess.DEVNULL, timeout=90)
        require(subprocess.check_output([output], timeout=10) == bytes([argument + amount]), "wrong output")
        data = (parts / "offset.o").read_bytes()
        at, image = component.extract(data, "offset")
        obj = dict(name="offset", at=at, bytes=len(image), sha256=digest(data))
        return obj, component.match(output.read_bytes(), "offset", image), digest(image)


def validate(tree, case, count, rows):
    require(len(rows) == count + 1, "missing or extra reply")
    identities = {k: set() for k in ("Image", "Candidate", "Client", "Linked")}
    for i, row in enumerate(rows):
        edit = case if i else "cold"
        files, amount, argument = inputs(edit, i)
        require(row["index"] == i and row["id"] == digest(b"\0".join(files.values())), "wrong edit")
        report = row["report"]
        require(report["scope"] == "component" and report["module"] == "offset"
                and report["program_status"] == "open", "wrong claim")
        answer = report["component"]
        if edit == "invalid":
            expected = f"cannot prove postcondition (x + {amount} <= x + 64)"
            require(answer["accepted"] is False and set(answer) == {"accepted", "reason"}
                    and expected in answer["reason"], "wrong refusal")
            continue
        reused = edit in ("unchanged", "caller")
        require(answer["accepted"] is True and answer["proof_reused"] is reused, "wrong proof reuse")
        obj, program, image = rebuild(tree, amount, argument)
        require(answer["object"] == obj and answer["program"] == program, "stale build")
        receipt = answer["receipt"]
        require(receipt["OK"] is True and receipt["Mode"] == "received"
                and receipt["Symbol"] == "offset" and receipt["Interface"] == digest(CONTRACT)
                and receipt["Image"] == image and receipt["Bytes"] == obj["bytes"]
                and receipt["Platform"] == program["platform"] and receipt["Linked"] == program["sha256"],
                "wrong receipt")
        first = rows[0]["report"]["component"]["receipt"]
        fixed = ("Model", "Reference", "Demands", "Source", "Policy")
        require(all(receipt[k] == first[k] for k in fixed), "changed contract or model")
        for key, seen in identities.items():
            repeated = edit == "unchanged" if key == "Linked" else reused
            require((receipt[key] in seen) == repeated, "unexpected reuse for " + key)
            seen.add(receipt[key])
        answer["receipt"] = {k: v for k, v in receipt.items() if not k.endswith("Ms")}
        if reused:
            require(answer["receipt"] == first | {"Linked": receipt["Linked"]}, "changed proof")
    return [row["report"] for row in rows]


def claim(report):
    answer = report["component"]
    if not answer["accepted"]:
        return answer
    fields = ("Model", "Reference", "Demands", "Source", "Policy", "Image",
              "Linked", "Symbol", "Bytes", "Interface", "Platform")
    return answer | {"receipt": {k: answer["receipt"][k] for k in fields}}


def tools(tree):
    paths = [tree / "bin/pel", tree / "target/release/pel-compiler", *(tree / "lib").glob("*.pel")]
    return snapshot(tree) | {str(p.relative_to(tree)): digest(p.read_bytes()) for p in paths}


def summarize(runs):
    times = sorted(t for run in runs for t in run["edits_ms"])
    return dict(count=len(times), median_ms=median(times), p95_ms=times[math.ceil(0.95 * len(times)) - 1],
                **{k: median(run[k] for run in runs) for k in ("cold_ms", "wall_s", "cpu_s", "peak_mib")})


def main():
    parser = argparse.ArgumentParser(description="Measure linked component proofs after edits")
    parser.add_argument("--baseline", type=Path)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--quick", action="store_true")
    args = parser.parse_args()
    dest = args.out.resolve()
    dest.mkdir(parents=True)
    trees = {"current": ROOT}
    if args.baseline:
        trees = {"baseline": args.baseline.resolve(), **trees}
    count = 3 if args.quick else 32
    order = list(trees) if args.quick else [*trees, *reversed(trees)]
    snapshots = {key: tools(tree) for key, tree in trees.items()}
    idle = timing.Idle(120)
    expected, groups = {}, defaultdict(list)
    for index, name in enumerate(order):
        tree = trees[name]
        for case in CASES:
            label = f"{index}-{name}-{case}"
            output = dest / (label + ".jsonl")
            require(tools(tree) == snapshots[name], "changed build")
            idle.before(label)
            run = timing.measure(
                [sys.executable, "-IB", SCRIPT, "--series", case, str(count)],
                cwd=tree, env=dict(os.environ, PEL_CACHE="0"), log=output, timeout=600,
            )
            require(run["status"] == 0, "failed workload " + label)
            rows = [json.loads(line) for line in output.read_text().splitlines()]
            reports = validate(tree, case, count, rows)
            require(reports[0] == expected.setdefault((name, "cold"), reports[0]), "inconsistent cold receipt")
            require(reports == expected.setdefault((name, case), reports), "receipt mismatch in " + label)
            claims = [claim(report) for report in reports]
            require(claims == expected.setdefault(case, claims), "claim mismatch in " + label)
            require(tools(tree) == snapshots[name], "changed build")
            run.update(log=output.name, cold_ms=rows[0]["wall_ms"], edits_ms=[r["wall_ms"] for r in rows[1:]])
            groups[f"{name}-{case}"].append(run)
            print(label, run["wall_s"], run["cpu_s"], run["peak_mib"], flush=True)
    bench = dict(system=platform.platform(), snapshots=snapshots, order=order, runs=groups,
                 summary={k: summarize(v) for k, v in groups.items()})
    (dest / "summary.json").write_text(json.dumps(idle.record(bench), indent=2) + "\n")


if __name__ == "__main__":
    if sys.argv[1:2] == ["--series"]:
        with tempfile.TemporaryDirectory() as folder:
            watch(Path(folder), sys.argv[2], int(sys.argv[3]))
    else:
        main()
