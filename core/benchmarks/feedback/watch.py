import argparse
from collections import Counter, defaultdict
from functools import cache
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
from linked import ROOT, component, digest, require, save, timing, tools
from toolbox import FRESH, SYMBOLS, edits, exercise


def stream(tree, root, quick, requests):
    changes = list(edits(quick, requests))
    files = changes[0][2].sources()
    save(root, files)
    mode = ["--requests"] if requests else ["--watch", "--json"]
    command = [tree / "bin/pel", "check", root, *SYMBOLS, "--exact-result", *mode]
    start = perf_counter_ns()
    with subprocess.Popen(command, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.STDOUT) as child:
        try:
            for i, (kind, name, edit) in enumerate(changes):
                if i:
                    new = edit.sources()
                    changed = [key for key in files if new[key] != files[key]]
                    require(len(changed) == int(kind != "unchanged"), "expected a single save or an unchanged request")
                    staged = root.parent / "next"
                    if changed:
                        staged.write_bytes(new[changed[0]])
                    files = new
                    start = perf_counter_ns()
                    if changed:
                        staged.replace(root / changed[0])
                if requests:
                    child.stdin.write((json.dumps({"id": i}) + "\n").encode())
                    child.stdin.flush()
                require(select.select([child.stdout], [], [], 120)[0], f"no reply to edit {i}")
                reply = child.stdout.readline()
                elapsed = (perf_counter_ns() - start) / 1e6
                if not reply.startswith(b"{"):
                    raise ValueError(f"edit {i}: {reply!r}")
                report = json.loads(reply)
                if not requests:
                    require(child.stdout.readline().startswith(b"waiting for a change"), "unexpected response")
                actual = {p.name: digest(p.read_bytes()) for p in root.glob("*.pel")}
                print(json.dumps(dict(index=i, case=kind, symbol=name, files=actual, wall_ms=elapsed,
                                      root=str(root), report=report)), flush=True)
            if not requests:
                require(not select.select([child.stdout], [], [], 0.025)[0], "unexpected output after final save")
        finally:
            if requests:
                child.stdin.close()
            elif child.poll() is None:
                child.send_signal(signal.SIGINT)
            try:
                child.wait(timeout=15)
            except subprocess.TimeoutExpired:
                child.kill()
                raise
        extra = child.stdout.read()
        require(child.returncode == 0 and not extra, f"unclean shutdown ({child.returncode}): {extra[:500]!r}")


def bodies(functions):
    reachable = set()
    pending = ["pel_local.main"]
    while pending:
        name = pending.pop()
        if name not in reachable:
            reachable.add(name)
            pending.extend(functions[name]["calls"])
    defined = {name for name in reachable if functions[name]["kind"] == "body"}
    names = {name.removeprefix("pel_local.").split(".")[0] for name in defined}
    require(len(names) >= 100 and set(SYMBOLS) <= defined, "too few reachable functions")
    return len(defined), len(names)


@cache
def rebuild(tree, edit):
    with tempfile.TemporaryDirectory() as folder:
        home = Path(folder)
        source = home / "toolbox"
        source.mkdir()
        save(source, edit.sources())
        parts, app, inventory = home / "objects", home / "app", home / "inventory.json"
        subprocess.run([tree / "bin/pel", "build", source, "-o", app, "--objects", parts,
                        "--obligations", inventory], stdout=subprocess.DEVNULL, check=True, timeout=120)
        exercise(app, edit)
        data = (parts / "pel.program.o").read_bytes()
        program = app.read_bytes()
        recorded = json.loads(inventory.read_bytes())
        require(recorded["object"]["sha256"] == digest(data)
                and recorded["executable"]["sha256"] == digest(program), "inconsistent inventory")
        expected = {}
        for name in SYMBOLS:
            at, image = component.extract(data, name)
            obj = dict(name=name, at=at, bytes=len(image), sha256=digest(data))
            expected[name] = obj, component.match(program, name, image), digest(image)
        return expected, recorded["inputs"], bodies(recorded["functions"])


def check_inputs(tree, row, edit, inputs, requests):
    actual = {name: digest(text) for name, text in edit.sources().items()}
    require(actual == row["files"] and actual.keys() <= inputs.keys(), "wrong source snapshot")
    complete = {}
    for key, record in inputs.items():
        if key in actual:
            path = Path(row["root"]) / key
            expected = actual[key]
        else:
            path = tree / "lib" / key
            expected = digest(path.read_bytes())
        require(record["sha256"] == expected, f"wrong build input {key}")
        complete[str(path)] = expected
    if requests:
        report = row["report"]
        identical = row["case"] == "unchanged"
        require(report["id"] == row["index"] and report["unchanged"] is identical
                and report["inputs"] == complete, "compiler snapshot mismatch")
        require(("build" in report) != identical, "missing or unexpected build")
        if not identical:
            build = report["build"]
            require(0 <= build["reused"] <= build["total"], "bad compiler counts")


def validate(tree, rows, quick, requests):
    seen = defaultdict(set)
    editions = {}
    prior = {}
    signatures = []
    for i, (row, (kind, subject, edit)) in enumerate(zip(rows, edits(quick, requests), strict=True)):
        why = f"edit {i} ({kind})"
        require((row["index"], row["case"], row["symbol"]) == (i, kind, subject), "wrong " + why)
        source = tuple(sorted(row["files"].items()))
        if kind in FRESH:
            require(source not in editions, "repeated input at " + why)
        if kind in ("earlier", "recovery", "unchanged"):
            require(source in editions, "unseen input at " + why)
        expected, inputs, (size, names) = rebuild(tree, edit)
        check_inputs(tree, row, edit, inputs, requests)
        result = row["report"]
        require(result["scope"] == "components" and result["program_status"] == "open", why)
        work = Counter()
        now = {}
        for name, reply in zip(SYMBOLS, result["components"], strict=True):
            title = f"{why}, {name}"
            require(reply["scope"] == "component" and reply["symbol"] == name and reply["exact_result"] is True
                    and reply["program_status"] == "open", "wrong scope at " + title)
            text = reply["declaration"]
            require(text.split() == edit.contracts()[name].split(), f"{title}, unexpected declaration: {text}")
            answer = reply["component"]
            if kind == "invalid" and name == subject:
                value = edit.extra.removeprefix("result == ")
                refusals = {f"cannot prove postcondition (n == {value})",
                            f"cannot prove postcondition ({value} == n)"}
                require(answer["accepted"] is False and set(answer) == {"accepted", "reason"}
                        and answer["reason"].partition("\n")[0].split(": ", 1)[-1] in refusals,
                        f"{title}, wrong refusal: {answer}")
                work["refusals"] += 1
                continue
            require(answer["accepted"] is True, f"{title}, refused: {answer.get('reason')}")
            obj, program, image = expected[name]
            require(answer["object"] == obj and answer["program"] == program, "stale placement at " + title)
            r = answer["receipt"]
            require(r["Mode"] == "received" and r["OK"] is True and r["Image"] == image and r["Symbol"] == name
                    and r["Bytes"] == obj["bytes"] and r["Linked"] == program["sha256"]
                    and r["Interface"] == digest(text.encode()) and r["Platform"] == program["platform"],
                    "misbound receipt at " + title)
            proof = (name, r["Model"], r["Policy"], r["Interface"], image)
            placed = (proof, obj["sha256"], r["Linked"])
            reused = answer["proof_reused"]
            cached = answer.get("receipt_reused", False)
            require(not reused or proof in seen["proofs"], "unseen proof reused at " + title)
            require(not cached or (reused and placed in seen["receipts"]), "stale receipt at " + title)
            if kind in FRESH and name == subject:
                for key in ("Image", "Policy", "Interface", "Linked"):
                    require(r[key] not in seen[key], f"{title}, repeated {key}")
            if i and name in prior:
                previous = prior[name]
                changed = kind in (*FRESH, "earlier", "dependency") and name == subject
                declared = changed or (kind == "declaration" and name == subject)
                require((image != previous["Image"]) == changed and (r["Policy"] != previous["Policy"]) == declared,
                        "incorrect image or policy invalidation at " + title)
                require((r["Linked"] != previous["Linked"]) == (kind in (*FRESH, "earlier", "dependency", "caller")),
                        "incorrect executable invalidation at " + title)
                work.update(changed_images=changed, changed_policies=declared)
            fields = ("Model", "Reference", "Demands", "Source", "Image", "Policy", "Interface", "Linked")
            now[name] = {key: r[key] for key in fields}
            seen["proofs"].add(proof)
            seen["receipts"].add(placed)
            work.update(accepted=1, proof_reused=reused, receipt_reused=cached)
            if not cached:
                work.update(placements=1, placement_steps=r["Steps"], placement_replayed=r["Replayed"],
                            placement_files=r["Files"], placement_hits=r["Hits"])
        for receipt in now.values():
            for key, value in receipt.items():
                seen[key].add(value)
        build = result.get("build")
        if build:
            work.update(compilations=1, compiled=build["total"] - build["reused"], compiler_reused=build["reused"])
        row.update(work=dict(work), reachable_bodies=size, reachable_names=names)
        require(now == editions.setdefault(source, now), "inconsistent claims at " + why)
        signatures.append(now)
        prior = now
    require(len(seen["Model"]) == 1, "changed model")
    return signatures


def summary(rows):
    groups = defaultdict(list)
    for row in rows:
        groups[row["case"]].append(row)
        if row["case"] in FRESH:
            groups["fresh"].append(row)
    stats = {}
    for key, group in groups.items():
        times = sorted(r["wall_ms"] for r in group)
        work = Counter()
        for row in group:
            work.update(row["work"])
        stats[key] = dict(samples=len(times), median_ms=round(median(times), 3),
                          p95_ms=round(times[math.ceil(0.95 * len(times)) - 1], 3), work=dict(work))
    return stats


def benchmark(args):
    out = args.out.resolve()
    out.mkdir(parents=True)
    trees = {"current": args.tree.resolve()}
    if args.baseline:
        trees = {"baseline": args.baseline.resolve(), **trees}
    order = list(trees) if args.quick else [*trees, *reversed(trees)]
    snapshots = {name: tools(tree) for name, tree in trees.items()}
    idle = timing.Idle(0 if args.quick else args.idle)
    runs, signatures, groups = [], {}, defaultdict(list)
    fixture = {str(p.relative_to(ROOT)): digest(p.read_bytes()) for p in (
        Path(__file__).resolve(), Path(__file__).resolve().with_name("toolbox.py"))}
    for i, name in enumerate(order):
        tree = trees[name]
        label = f"{i}-{name}"
        path = out / (label + ".jsonl")
        command = [sys.executable, "-IB", Path(__file__).resolve(), "--stream", "--tree", tree]
        if args.quick:
            command.append("--quick")
        if args.requests:
            command.append("--requests")
        require(tools(tree) == snapshots[name], "tools changed")
        idle.before(label)
        run = timing.measure(command, log=path, env=dict(os.environ, PEL_CACHE="0", PEL_MODEL="0"),
                             cwd=tree, timeout=600)
        require(run["status"] == 0, f"failed session, see {path}")
        rows = [json.loads(line) for line in path.read_bytes().splitlines()]
        result = validate(tree, rows, args.quick, args.requests)
        require(result == signatures.setdefault(name, result), "inconsistent receipts on repeat")
        require(tools(tree) == snapshots[name], "tools changed")
        groups[name].extend(rows)
        stats = summary(rows)
        run.update(tree=name, log=path.name, cases=stats, reachable_bodies=min(r["reachable_bodies"] for r in rows),
                   reachable_names=min(r["reachable_names"] for r in rows))
        runs.append(run)
        print(label, "fresh", stats["fresh"]["median_ms"], stats["fresh"]["p95_ms"], flush=True)
    report = dict(system=platform.platform(), quick=args.quick, mode="requests" if args.requests else "watch",
                  harness=fixture, environment={"PEL_CACHE": "0", "PEL_MODEL": "0"},
                  trees={k: str(v) for k, v in trees.items()}, order=order, snapshots=snapshots,
                  runs=runs, summary={name: summary(group) for name, group in groups.items()})
    (out / "summary.json").write_text(json.dumps(idle.record(report), indent=2) + "\n")


def main():
    parser = argparse.ArgumentParser(description="Check verified edits to a multi-command Pel project")
    parser.add_argument("--tree", type=Path, default=ROOT)
    parser.add_argument("--baseline", type=Path)
    parser.add_argument("--out", type=Path, required="--stream" not in sys.argv)
    parser.add_argument("--requests", action="store_true", help="explicit requests including identical inputs")
    parser.add_argument("--quick", action="store_true", help="short development series without idle checks")
    parser.add_argument("--idle", default=120, type=int, help="seconds allowed for an idle host, zero for development")
    parser.add_argument("--stream", action="store_true", help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.stream:
        with tempfile.TemporaryDirectory() as home:
            root = Path(home).resolve() / "toolbox"
            root.mkdir()
            stream(args.tree, root, args.quick, args.requests)
    else:
        benchmark(args)


if __name__ == "__main__":
    main()
