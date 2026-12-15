import argparse
import json
from pathlib import Path
import runpy
import sys


HERE = Path(__file__).resolve().parent
KIT = HERE.parent / "benchmarks/editloop"
dev = runpy.run_path(str(HERE / "devloop.py"))
budget = runpy.run_path(str(HERE / "editbudget.py"))
scratch = runpy.run_path(str(HERE / "benchwork.py"))
require, sha = dev["require"], dev["sha"]


def directory(root, name):
    subdir = root / name
    subdir.mkdir()
    return subdir


def run(work, tools, result, keep, idle):
    jobs, count = result["jobs"], result["edits"]
    sessions = budget["sessions"]
    cache = work / "cache"
    trials = result["trials"] = {}
    for fixture in budget["FIXTURES"]:
        print(f"Checking {fixture}, {count} fresh edits", flush=True)
        trial = trials[fixture] = dict(schema="pel-edit-session-2", fixture=fixture, passed=False,
                                       compiler=budget["MODE"])
        sessions["trial"](trial, directory(work, fixture), tools, jobs, cache, count, keep, idle)
        trial["passed"] = True
        stats = trial["summary"]
        print(f"{fixture}: median {stats['wall_s']['p50']:.3f}s p95 {stats['wall_s']['p95']:.3f}s "
              f"CPU {stats['cpu_s']['p50']:.3f}s peak {stats['peak_mib']['maximum']:.1f} MiB", flush=True)
    print("Checking dependencies, settings, approvals and generic instances", flush=True)
    changes = runpy.run_path(str(KIT / "changes.py"))["trial"]
    result["changes"] = changes(directory(work, "changes"), tools, jobs, cache)
    print("Comparing with clean full builds, including independent Go and Python replay", flush=True)
    before = result["full"] = dict(schema="pel-edit-baseline-1", fixture="slice", proposal="compare", passed=False, replay=True)
    control = directory(work, "full")
    sessions["base"]["trial"](before, control, tools, jobs, None, count, True)
    sample = trials["slice"]
    result["comparison"] = sessions["compare"](sample["phases"], before, sample)
    print("Checking resident prover equivalence and checker invalidation", flush=True)
    build = control / "project/build"
    worker = runpy.run_path(str(KIT / "worker.py"))["trial"]
    result["worker"] = worker(tools / "pel-prover", build, "main", directory(work, "worker"), 4, True)
    invalidate = runpy.run_path(str(KIT / "invalidate.py"))["run"]
    result["invalidation"] = invalidate(tools / "pel-check", build / "main_body.holproof", directory(work, "invalid"))


def main():
    ap = argparse.ArgumentParser(description="Check independently verified edit latency and proof cache invalidation.")
    ap.add_argument("output", type=Path)
    ap.add_argument("--bin", type=Path, default=dev["DEFAULT_BIN"])
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--edits", type=int, default=20)
    ap.add_argument("--keep-work", action="store_true", help="retain projects, private proofs and caches")
    ap.add_argument("--budget", type=Path, nargs="?", const=HERE / "edit.json")
    args, idle = scratch["options"](ap)
    output, tools = args.output.resolve(), args.bin.resolve()
    if output.exists() or not 1 <= args.jobs <= 64 or not 1 <= args.edits <= 1024:
        ap.error("choose a new output directory, 1 to 64 jobs and 1 to 1024 edits")
    limits = json.loads(args.budget.read_bytes()) if args.budget else None
    if limits and (args.jobs != limits["jobs"] or args.edits != limits["edits"]):
        ap.error("match --jobs and --edits to the budget")
    identity = dev["identity"](tools, HERE)
    result = dict(schema="pel-editcheck-1", passed=False, jobs=args.jobs, edits=args.edits,
                  keep_work=args.keep_work, **identity)
    output.mkdir(parents=True)
    try:
        with scratch["workspace"](output, result, not args.keep_work) as work:
            run(work, tools, result, args.keep_work, idle)
            require(dev["identity"](tools, HERE) == identity, "editor or replay tools changed during trial")
            result["budget"] = budget["assess"](result, limits)
            if args.budget:
                result["budget"]["sha256"] = sha(args.budget)
            require(result["budget"]["passed"], "edit regression\n" + "\n".join(result["budget"]["failures"]))
        result["passed"] = True
    except (OSError, ValueError, KeyError) as error:
        result["error"] = str(error)
        sys.exit(str(error))
    finally:
        idle.record(result)
        (output / "result.json").write_text(json.dumps(result, allow_nan=False, indent=2) + "\n")
    print(f"Passed edit checks in {output}")


if __name__ == "__main__":
    main()
