import argparse
import hashlib
import json
import math
import platform
import runpy
from pathlib import Path
from statistics import median


ROOT = Path(__file__).resolve().parents[2]
measure = runpy.run_path(str(ROOT / "hol/measure.py"))["measure"]
METRICS = ("wall_s", "cpu_s", "peak_mib")


def require(ok, why):
    if not ok:
        raise ValueError(why)


def sha(p):
    h = hashlib.sha256()
    with p.open("rb") as f:
        for block in iter(lambda: f.read(1048576), b""):
            h.update(block)
    return h.hexdigest()


def inventory(kit, policy, linked):
    files = [p for p in sorted(kit.rglob("*")) if p.is_file()]
    require(files and all(not p.is_symlink() for p in files), "expected complete regular files")
    return dict(kit={str(p.relative_to(kit)): sha(p) for p in files}, policy=sha(policy), linked=sha(linked))


def describe(value, policy, linked):
    require(value["verified"] and value["policy_sha256"] == sha(policy)
            and len(value["linked"]) == 1 and value["linked"][0]["sha256"] == sha(linked), "unverified delivery")
    proofs, shared, steps = 0, 0, 0
    for item in value["exports"].values():
        require(item["verified"] and item["inference_steps"] > 0 and item["checked_theorems"]
                and item["proofs"] > item["shared_model_proofs"] >= 0, "incomplete proof coverage")
        proofs += item["proofs"]
        shared += item["shared_model_proofs"]
        steps += item["inference_steps"]
    require(proofs > shared and value["exports"].keys() == value["body_sha256"].keys(), "incomplete library")
    return dict(exports=len(value["exports"]), proofs=proofs, shared=shared, replayed=proofs - shared, logical_steps=steps)


def summarize(data):
    labels = ["before", "after"]
    require(data["verifiers"].keys() == set(labels) and data["rounds"] > 0 and data["rounds"] % 2 == 0,
            "expected an even number of comparisons and two verifiers")
    costs = {k: [] for k in labels}
    ratios = {k: [] for k in METRICS}
    require(len(data["runs"]) == data["rounds"], "incomplete comparison")
    for i, steps in enumerate(data["runs"]):
        require([s["name"] for s in steps] == (labels if i % 2 == 0 else labels[::-1]), "wrong trial order")
        for row in steps:
            require(row["status"] == 0 and row["receipt"] == data["receipt"]
                    and all(math.isfinite(row[k]) and row[k] > 0 for k in METRICS), "receipt or timing differs")
            costs[row["name"]].append(row)
        for k in METRICS:
            ratios[k].append(costs[labels[0]][-1][k] / costs[labels[-1]][-1][k])
    return dict(medians={l: {k: median(r[k] for r in rows) for k in METRICS} for l, rows in costs.items()},
                paired={k: median(xs) for k, xs in ratios.items()})


def main():
    cli = argparse.ArgumentParser()
    cli.add_argument("output", type=Path)
    cli.add_argument("--library", type=Path, required=True)
    cli.add_argument("--linked", type=Path, required=True)
    cli.add_argument("--policy", type=Path, required=True)
    cli.add_argument("--before", type=Path, required=True)
    cli.add_argument("--after", type=Path, required=True)
    cli.add_argument("--rounds", type=int, default=4)
    args = cli.parse_args()
    if args.rounds <= 0 or args.rounds % 2:
        cli.error("rounds must be positive and even")
    kit, linked, policy = (p.resolve(strict=True) for p in (args.library, args.linked, args.policy))
    tools = dict(before=args.before.resolve(strict=True), after=args.after.resolve(strict=True))
    out = args.output.resolve()
    require(not out.is_relative_to(kit), "benchmark output would change the input library")
    out.mkdir(parents=True)
    data = dict(schema="pel-receiver-cost-1", passed=False, host=platform.platform(),
                verifiers={k: sha(p) for k, p in tools.items()}, rounds=args.rounds,
                inputs=inventory(kit, policy, linked), benchmark=sha(Path(__file__)), runs=[])
    try:
        for i in range(args.rounds):
            steps = []
            data["runs"].append(steps)
            for label in list(tools)[::1 if i % 2 == 0 else -1]:
                log = out / f"{i}-{label}.json"
                run = measure([tools[label], "--library", kit, "--linked", linked.name, "--policy", policy, "--json"],
                              cwd=linked.parent, env={"PATH": "/no-tools"}, log=log, interval=0.02)
                steps.append(dict(run, name=label, receipt=sha(log)))
                require(run["status"] == 0, f"verification failed on {label}")
                value = json.loads(log.read_bytes())
                stats = describe(value, policy, linked)
                require(data.setdefault("receipt", sha(log)) == sha(log)
                        and data.setdefault("coverage", stats) == stats, "different receipt")
                print(i, label, *[run[k] for k in METRICS], flush=True)
        require(inventory(kit, policy, linked) == data["inputs"]
                and data["verifiers"] == {k: sha(p) for k, p in tools.items()}, "inputs changed")
        data["summary"] = summarize(data)
        data["passed"] = True
        print(data["summary"])
    finally:
        (out / "result.json").write_text(json.dumps(data, indent=2, allow_nan=False) + "\n")


if __name__ == "__main__":
    main()
