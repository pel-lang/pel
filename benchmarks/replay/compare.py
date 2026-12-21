import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import runpy
from statistics import geometric_mean, median
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
bench = runpy.run_path(str(ROOT / "hol/runbench.py"))
budget = runpy.run_path(str(ROOT / "hol/runbudget.py"))
measure = runpy.run_path(str(ROOT / "hol/measure.py"))["measure"]
require = bench["require"]
TOOLS = ("before", "after")
COSTS = ("wall_s", "cpu_s", "peak_mib")
SCHEMA = "pel-verifier-comparison-1"
SOURCES = ("check.go", "policy.go", "abi.go", "records.go", "delivery.go", "library.go", "artifact.go")


def canonical(obj):
    return (json.dumps(obj, indent=2, ensure_ascii=False, allow_nan=False) + "\n").encode()


def checksum(obj):
    return hashlib.sha256(canonical(obj)).hexdigest()


def verifier(root):
    return {name: digest(root / "hol" / name) for name in SOURCES}


def digest(path):
    with path.open("rb") as src:
        return hashlib.file_digest(src, "sha256").hexdigest()


def inputs():
    return {str(p.relative_to(ROOT)): digest(p) for p in [
        Path(__file__).resolve(), Path(__file__).resolve().with_name("prepare.py"),
        *(ROOT / "hol" / name for name in ("guard.py", "measure.py", "runbench.py", "runbudget.py"))
    ]}


def inventory(folder, policy):
    files = {}
    for path in sorted(folder.rglob("*")):
        require(not path.is_symlink(), "unexpected link in verification inputs")
        if path.is_file():
            files[path.relative_to(folder).as_posix()] = digest(path)
    return dict(files=files, policy=digest(policy), accepted=json.loads(policy.read_bytes()))


def check_receipt(case):
    receipt = case["result"]
    files = case["files"]
    exports = receipt["exports"]
    name = receipt["name"]
    policy = case["accepted"]
    require(case["receipt"] == checksum(receipt) and case["policy"] == checksum(policy)
            and receipt["format"] == "pel-library-1" and receipt["abi"] in ("arm64-registers-1", "arm64-records-1")
            and all(receipt[k] == policy[k] for k in ("format", "name", "abi")) and exports.keys() == policy["exports"].keys()
            and receipt["verified"] is True and case["policy"] == receipt["policy_sha256"]
            and bool(exports) and exports.keys() == receipt["body_sha256"].keys()
            and receipt["files_sha256"].keys() == {name + ".h", name + ".rs",
                                                   "linux-arm64/lib" + name + ".a", "macos-arm64/lib" + name + ".a"}
            and all(files.get(k) == d for k, d in receipt["files_sha256"].items())
            and all(budget["digest"](s) for s in (*files.values(), case["policy"], case["receipt"])),
            "invalid verification receipt")
    shared = [entry["shared_model_proofs"] for entry in exports.values()]
    require(re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*", name)
            and (not any(shared) or shared.count(0) == 1 and len(set(shared)) == 2), "inconsistent model")
    require(files.keys() == receipt["files_sha256"].keys() | {"proofs/shared.model"} |
            {"proofs/" + symbol + ".pack" for symbol in exports}, "invalid kit inventory")
    for symbol, entry in exports.items():
        approved = policy["exports"][symbol]
        claims = entry["checked_theorems"]
        required = {"program_machine_code", "program_sized"}
        if approved.get("read_window") is not None:
            required.update(("program_read_window", "program_read_code"))
        if receipt["abi"] == "arm64-records-1":
            required.update(("buffer_machine_code", "buffer_installed", "buffer_keeps"))
        require(symbol.startswith(name + "_") and entry["verified"] is True and approved["format"] == entry["target"]
                and entry["policy_sha256"] == checksum(approved) and entry["stack_bytes"] == approved["stack_bytes"]
                and approved["axioms"] == ["eta", "infinity", "select"]
                and all(budget["digest"](v) for v in approved["theorem_sha256"].values())
                and all(type(entry[k]) is int for k in ("proofs", "shared_model_proofs", "inference_steps", "stack_bytes"))
                and entry["stack_bytes"] >= 0
                and entry["inference_steps"] >= entry["proofs"] > entry["shared_model_proofs"] >= 0
                and len(claims) == len(set(claims)) and required <= set(claims) == approved["theorem_sha256"].keys()
                and entry["function_sha256"] == receipt["body_sha256"][symbol]
                and budget["digest"](entry["function_sha256"]), "incomplete replay of " + symbol)


def schedule(cases, rounds):
    names = tuple(sorted(cases))
    for i in range(rounds):
        start = (i // 2) % len(names)
        for j, name in enumerate(names[start:] + names[:start]):
            for tool in TOOLS if (i + j) % 2 == 0 else TOOLS[::-1]:
                yield f"{i}/{name}/{tool}", name, tool


def summarize(report):
    results = {}
    for name in report["cases"]:
        costs = {tool: [row["cost"] for row in report["runs"] if row["case"] == name and row["tool"] == tool]
                 for tool in TOOLS}
        results[name] = {}
        for key in COSTS:
            values = {tool: [c[key] for c in costs[tool]] for tool in TOOLS}
            before, after = (values[tool] for tool in TOOLS)
            ratio = [b / a for a, b in zip(before, after, strict=True)]
            results[name][key] = dict(before=median(before), after=median(after),
                                      ratio=median(ratio), low=min(ratio), high=max(ratio))
    return dict(cases=results, ratio={k: geometric_mean(r[k]["ratio"] for r in results.values()) for k in COSTS})


def validate(report, retained=False):
    rounds = report["rounds"]
    cases = report["cases"]
    tools = report["tools"]
    require(report["schema"] == SCHEMA and report["inputs"] == inputs() and cases and type(rounds) is int
            and 2 <= rounds <= 100 and rounds % 2 == 0 and report["gomaxprocs"] == 4
            and set(tools) == set(TOOLS) and tools["before"] != tools["after"]
            and all(budget["digest"](v) for v in tools.values()), "invalid benchmark inputs")
    sources = report["source"]
    require(set(sources) == set(TOOLS) and all(set(src) == set(SOURCES)
            and all(budget["digest"](v) for v in src.values()) for src in sources.values())
            and {k for k in SOURCES if sources["before"][k] != sources["after"][k]} == {"check.go"}
            and report["host"]["go"].startswith("go version ") and report["host"]["cpu"],
            "the verifier sources differ outside the checker")
    if retained:
        require(report["passed"] is True and "idle" in report and rounds >= 6, "incomplete verifier comparison")
    for name, case in cases.items():
        require(re.fullmatch(r"[a-z][a-z0-9_-]*", name), "invalid case")
        check_receipt(case)
    stages = []
    for (key, name, tool), run in zip(schedule(cases, rounds), report["runs"], strict=True):
        require((run["label"], run["case"], run["tool"], run["verifier"], run["receipt"]) ==
                (key, name, tool, tools[tool], cases[name]["receipt"]), "wrong comparison order, input or result")
        stages.append(key)
        budget["check_build"](run["cost"])
    if "idle" in report:
        require(list(report["idle"]["groups"]) == stages, "incomplete idle checks")
        budget["check_pauses"](report["idle"], stages)
    require(report["summary"] == summarize(report), "incorrect comparison summary")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("--baseline", type=Path, required=True,
                        help="Pel checkout differing only in hol/check.go among verifier sources")
    parser.add_argument("--case", nargs=3, action="append", metavar=("NAME", "KIT", "POLICY"), required=True)
    parser.add_argument("--rounds", type=int, default=6)
    parser.add_argument("--wait-idle", type=int, default=900)
    args = parser.parse_args()
    out = args.output.resolve()
    roots = dict(before=args.baseline.resolve(), after=ROOT)
    cases = {k: (Path(d).resolve(), Path(p).resolve()) for k, d, p in args.case}
    require(len(cases) == len(args.case) and all(re.fullmatch(r"[a-z][a-z0-9_-]*", n) for n in cases)
            and 2 <= args.rounds <= 100 and args.rounds % 2 == 0, "invalid case name or round count")
    idle = bench["Idle"](args.wait_idle)
    report = dict(schema=SCHEMA, passed=False, inputs=inputs(), rounds=args.rounds, gomaxprocs=4,
                  host=dict(system=platform.system(), release=platform.release(), machine=platform.machine(),
                            go=subprocess.check_output(["go", "version"], text=True).strip(),
                            cpu=(subprocess.check_output(["sysctl", "-n", "machdep.cpu.brand_string"], text=True).strip()
                                 if platform.system() == "Darwin" else platform.processor() or platform.machine())),
                  source={k: verifier(r) for k, r in roots.items()}, cases={k: inventory(*v) for k, v in cases.items()}, runs=[])
    out.mkdir(parents=True)
    env = dict(os.environ, GOMAXPROCS="4")
    with tempfile.TemporaryDirectory(dir=out, suffix=".noindex") as raw:
        scratch = Path(raw)
        env["TMPDIR"] = raw
        tools = {k: scratch / k for k in TOOLS}
        for k, root in roots.items():
            subprocess.run(["go", "build", "-trimpath", "-o", tools[k], *("hol/" + n for n in SOURCES)],
                           cwd=root, env=dict(env, CGO_ENABLED="0", GOFLAGS=""), check=True)
        report["tools"] = {k: digest(t) for k, t in tools.items()}
        require(len(set(report["tools"].values())) == 2, "expected two distinct verifiers")
        for key, name, tool in schedule(cases, args.rounds):
            kit, policy = cases[name]
            case = report["cases"][name]
            log = scratch / "receipt.json"
            idle.before(key)
            cost = measure([tools[tool], "--library", kit, "--policy", policy, "--json"],
                           log=log, cwd=scratch, interval=.02, env=env)
            require(cost["status"] == 0, f"{key} failed, {log.read_bytes()[-256:]!r}")
            sha = digest(log)
            if "receipt" not in case:
                case.update(receipt=sha, result=json.loads(log.read_bytes()))
                check_receipt(case)
            require(sha == case["receipt"], "verification receipts differ for " + name)
            report["runs"].append(dict(label=key, case=name, tool=tool, verifier=report["tools"][tool],
                                       receipt=sha, cost=cost))
            print(key, *[cost[k] for k in COSTS], flush=True)
        for name, entry in cases.items():
            require(all(v == report["cases"][name][k] for k, v in inventory(*entry).items()), "case changed during replay")
        require(report["source"] == {k: verifier(r) for k, r in roots.items()}
                and report["tools"] == {k: digest(t) for k, t in tools.items()}, "verifier changed during replay")
    idle.record(report)
    report["summary"] = summarize(report)
    validate(report)
    report["passed"] = True
    (out / "result.json").write_text(json.dumps(report, indent=2, allow_nan=False) + "\n")
    print(report["summary"]["ratio"], flush=True)


if __name__ == "__main__":
    main()
