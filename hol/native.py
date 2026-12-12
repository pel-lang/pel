import argparse
import json
import os
from pathlib import Path
import runpy
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
SYSTEMS = runpy.run_path(str(ROOT / "hol/systems.py"))
require = SYSTEMS["require"]
sha = SYSTEMS["sha"]


def executable(s):
    p = s.example("upcase")
    limited = json.loads(s.run(s.pel, "build", p, "--json", "--memory-mb", "1", reject="memory", name="low memory"))
    require(not limited["ok"] and limited["error"]["kind"] == "memory", "missing memory failure")
    result = json.loads(s.run(s.pel, "build", p, "--json", "--memory-mb", "3072", "--timeout", "300"))
    require(result["ok"] and result["peak_process_mib"] > 0, "missing supervised result")
    review = json.loads(s.run(s.pel, "review", p, "--json"))
    s.run(s.pel, "approve", p, "--expect", review["proposed_lock_sha256"])
    s.run(s.pel, "build", p, env={"PEL_APPROVED": "1"})
    result = {"peak_process_mib": result["peak_process_mib"]}
    for mode, flags in (("linux", []), ("serve", ["--serve"])):
        policy = s.work / f"{mode}.policy"
        bundle = s.work / f"{mode}.pack"
        exe = s.work / f"{mode}.elf"
        s.run(s.pel, "policy", p, "-o", policy, *flags)
        s.run(s.pel, "pack", p, "-o", bundle, *flags)
        receipt = json.loads(s.run(s.verifier, bundle, "--policy", policy, "--elf", p / f"build/upcase.{mode}",
                                   "--extract", exe, "--json", env={"PATH": "/no-tools"}))
        claim = "program_traces" if mode == "linux" else "program_serves"
        require(receipt["verified"] and claim in receipt["checked_theorems"] and
                sha(exe) == receipt["elf_sha256"] and sha(policy) == receipt["policy_sha256"], "wrong delivery")
        data = bytes(range(256)) * (1024 if mode == "linux" else 4097)
        require(s.run(exe, source=data) == data.upper(), f"wrong {mode} response")
        result[mode] = receipt
    s.run(s.verifier, bundle, "--policy", s.work / "linux.policy", reject="bundle target differs")
    return result


def applications(s, jobs):
    for name in ("mapapi", "hashmap", "stream", "ledgercli", "ledgerservice"):
        s.example(name)
    policy = s.work / "retained"
    flags = ["--json", "--fast", "--jobs", str(jobs)]
    s.run(s.pel, "policy", "--app", s.work / "ledgerservice", "-o", policy, *flags)
    before = {p.stem: sha(p) for p in policy.glob("*.json")}
    require(before.keys() == {"ledger", "stream"}, "incomplete policy")
    result = {}
    for name in ("ledgercli", "ledgerservice"):
        kit = s.work / (name + ".app")
        built = json.loads(s.run(s.pel, "build", "--app", s.work / name, "--policies", policy, "-o", kit, *flags))
        host = kit / "linux-arm64" / name
        libraries = ["ledger", "stream"] if name == "ledgerservice" else ["ledger"]
        require(built["verified_libraries"] == libraries and not built["verified_host"] and
                built["executables"] == {"linux-arm64": sha(host)}, "missing library or link claim")
        for key in libraries:
            replay = s.verify(kit / "libraries" / key, policy / (key + ".json"), [host])
            require(replay["verified"] and replay["policy_sha256"] == before[key], "missing library proof")
        count = SYSTEMS["application_test"](s, kit, name, name, "linux-arm64")
        result[name] = dict(executable=sha(host), commands=count, libraries=libraries, verified_host=False)
    require(before == {p.stem: sha(p) for p in policy.glob("*.json")}, "policy changed")
    return result


def main():
    installed = ROOT.parents[1] / "bin" if ROOT.parent.name == "share" else ROOT / "target/release"
    cli = argparse.ArgumentParser(description="Check a native Linux ARM64 installation on copies of the examples.")
    cli.add_argument("--bin", type=Path, default=installed)
    cli.add_argument("--cache", type=Path)
    cli.add_argument("--jobs", type=int, default=2)
    cli.add_argument("--timeout", type=int, default=900)
    cli.add_argument("--report", type=Path)
    cli.add_argument("--phase", choices=["executable", "applications", "modules"])
    args = cli.parse_args()
    if sys.platform != "linux" or os.uname().machine not in ("aarch64", "arm64"):
        cli.error("this check needs Linux ARM64")
    if args.jobs < 1 or args.timeout < 1:
        cli.error("jobs and timeout must be positive")
    args.kernel = None
    start = time.monotonic()
    report = {}
    with tempfile.TemporaryDirectory(prefix="pel native ") as work:
        s = SYSTEMS["Suite"](args, Path(work))
        if args.phase in (None, "executable"):
            report["executable"] = executable(s)
            print("Native compiler and receiver passed", flush=True)
        if args.phase in (None, "applications"):
            report["applications"] = applications(s, args.jobs)
            print("Native library and application checks passed", flush=True)
        if args.phase in (None, "modules"):
            report["modules"] = SYSTEMS["modules"](s, native=True)
            print("Native Pel program package checks passed", flush=True)
        report["commands"] = s.commands
    report["seconds"] = round(time.monotonic() - start, 3)
    if args.report:
        args.report.write_text(json.dumps(report, indent=2) + "\n")
    print(f"Native checks passed in {report['seconds']}s")


if __name__ == "__main__":
    main()
