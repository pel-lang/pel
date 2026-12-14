import argparse
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import sys


HERE = Path(__file__).resolve().parent
upgrade = runpy.run_path(str(HERE / "upgrade.py"))
ROLES = upgrade["ROLES"]
sha, require = upgrade["sha"], upgrade["require"]
CHECKERS = {"macos": "pel-tools/bin/pel-verify", "linux": "pel-tools-linux-arm64/bin/pel-verify"}
ARTIFACTS = ("model_sha256", "policy_sha256", "pack_sha256", "elf_sha256")


def routes(checkers, deliveries, withdrawn):
    available = [k for k in reversed(ROLES) if not withdrawn.intersection(checkers[k].values())]
    result = {}
    for label in ROLES:
        blocked = [k for k in ARTIFACTS if deliveries[label][k] in withdrawn]
        if not available:
            blocked.append("verifier")
        result[label] = dict(blocked=blocked, verifier=None if blocked else available[0])
    return result


def scenarios(checkers, deliveries):
    return {
        "control": set(),
        "previous_host": {checkers["previous"]["macos"]},
        "previous_guest": {checkers["previous"]["linux"]},
        "candidate_host": {checkers["candidate"]["macos"]},
        "candidate_guest": {checkers["candidate"]["linux"]},
        "all_receivers": {pair["macos"] for pair in checkers.values()},
        "model": {deliveries["previous"]["model_sha256"]},
        "policy": {deliveries["previous"]["policy_sha256"]},
        "bundle": {deliveries["previous"]["pack_sha256"]},
        "executable": {deliveries["previous"]["elf_sha256"]},
    }


def guest(text, receipt):
    lines = [s for s in text.splitlines() if s.startswith(("PEL LINUX VERIFIED ", "PEL LINUX PASS "))]
    require(lines == [f'PEL LINUX VERIFIED {receipt["inference_steps"]} {receipt["elf_sha256"]}', "PEL LINUX PASS 8"],
            "Linux recheck did not reproduce the approved program and execution count")
    return dict(steps=receipt["inference_steps"], sha256=receipt["elf_sha256"], cases=8)


def stage(source, target, expected, executable=False):
    require(not target.exists(), "expected a fresh private destination")
    shutil.copyfile(source, target)
    require(sha(target) == expected, f"unexpected contents of {target.name}")
    target.chmod(0o500 if executable else 0o400)
    return target


def prepare(args, result):
    releases, checkers, deliveries, files = {}, {}, {}, {}
    for role in ROLES:
        root, pin = getattr(args, role), getattr(args, role + "_sha256")
        items, hashes, releases[role] = upgrade["inspect_release"](root, pin)
        files[role] = items
        checkers[role] = {k: hashes[name] for k, name in CHECKERS.items()}
        require(hashes["pel-tools/share/pel/linux-arm64/pel-verify"] == checkers[role]["linux"],
                "guest verifier differs between installations")
        deliveries[role] = upgrade["receipt"](items["demo/reviewed.json"], items["demo/candidate.pack"],
                                              items["demo/checked.elf"], json.loads(items["demo/verification.json"].read_bytes()))
    require(args.previous_sha256 != args.candidate_sha256, "expected two separate releases")
    require({d["policy_sha256"] for d in deliveries.values()} == {args.policy_sha256} == {sha(args.policy)},
            "each delivery must have the separately retained policy")
    result.update(releases=releases, checkers=checkers, deliveries=deliveries, kernel_sha256=sha(args.kernel))
    return files


def run(key, command, folder, measurements, *, host=False):
    log = folder / f"{key}.log"
    env = dict(PATH="/nonexistent", TMPDIR=str(folder)) if host else {
        k: value for k, value in os.environ.items() if not k.startswith("PEL_")
    }
    require(key not in measurements, "duplicate recheck")
    row = measurements[key] = upgrade["measure"](command, env=env, cwd=folder, log=log)
    require(row["status"] == 0, f"{key} failed, see {log.name}")
    row["log_sha256"] = sha(log)
    return log.read_text()


def execute(args, folder, files, result, blocked, role, label):
    pair = result["checkers"][role]
    artifact = result["deliveries"][label]
    require(not blocked.intersection(pair.values()) and not any(artifact[k] in blocked for k in ARTIFACTS),
            "cannot run a withdrawn verifier or delivery")
    folder.mkdir()
    tools = {k: stage(files[role][name], folder / k, pair[k], True) for k, name in CHECKERS.items()}
    policy = stage(args.policy, folder / "reviewed.json", args.policy_sha256)
    pack = stage(files[label]["demo/candidate.pack"], folder / "bundle.pack", artifact["pack_sha256"])
    dest = folder / "rechecked.elf"
    measurements = {}
    text = run("macos", [tools["macos"], pack, "--policy", policy, "--extract", dest, "--json"],
               folder, measurements, host=True)
    fresh = upgrade["receipt"](policy, pack, dest, json.loads(text))
    require(fresh == artifact and dest.read_bytes() == files[label]["demo/checked.elf"].read_bytes(),
            "rechecked delivery differs from the retained result")
    require(sha(args.kernel) == result["kernel_sha256"], "kernel changed before recheck")
    text = run("linux", [*upgrade["PY"], HERE / "linux.py", "--kernel", args.kernel, "--receiver",
                         tools["linux"], pack, policy], folder, measurements)
    execution = guest(text, fresh)
    require(sha(policy) == args.policy_sha256 and sha(pack) == artifact["pack_sha256"]
            and {k: sha(file) for k, file in tools.items()} == pair, "inputs changed during recheck")
    return dict(macos=fresh, linux=execution, measurements=measurements)


def exercise(args, work, result):
    files = prepare(args, result)
    checkers, deliveries = result["checkers"], result["deliveries"]
    tests = scenarios(checkers, deliveries)
    if args.withdraw:
        known = {pair[k] for pair in checkers.values() for k in CHECKERS}
        known.update(item[k] for item in deliveries.values() for k in ARTIFACTS)
        require(set(args.withdraw) <= known, "withdrawn digest does not match these releases")
        tests = {"requested": set(args.withdraw)}
    cases = result["cases"] = {}
    for name, denied in tests.items():
        decisions = routes(checkers, deliveries, denied)
        cases[name] = dict(withdrawn=sorted(denied), deliveries=decisions)
        for label, row in decisions.items():
            role = row["verifier"]
            if role is not None:
                path = work / f"{name}-{label}"
                row["rechecked"] = execute(args, path, files, result, denied, role, label)
                print(f"{name} {label} rechecked by {role}", flush=True)
            else:
                print(f"{name} {label} blocked by {', '.join(row['blocked'])}", flush=True)
    for role in ROLES:
        upgrade["inspect_release"](getattr(args, role), getattr(args, role + "_sha256"))
    require(sha(args.kernel) == result["kernel_sha256"] and sha(args.policy) == args.policy_sha256,
            "kernel or retained approval changed")


def validate(result, *, output=None):
    require(result["schema"] == "pel-revalidation-1" and result["passed"] is True
            and type(result["drill"]) is bool, "incomplete revalidation")
    checkers, deliveries = result["checkers"], result["deliveries"]
    require(set(result["releases"]) == set(deliveries) == set(checkers) == set(ROLES)
            and all(set(pair) == set(CHECKERS) for pair in checkers.values())
            and len({v["manifest_sha256"] for v in result["releases"].values()}) == 2
            and len({v["policy_sha256"] for v in deliveries.values()}) == 1
            and len({v["model_sha256"] for v in deliveries.values()}) == 1, "invalid revalidation inputs")
    known = {pair[k] for pair in checkers.values() for k in CHECKERS}
    known.update(item[k] for item in deliveries.values() for k in ARTIFACTS)
    require(all(re.fullmatch("[a-f0-9]{64}", d) for d in known), "invalid digest")
    expected = scenarios(checkers, deliveries) if result["drill"] else {"requested": set(result["requested"])}
    require(result["cases"].keys() == expected.keys() and (result["drill"] or expected["requested"] and
            expected["requested"] <= known), "missing withdrawal scenario")
    total = 0
    logs = set()
    for name, denied in expected.items():
        case = result["cases"][name]
        require(sorted(denied) == case["withdrawn"] and case["deliveries"].keys() == deliveries.keys(),
                "different withdrawals or deliveries")
        for label, row in case["deliveries"].items():
            original = deliveries[label]
            eligible = [k for k in ROLES if all(h not in denied for h in checkers[k].values())]
            reasons = [k for k in ARTIFACTS if original[k] in denied]
            if not eligible:
                reasons.append("verifier")
            if reasons:
                require(row == dict(blocked=reasons, verifier=None), "withdrawn result must be blocked")
                continue
            require(row["blocked"] == [] and row["verifier"] == eligible[-1], "incorrect replacement verifier")
            evidence = row["rechecked"]
            require(evidence["macos"] == original and evidence["linux"] == dict(
                    steps=original["inference_steps"], sha256=original["elf_sha256"], cases=8),
                    "delivery receipt differs across hosts")
            require(evidence["measurements"].keys() == CHECKERS.keys(), "missing platform")
            for platform, m in evidence["measurements"].items():
                require(type(m["status"]) is int and m["status"] == 0 and re.fullmatch("[0-9a-f]{64}", m["log_sha256"])
                        and min(m["wall_s"], m["cpu_s"], m["peak_mib"]) > 0, "invalid measurement")
                file = f"{name}-{label}/{platform}.log"
                logs.add(file)
                if output is not None:
                    text = upgrade["check_file"](output, file, m["log_sha256"]).read_text()
                    if platform == "linux":
                        guest(text, original)
                    else:
                        require(json.loads(text) == {k: v for k, v in original.items()
                                                     if k not in ("model_sha256", "pack_sha256")}, "different host receipt")
            total += 1
    if output is not None:
        require({str(p.relative_to(output)) for p in output.rglob("*")
                 if p.is_file() and p not in (output / "result.json", output / "SHA256SUMS")} == logs,
                "unexpected retained files")
    return dict(scenarios=len(expected), rechecked=total, blocked=2 * len(expected) - total, linux_cases=8 * total)


def main():
    parser = argparse.ArgumentParser(description="Recheck retained batch deliveries with non-withdrawn verifiers.")
    parser.add_argument("output", type=Path)
    for key in (*ROLES, "policy"):
        parser.add_argument("--" + key, type=Path, required=True)
        parser.add_argument("--" + key + "-sha256", required=True)
    parser.add_argument("--kernel", type=Path, default=os.environ.get("PEL_LINUX_KERNEL"))
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--drill", action="store_true", help="simulate each withdrawal independently on trusted test kits")
    mode.add_argument("--withdraw", action="append", metavar="SHA256", help="exclude this digest from every check")
    args = parser.parse_args()
    if not args.kernel:
        parser.error("provide a local Linux ARM64 kernel with --kernel or PEL_LINUX_KERNEL")
    for key in (*ROLES, "policy", "kernel"):
        setattr(args, key, getattr(args, key).resolve(strict=True))
    output = args.output.resolve()
    output.mkdir(parents=True)
    result = dict(schema="pel-revalidation-1", passed=False, drill=args.drill, requested=sorted(set(args.withdraw or [])),
                  scripts={k: sha(HERE / k) for k in ("revalidate.py", "upgrade.py", "linux.py")})
    try:
        with upgrade["workspace"](output, result, True) as work:
            exercise(args, work, result)
        result["summary"] = validate(dict(result, passed=True), output=output)
        result["passed"] = True
    except (OSError, KeyError, ValueError, TypeError) as error:
        result["error"] = str(error)
        sys.exit(str(error))
    finally:
        (output / "result.json").write_text(json.dumps(result, indent=2, allow_nan=False) + "\n")
    with (output / "SHA256SUMS").open("x") as listing:
        for file in sorted(output.rglob("*")):
            if file.is_file() and file != Path(listing.name):
                listing.write(f"{sha(file)}  {file.relative_to(output)}\n")
    print(json.dumps(result["summary"]))
    if not args.drill and result["summary"]["blocked"]:
        sys.exit(2)


if __name__ == "__main__":
    main()
