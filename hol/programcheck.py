import argparse
import json
import os
from pathlib import Path
import re
import runpy
import subprocess

ROOT = Path(__file__).resolve().parents[1]


def setup(description):
    parser = argparse.ArgumentParser(description=description)
    parser.add_argument("--bin", type=Path, required=True)
    parser.add_argument("--work", type=Path, required=True)
    parser.add_argument("--cache", type=Path, default=os.environ.get("PEL_CACHE"))
    parser.add_argument("--kernel", type=Path, default=os.environ.get("PEL_LINUX_KERNEL"))
    parser.add_argument("--guest-verifier", type=Path)
    parser.add_argument("--host-only", action="store_true")
    parser.add_argument("--jobs", type=int, choices=range(1, 5), default=1)
    args = parser.parse_args()
    if not args.host_only and not args.kernel:
        parser.error("supply --kernel or PEL_LINUX_KERNEL for guest tests")
    system = runpy.run_path(str(ROOT / "hol/systems.py"))
    args.receiver = not args.host_only
    args.timeout = 900
    args.kernel = args.kernel.resolve(strict=True) if args.receiver else None
    work = args.work.resolve()
    work.mkdir(parents=True)
    suite = system["Suite"](args, work)
    limits = {"PEL_CLAUSE_SECS": "200", "PEL_SEP_SECS": "900"}
    suite.env.update({name: os.environ.get(name, seconds) for name, seconds in limits.items()})
    suite.env.update(PEL_FAST="1", PEL_FURTHEST="1")
    verifier = (args.guest_verifier or system["receiver_path"](args.bin)).resolve(strict=True) if args.receiver else None
    return system, suite, verifier


def project(folder, name, inputs):
    path = folder / name
    path.mkdir(parents=True)
    for filename, source in inputs.items():
        (path / filename).write_bytes(source)
    return path


def deliver(system, suite, target, sample):
    commands = system["COMMANDS"]
    image, pack, policy, model, receipt = system["executable_delivery"](suite, target.name, False, command=sample)
    spec = json.loads(policy.read_bytes())
    digest = commands["digest"]
    if (spec["format"] != commands["TARGET"] or set(spec["axioms"]) != {"infinity", "select", "eta"}
            or spec["output"] != "workspace" or set(spec["theorem_sha256"]) != commands["CLAIMS"]
            or set(receipt["checked_theorems"]) != commands["CLAIMS"]
            or receipt["inference_steps"] <= 0 or receipt["stack_bytes"] != spec["stack_bytes"]
            or spec["stack_bytes"] <= 0 or receipt["elf_sha256"] != digest(image)
            or receipt["policy_sha256"] != digest(policy)):
        raise ValueError("unexpected command receipt for " + target.name)
    return image, dict(sources=commands["sources"](target), bundle=digest(pack), model=digest(model),
                       receipt=receipt, translations=system["LANGUAGE"]["translations"](suite, target))


def refusal(suite, path, name, required):
    run = subprocess.run([suite.pel, "build", path], env=suite.env, cwd=suite.work, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, timeout=suite.timeout)
    (path.parent / "build.log").write_bytes(run.stdout)
    output = run.stdout.decode().replace(str(suite.work), "")
    if (run.returncode != 1 or not all(s in output for s in required)
            or re.search(r"longer than|timed out|timeout|out of memory|no labels|budget ran out", output, re.I)):
        raise ValueError("unexpected result for " + name + "\n" + output[-1800:])
    print("rejected", name, required[-1], flush=True)


def finish(system, suite, verifier, data):
    labels = [row[0] for row in suite.guests]
    if not labels or len(labels) != len(set(labels)):
        raise ValueError("missing or duplicate guest cases")
    if verifier:
        if not suite.services or set(row[0] for row in suite.services) != set(row[1] for row in suite.guests):
            raise ValueError("not every guest executable has a receipt")
        digest = system["COMMANDS"]["digest"]
        data["kernel"] = digest(suite.kernel)
        data["guest_verifier"] = digest(verifier)
        linux = runpy.run_path(str(ROOT / "hol/linux.py"))
        text = linux["test"](suite.kernel, suite.guests, verifier=verifier, services=suite.services)
        actual = [line for line in text.splitlines() if line.startswith("PEL ENDPOINTS ")]
        if actual != system["COMMANDS"]["endpoint_log"](suite.guests, False):
            raise ValueError("Linux results differ from the expected cases")
        data["guest"] = labels
    else:
        data["guest"] = None
    (suite.work / "result.json").write_text(json.dumps(data, indent=2) + "\n")
