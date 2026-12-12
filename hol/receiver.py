import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
import time


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(ok, message):
    if not ok:
        raise ValueError(message)


def collect(work, count):
    record = json.loads((work / "results.json").read_text())
    require(len(record["cases"]) == count == record["passed"], "trial must have passed")
    for name, row in sorted(record["cases"].items()):
        directory = work / name
        bundle = directory / "receiver/candidate.pack"
        policy = directory / "receiver/reviewed.json"
        expected = json.loads((directory / "replay.log").read_text())
        require(row["passed"] and expected["verified"] and expected["elf_sha256"] == row["elf"]
                and expected["policy_sha256"] == row["policy"] == sha(policy)
                and expected["inference_steps"] == row["inferences"], f"record differs for {name}")
        yield bundle, policy, expected


def main():
    parser = argparse.ArgumentParser(description="Compare shared checks against the 30 standalone receipts.")
    parser.add_argument("--verifier", required=True, type=Path)
    parser.add_argument("--baseline", required=True, type=Path)
    parser.add_argument("--revisions", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--separate", action="store_true", help="time independent processes with this verifier too")
    args = parser.parse_args()
    verifier = args.verifier.resolve(strict=True)
    cases = [*collect(args.baseline.resolve(), 10), *collect(args.revisions.resolve(), 20)]
    result = dict(verifier=sha(verifier), cases=len(cases))

    with tempfile.TemporaryDirectory(prefix="pel-replay-") as tmp:
        def run(*items, accept=True):
            command = [verifier, "--json"]
            for bundle, policy, _ in items:
                command.extend(["--pair", bundle, policy])
            proc = subprocess.run(command, cwd=tmp, capture_output=True, timeout=900,
                                  env=dict(PATH="/nonexistent", TMPDIR=tmp))
            require(proc.returncode == int(not accept), f"unexpected receiver result {proc.stdout[:300]}")
            return json.loads(proc.stdout)

        if args.separate:
            start = time.monotonic()
            for case in cases:
                require(run(case) == [case[2]], f"standalone replay differs for {case[0]}")
            result["separate_seconds"] = round(time.monotonic() - start, 3)
        start = time.monotonic()
        batch = run(*cases)
        result["batch_seconds"] = round(time.monotonic() - start, 3)
        require(len(batch) == len(cases), "incomplete receiver results")
        reused = 0
        for i, (actual, (bundle, policy, expected)) in enumerate(zip(batch, cases)):
            saved = actual["shared_model_proofs"]
            require((saved == 0 if i == 0 else saved > 0) and saved < actual["proofs"],
                    f"unexpected reuse for {bundle}")
            require(dict(actual, shared_model_proofs=0) == expected, f"batch differs for {bundle}")
            reused += saved
        result["reused_proofs"] = reused
        result["total_proofs"] = sum(r["proofs"] for r in batch)
        swapped = cases[1][0], cases[0][1], None
        refused = run(cases[0], swapped, accept=False)
        require(not refused["verified"] and refused["bundle"] == str(swapped[0])
                and "contract differs from policy" in refused["error"], "wrong policy in second slot")
        require(sha(verifier) == result["verifier"] and not os.listdir(tmp), "receiver or temporary files changed")
        result["wrong_policy_refused"] = True
    with args.output.open("x") as out:
        json.dump(result, out, indent=2, sort_keys=True)
        out.write("\n")
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
