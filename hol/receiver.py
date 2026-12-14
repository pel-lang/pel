import argparse
import hashlib
import json
import os
import re
import shutil
from pathlib import Path
import subprocess
import tempfile
import time
import zipfile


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


def model_proofs(bundle, count):
    with zipfile.ZipFile(bundle) as archive:
        files = archive.infolist()
        require(len(files) == count + 1 and files[0].filename == "program.elf", f"wrong proof set in {bundle}")
        result = []
        for entry in files[1:]:
            if not entry.filename.startswith("model/"):
                break
            require(entry.filename == f"model/{len(result):04d}.holproof" and entry.file_size > 0,
                    f"wrong model entry in {bundle}")
            digest = hashlib.sha256()
            with archive.open(entry) as proof:
                for data in iter(lambda: proof.read(1 << 20), b""):
                    digest.update(data)
            result.append(digest.hexdigest())
        require(0 < len(result) < count, f"expected model and project proofs in {bundle}")
        remaining = files[len(result) + 1:]
        require(all(f.filename == f"proofs/{i:04d}.holproof" and f.file_size > 0 for i, f in enumerate(remaining)),
                f"wrong project entry in {bundle}")
        return result


def fingerprint(proofs):
    return hashlib.sha256(("pel-model-1\n" + "".join(proofs)).encode()).hexdigest()


def reuse(rows):
    models, sequence = {}, []
    for name, files, saved in rows:
        key = fingerprint(files)
        require(models.setdefault(key, files) == files, "model digest collision")
        sequence.append(dict(case=name, model=key, reused=saved))
    return dict(models=models, sequence=sequence)


def check_reuse(record, counts):
    models, sequence = record["models"], record["sequence"]
    require(isinstance(models, dict) and models and isinstance(sequence, list)
            and len(sequence) == len(counts), "incomplete model sequence")
    for key, files in models.items():
        require(isinstance(files, list) and files and all(isinstance(d, str) and re.fullmatch("[a-f0-9]{64}", d)
                for d in files) and key == fingerprint(files), "wrong model digest")
    previous = None
    seen = set()
    total = 0
    for row, (name, proofs) in zip(sequence, counts.items()):
        key = row["model"]
        require(row["case"] == name and key in models and type(proofs) is int and len(models[key]) < proofs,
                "wrong case or model size for " + name)
        expected = len(models[key]) if previous == key else 0
        require(type(row["reused"]) is int and row["reused"] == expected,
                f"unexpected reuse for {name}, expected {expected}, received {row['reused']}")
        total += expected
        previous = key
        seen.add(key)
    require(seen == set(models), "unused model record")
    return total


def counts_for(trial, revisions):
    return {group + "/" + name: row["proofs"] for group, cases in (("trial", trial), ("revisions", revisions))
            for name, row in sorted(cases.items())}


def audit(batch, trial, revisions):
    require(batch["damaged_model_refused"] is True and batch["damaged_project_refused"] is True,
            "missing invalidation checks")
    counts = counts_for(trial["cases"], revisions["cases"])
    require(len(trial["cases"]) == 10 and len(revisions["cases"]) == 20 and batch["cases"] == len(counts),
            "wrong number of receiver cases")
    reused = check_reuse(batch["reuse"], counts)
    require(type(batch["reused_proofs"]) is int and batch["reused_proofs"] == reused > 0
            and type(batch["total_proofs"]) is int and batch["total_proofs"] == sum(counts.values()),
            "wrong batch proof totals")


def damaged(bundle, output, group):
    target = f"{group}/0000.holproof"
    with zipfile.ZipFile(bundle) as source, zipfile.ZipFile(output, "x") as dest:
        require(target in source.namelist(), "no proof to damage")
        for item in source.infolist():
            with source.open(item) as src, dest.open(item.filename, "w") as dst:
                if item.filename == target:
                    require(src.read(1) == b"p", "unexpected proof header")
                    dst.write(b"x")
                shutil.copyfileobj(src, dst, 1 << 20)


def main():
    parser = argparse.ArgumentParser(description="Compare shared checks against the 30 standalone receipts.")
    parser.add_argument("--verifier", required=True, type=Path)
    parser.add_argument("--baseline", required=True, type=Path)
    parser.add_argument("--revisions", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--separate", action="store_true", help="time independent processes with this verifier too")
    args = parser.parse_args()
    verifier = args.verifier.resolve(strict=True)
    baseline, revisions = args.baseline.resolve(), args.revisions.resolve()
    cases = [*collect(baseline, 10), *collect(revisions, 20)]
    records = [json.loads((p / "results.json").read_text()) for p in (baseline, revisions)]
    counts = counts_for(*(r["cases"] for r in records))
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
        rows = []
        for name, actual, (bundle, policy, expected) in zip(counts, batch, cases, strict=True):
            require(dict(actual, shared_model_proofs=0) == expected and expected["proofs"] == counts[name],
                    f"batch differs for {bundle}")
            rows.append((name, model_proofs(bundle, counts[name]), actual["shared_model_proofs"]))
        result["reuse"] = reuse(rows)
        result["reused_proofs"] = check_reuse(result["reuse"], counts)
        result["total_proofs"] = sum(r["proofs"] for r in batch)
        for group, key in (("model", "damaged_model_refused"), ("proofs", "damaged_project_refused")):
            path = Path(tmp) / "damaged.pack"
            damaged(cases[0][0], path, group)
            refused = run(cases[0], (path, cases[0][1], None), accept=False)
            require(refused["verified"] is False and refused["bundle"] == str(path)
                    and "unknown format" in refused["error"], f"damaged {group} replay")
            path.unlink()
            result[key] = True
        audit(result, *records)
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
