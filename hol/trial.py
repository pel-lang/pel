import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
from statistics import median
import subprocess
import threading
import time

ROOT = Path(__file__).resolve().parents[1]
TRIAL = ROOT / "experiments/ga-trial"
LOCK = "8aa3854b11dac382ab29e9300cf129e5788e2c2144f6b9fa36b59c845ea2f01b"
REVISIONS = TRIAL.parent / "ga-revisions"
CHANGES = "318bd2126484a1887765496413db1563ce05722c0c8b493383fead686dd9ce72"
COMMAND_MODEL = "7a54b891817b0a48c2d2b7ddc3d64c39e8fae2f74a29125c8ab0fba845af2186"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(ok, why):
    if not ok:
        raise ValueError(why)


def model_reviews(names):
    data = (TRIAL / "command-model.lock").read_bytes()
    require(hashlib.sha256(data).hexdigest() == COMMAND_MODEL, "command model reviews changed")
    reviews = json.loads(data)
    expected = set(names) | {"changed/" + name for name in names}
    require(set(reviews["cases"]) == expected, "incomplete command model reviews")
    return reviews


def check_review(data, name, version, original, reviews):
    digest = hashlib.sha256(data).hexdigest()
    if reviews is None:
        require(digest == original, "the original reviewed policy has changed")
        return
    key = "changed/" + name if version == "changed" else name
    case = reviews["cases"][key]
    require(digest == case["policy_sha256"], "policy differs from the reviewed command model policy")
    policy = json.loads(data)
    require(policy["model_sha256"] == reviews["model_sha256"], "wrong command model")
    policy["model_sha256"] = reviews["previous_model_sha256"]
    policy["definitions_sha256"] = case["previous_definitions_sha256"]
    previous = (json.dumps(policy, indent=2) + "\n").encode()
    require(hashlib.sha256(previous).hexdigest() == original, "policy changed beyond the model and definitions")


def tools_at(root):
    names = {"bin", "linux-arm64", "hol", "lib", "theories"}
    return {str(p.relative_to(root)): sha(p) for p in sorted(root.rglob("*"))
            if p.is_file() and names.intersection(p.relative_to(root).parts)}


def oracle_hash(pairs):
    digest = hashlib.sha256()
    for pair in pairs:
        for value in pair:
            digest.update(len(value).to_bytes(8, "big"))
            digest.update(value)
    return digest.hexdigest()


def feedback(cases, version):
    recorded = REVISIONS if version else TRIAL
    select = lambda rows: {key: r for key, r in rows.items() if key.partition("/")[0] == version or not version}
    now = select(cases)
    previous = select(json.loads((recorded / "results.json").read_text())["cases"])
    require(now.keys() == previous.keys() and len(now) == 10, "incomplete comparison")
    limits = json.loads((ROOT / "hol/budget.json").read_text())["limits"]
    result = {"over": []}
    for stage in ("edit" if version else "build", "rebuild", "replay"):
        old = [case["seconds"][stage] for case in previous.values()]
        new = [case["seconds"][stage] for case in now.values()]
        floor = 0.25 if stage == "rebuild" else 0
        limit = max(floor, median(old) * limits["seconds"])
        result[stage] = dict(median_seconds=round(median(new), 4), max_seconds=max(new),
                             median_limit_seconds=round(limit, 5))
        if median(new) > limit:
            result["over"].append(stage)
    for metric in ("inferences", "pack_bytes"):
        result[metric] = sum(case[metric] for case in now.values())
        for name, case in now.items():
            if case[metric] > previous[name][metric] * limits["inferences"]:
                result["over"].append(f"{name} {metric}")
    result["goals"] = sum(case["goals"] for case in now.values())
    result["replayed"] = sum(case["replayed"] for case in now.values())
    return result


def inputs():
    lock = TRIAL / "trial.lock"
    require(sha(lock) == LOCK, "trial.lock changed")
    spec = json.loads(lock.read_text())
    ref = TRIAL / "reference.py"
    require(sha(ref) == spec["reference"], "reference program changed")
    module = runpy.run_path(str(ref))
    require(set(module["NAMES"]) == set(spec["cases"]), "case list changed")
    vectors = {}
    for name, case in spec["cases"].items():
        require(sha(TRIAL / name / "main.peli") == case["contract"], f"{name} contract changed")
        pairs = list(module["vectors"](name))
        require(len(pairs) == case["vectors"] and oracle_hash(pairs) == case["oracle"],
                f"{name} reference vectors changed")
        vectors[name] = pairs
    return spec, vectors


def revisions(baseline, frozen, vectors):
    require(sha(REVISIONS / "changes.lock") == CHANGES, "revision requirements changed")
    spec = json.loads((REVISIONS / "changes.lock").read_text())
    require(spec["trial"] == LOCK and set(vectors) == set(spec["cases"]), "revision cases differ")
    require(sha(REVISIONS / "requirements.py") == spec["requirements"], "requirements script changed")
    new = runpy.run_path(str(REVISIONS / "requirements.py"))
    update = runpy.run_path(str(REVISIONS / "update.py"))["update"]
    previous = json.loads((baseline / "results.json").read_text())
    require(previous["lock"] == LOCK and previous["tools"] == frozen, "use the same tools as the trial")
    updates = {}
    for name, case in spec["cases"].items():
        old = previous["cases"][name]
        require(old["passed"] and old["source"] == case["source"] == sha(TRIAL / name / "main.pel"),
                f"missing original implementation for {name}")
        require(old["policy"] == sha(baseline / name / "receiver/reviewed.json"), "original policy changed")
        face = new["edit"](name, (TRIAL / name / "main.peli").read_text())
        body = update(name, (TRIAL / name / "main.pel").read_text())
        pairs = [(s, new["oracle"](name, s)) for s, _ in vectors[name]]
        count = sum(a != b for a, b in zip(pairs, vectors[name]))
        require(hashlib.sha256(face.encode()).hexdigest() == case["contract"]
                and oracle_hash(pairs) == case["oracle"] and count == case["different"] > 0,
                f"expected change differs for {name}")
        updates[name] = (case, face, body, pairs, old)
    return updates


def exercise(name, case, pairs, args, linux, result, version, change):
    root = args.work / version / name
    project = root / "producer" / name
    receiver = root / "receiver"
    receiver.mkdir(parents=True)
    if version:
        original = args.baseline / name
        prior = original / "receiver/reviewed.json"
        old = change[-1]
        shutil.copytree(original / "producer" / name, project)
        if version == "alternate":
            shutil.copyfile(REVISIONS / name / "main.pel", project / "main.pel")
        else:
            case, face, body, pairs, old = change
            (project / "main.peli").write_text(face)
            (project / "main.pel").write_text(body)
            result["different_vectors"] = case["different"]
    else:
        project.mkdir(parents=True)
        for filename in ("main.pel", "main.peli"):
            shutil.copyfile(TRIAL / name / filename, project / filename)
    require(sha(project / "main.peli") == case["contract"], "copied contract differs")
    result["source"] = sha(project / "main.pel")
    env = {k: v for k, v in os.environ.items() if not k.startswith("PEL_")}
    env.update(PEL_CACHE=str(args.cache), PEL_JOBS="2")
    pel = args.tools / "bin/pel"

    def run(stage, *command, receiving=False, refusal=None):
        result["stage"] = stage
        start = time.monotonic()
        proc = subprocess.run(command, cwd=receiver if receiving else project.parent, timeout=600,
                              env=dict(PATH="/nonexistent", TMPDIR=str(root)) if receiving else env,
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        result["seconds"][stage] = round(time.monotonic() - start, 3)
        (root / (stage + ".log")).write_bytes(proc.stdout + proc.stderr)
        if refusal:
            require(proc.returncode == 1 and refusal in (proc.stdout + proc.stderr),
                    f"expected {refusal.decode()} at {stage}")
        else:
            require(proc.returncode == 0, f"{stage} returned {proc.returncode}")
        return proc.stdout

    if version:
        env["PEL_APPROVED"] = "1"
        if version == "changed":
            lock = sha(project / "approved.lock")
            run("refuse_build", pel, "build", project, refusal=b"contracts differ from")
            require(sha(project / "approved.lock") == lock, "failed build changed the approval")
            run("approve", pel, "approve", project)
            require(sha(project / "approved.lock") != lock, "new approval should differ")
        run("edit", pel, "build", project)
    else:
        run("build", pel, "build", project)
        run("approve", pel, "approve", project)
    env["PEL_APPROVED"] = "1"
    link = json.loads((project / "build/main.link.json").read_text())
    require(link["proved"] and link["labels"], "missing label results")
    result["goals"] = len(link["labels"])
    result["replayed"] = sum(label["status"] == "replayed" for label in link["labels"])
    run("rebuild", pel, "build", project)
    report = json.loads(run("report", pel, "report", project, "--json"))
    require(report["main_fixed"] and report["exact"] and report["approval"] == "main-and-trusted"
            and not any(report[key] for key in ("assumptions", "given", "free", "open")), "incomplete proof")
    target, = [t for t in report["targets"] if t["target"] == "linux-arm64"]
    elf = project / "build" / target["file"]
    require(target["entry_theorem"] == "program_traces" and sha(elf) == target["sha256"], "wrong target")
    result.update(linked_bytes=report["linked_bytes"], stack_bytes=report["stack_bytes"],
                  steps_bound=report["steps_bound"], elf=sha(elf))
    if version:
        require(result["elf"] != old["elf"], "machine bytes did not change")
        result["bytes_delta"] = result["linked_bytes"] - old["linked_bytes"]
        if version == "alternate":
            require(old["steps_bound"] is None or result["steps_bound"] is not None, "lost step bound")
    policy = receiver / "reviewed.json"
    pack = receiver / "candidate.pack"
    if version == "alternate":
        shutil.copyfile(prior, policy)
    else:
        run("policy", pel, "policy", project, "-o", policy)
    data = policy.read_bytes()
    reviewed = hashlib.sha256(data).hexdigest()
    if args.strict:
        recorded = REVISIONS if version else TRIAL
        key = f"{version}/{name}" if version else name
        expected = json.loads((recorded / "results.json").read_text())["cases"][key]
        require(result["source"] == expected["source"], "the recorded implementation has changed")
        check_review(data, name, version, expected["policy"], args.reviews)
    run("pack", pel, "pack", project, "-o", pack)
    verifier = Path(shutil.copy2(args.tools / "bin/pel-verify", receiver))
    require({p.name for p in receiver.iterdir()} == {verifier.name, policy.name, pack.name},
            "unexpected receiver input")
    checked = receiver / "checked"
    if version == "changed":
        require(reviewed != old["policy"] == sha(prior), "expected a distinct review")
        refused = json.loads(run("refuse_replay", verifier, pack, "--policy", prior, "--extract", checked,
                                 "--json", receiving=True, refusal=b"contract differs from policy"))
        require(refused["verified"] is False and not checked.exists(), "old policy accepted new behavior")
    replay = json.loads(run("replay", verifier, pack, "--policy", policy, "--extract", checked,
                            "--json", receiving=True))
    require(replay["verified"] and replay["policy_sha256"] == reviewed == sha(policy)
            and replay["elf_sha256"] == sha(checked) == result["elf"]
            and replay["inference_steps"] > 0 and "program_traces" in replay["checked_theorems"],
            "independent replay differs")
    result.update(policy=reviewed, pack_bytes=pack.stat().st_size, inferences=replay["inference_steps"],
                  proofs=replay["proofs"])
    result["stage"] = "native"
    start = time.monotonic()
    for index, (data, expected) in enumerate(pairs):
        p = subprocess.run([project / "build" / name], input=data, stdout=subprocess.PIPE,
                           stderr=subprocess.PIPE, timeout=10)
        require(p.returncode == 0 and p.stdout == expected and not p.stderr,
                f"native output differs on vector {index}")
    result["seconds"]["native"] = round(time.monotonic() - start, 3)
    result["macos_vectors"] = len(pairs)
    if linux:
        result["stage"] = "linux"
        start = time.monotonic()
        test, runner, slot = linux
        items = ((f"{name}-{i}", None, data, expected, False) for i, (data, expected) in enumerate(pairs))
        with slot:
            start = time.monotonic()
            text = test(args.kernel, items, (args.tools / "share/pel/linux-arm64/pel-verify", pack, policy), runner)
        require(f"PEL LINUX VERIFIED {result['inferences']} {result['elf']}" in text.splitlines(),
                "Linux receiver differs")
        result["seconds"]["linux"] = round(time.monotonic() - start, 3)
        result["linux_vectors"] = len(pairs)
    require(sha(project / "main.peli") == case["contract"] and sha(project / "main.pel") == result["source"],
            "input changed")
    result.update(stage="complete", passed=True)


def main():
    parser = argparse.ArgumentParser(description="Repeat the locked internal trial in a new directory.")
    parser.add_argument("--tools", required=True, type=Path)
    parser.add_argument("--work", required=True, type=Path)
    parser.add_argument("--cache", type=Path)
    parser.add_argument("--kernel", default=os.environ.get("PEL_LINUX_KERNEL"))
    parser.add_argument("--baseline", type=Path, help="exercise both revisions of a completed original trial")
    parser.add_argument("--initial", action="store_true")
    parser.add_argument("--strict", action="store_true")
    parser.add_argument("--budget", action="store_true", help="enforce the internal feedback budgets")
    parser.add_argument("--jobs", type=int, default=1, help="projects in flight, one Linux guest at a time")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    args.tools = args.tools.resolve(strict=True)
    args.work = args.work.resolve()
    args.cache = (args.cache or args.work / "cache").resolve()
    spec, vectors = inputs()
    frozen = tools_at(args.tools)
    initial = frozen == spec["initial_tools"]
    require(not args.initial or initial, "installation differs from initial tools")
    args.reviews = model_reviews(spec["cases"]) if args.strict and not initial else None
    changes = revisions(args.baseline.resolve(strict=True), frozen, vectors) if args.baseline else {}
    if not args.kernel and (args.initial or os.environ.get("PEL_REQUIRE_LINUX") == "1"):
        parser.error("set PEL_LINUX_KERNEL to run the Linux receiver")
    args.work.mkdir(parents=True)
    linux = None
    if args.kernel:
        vm = runpy.run_path(str(ROOT / "hol/linux.py"))
        linux = vm["test"], vm["tools"](args.work), threading.Lock()
    else:
        print("Linux receiver skipped. Set PEL_LINUX_KERNEL to include it.", flush=True)
    results = {}
    record = dict(lock=LOCK, initial_tools=initial, jobs=args.jobs, tools=frozen, linux=bool(linux), cases=results)
    versions = ("alternate", "changed") if changes else ("",)
    if changes:
        args.baseline = args.baseline.resolve()
        record["changes"] = CHANGES
    print(f"trial {record.get('changes', LOCK)}, original tools {initial}", flush=True)
    def evaluate(version, name):
        key = f"{version}/{name}" if version else name
        require(tools_at(args.tools) == frozen, "tools changed")
        result = dict(passed=False, stage="setup", seconds={})
        try:
            exercise(name, spec["cases"][name], vectors[name], args, linux, result, version, changes.get(name))
        except (ValueError, OSError, KeyError, subprocess.SubprocessError, SystemExit) as e:
            result["error"] = str(e)[:300]
        require(tools_at(args.tools) == frozen, "tools changed")
        return key, result

    start = time.monotonic()
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        pending = [pool.submit(evaluate, version, name) for version in versions for name in spec["cases"]]
        for task in as_completed(pending):
            key, result = task.result()
            results[key] = result
            record["passed"] = sum(r["passed"] for r in results.values())
            record["elapsed_seconds"] = round(time.monotonic() - start, 3)
            (args.work / "results.json").write_text(json.dumps(record, indent=2, sort_keys=True) + "\n")
            print(key, result["stage"], result.get("error", ""), flush=True)
    inputs()
    if changes:
        revisions(args.baseline, frozen, vectors)
    required = len(results) if args.strict or changes or args.budget else spec["accept"]
    print(f"trial {record['passed']}/{len(results)}, required {required}", flush=True)
    if record["passed"] < required:
        raise SystemExit(1)
    if args.budget:
        costs = record["feedback"] = {v or "original": feedback(results, v) for v in versions}
        (args.work / "results.json").write_text(json.dumps(record, indent=2, sort_keys=True) + "\n")
        for group, values in costs.items():
            print("feedback", group, json.dumps(values, sort_keys=True), flush=True)
        require(not any(row["over"] for row in costs.values()), "feedback budget exceeded")


if __name__ == "__main__":
    main()
