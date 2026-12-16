import argparse
import hashlib
import json
import math
from pathlib import Path
import runpy
import sys


HERE = Path(__file__).resolve().parent
audit = runpy.run_path(str(HERE / "upgrade_audit.py"))
boundary = runpy.run_path(str(HERE / "boundary.py"))
withdrawal = runpy.run_path(str(HERE / "revalidate.py"))
upgrade = audit["upgrade"]
require, equal = upgrade["require"], audit["equal"]
roles = upgrade["ROLES"]
loops = runpy.run_path(str(HERE / "loopbudget.py"))
check_replay = loops["check_replay"]
confirmation = runpy.run_path(str(HERE / "release.py"))["confirm_feature"]
ROUTES = ("upgrade", "withdrawal")
RUNTIME = {"pel", "hand", "c", "rust"}


def retained(root, pin):
    listing = upgrade["check_file"](root, "SHA256SUMS", pin)
    return upgrade["contents"](root, upgrade["manifest"](listing.read_text()))


def decode(raw):
    def unique(items):
        result = dict(items)
        require(len(result) == len(items), "ambiguous evidence record")
        return result

    def invalid(value):
        raise ValueError("invalid evidence number " + value)

    return json.loads(raw, object_pairs_hook=unique, parse_constant=invalid)


def record(files, name, suffix=".json"):
    return decode(files[name + suffix].read_bytes())


def native_costs(files, hashes, source, run, controls, summary):
    control = runpy.run_path(str(HERE / "runcontrol.py"))
    budget = control["budget"]
    prefix = "pel-tools/share/pel/"
    limits = "hol/runbench.json"
    equal(hashes[prefix + limits], source[limits], "installed runtime limits")
    for name, digest in run["inputs"]["files"].items():
        path = "benchmarks/native/" + name
        equal(source[path], digest, "benchmark input " + name)
        equal(hashes[prefix + path], digest, "installed input " + name)
    for lane in ("hand", "pel"):
        policy = "benchmarks/native/" + lane + ".policy"
        receipt = run["receipts"][lane]
        equal(receipt["policy_sha256"], source[policy], "benchmark policy " + lane)
        claims = record(files, prefix + policy, suffix="")["exports"]
        equal(sorted(receipt["exports"]), sorted(claims), "verified functions " + lane)
        for name, spec in claims.items():
            fact = receipt["exports"][name]
            encoded = (json.dumps(spec, indent=2) + "\n").encode()
            require(fact["verified"] is True and hashlib.sha256(encoded).hexdigest() == fact["policy_sha256"]
                    and spec["stack_bytes"] == fact["stack_bytes"]
                    and spec["contract_sha256"] == run["contracts"][name]
                    and sorted(spec["theorem_sha256"]) == sorted(fact["checked_theorems"]),
                    "wrong retained function " + name)
    for name, digest in run["harness"].items():
        equal(hashes["runtime/" + name + ".o"], digest, "runtime driver object " + name)
    for lane in ("c", "rust"):
        equal(hashes["runtime/" + lane + ".o"], run["builds"][lane]["first"]["object_sha256"],
              "runtime object " + lane)
    for lane, image in run["images"].items():
        listing = "runtime/bin-" + lane + ".asm"
        equal(hashes[listing], image["listing_sha256"], "runtime listing " + lane)
        budget["check_listing"](files[listing], image)
    for name, image in controls["images"].items():
        equal(hashes["runtime/controls/" + name + ".asm"], image["listing_sha256"], "runtime control " + name)
    samples = files["runtime/samples.jsonl"].read_bytes().splitlines()
    equal([decode(row) for row in samples], run["samples"], "runtime sample log")
    budget["check_supplied"](run)
    verdict = budget["evaluate"](run, record(files, prefix + "hol/runbench"))
    equal(run["budget"], dict(verdict, sha256=source[limits]), "runtime decision")
    root = files["runtime/result.json"].parent
    equal(summary["controls"], control["validate"](root, root / "controls", controls), "control measurements")
    equal(summary["idle_seconds"], sum(row.get("idle", {}).get("paused", 0) for row in (run, controls)),
          "runtime idle time")


def runtime(files, hashes, source, tools, replay, summary):
    run = record(files, "runtime/result")
    controls = record(files, "runtime/controls/result")
    budget = run["budget"]
    require(run["passed"] is True and run["config"]["quick"] is False and budget["passed"] is True
            and budget["failures"] == [] and controls["passed"] is True, "incomplete execution measurements")
    equal(summary["evidence_sha256"], hashes["runtime/result.json"], "runtime record")
    equal(controls["baseline"], hashes["runtime/result.json"], "runtime controls")
    equal(controls["host"], run["host"], "runtime control host")
    equal(budget["sha256"], source["hol/runbench.json"], "runtime budget")
    equal(summary["budget"], budget["sha256"], "runtime budget identity")
    equal({k: run["host"]["tools"][k] for k in tools}, tools, "runtime binaries")
    equal(run["host"]["checkers"], replay, "runtime checkers")
    equal(summary["replay"], run["crosscheck"]["replay"], "runtime replay")
    check_replay("runtime", summary["replay"], "all")
    result = upgrade["replay"](summary["replay"])
    equal(summary["jobs"], len(run["summary"]["jobs"]), "runtime cases")
    equal(summary["samples"], sum(len(item["rows"]) for item in run["samples"]), "runtime samples")
    equal(summary["builds"], run["summary"]["builds"], "runtime builds")
    for key in ("warnings", "overall"):
        equal(summary[key], budget[key], "runtime " + key)
    for key in ("wrong_stack_refused", "wrong_body_refused"):
        require(run["supplied"][key] is True and summary[key] is True, "missing supplied-code rejection")
    require(set(run["images"]) == RUNTIME and set(run["receipts"]) == set(summary["overall"]) == {"hand", "pel"}
            and summary["jobs"] >= 38 and summary["samples"] > 0, "incomplete runtime comparison")
    sizes = {}
    for lane, image in run["images"].items():
        equal(hashes["runtime/bin-" + lane], image["sha256"], "runtime image " + lane)
        sizes[lane] = image["kernels_bytes"]
        if lane in run["receipts"]:
            kit = run["receipts"][lane]["files_sha256"]
            require(kit, "empty export")
            for path, sha in kit.items():
                equal(hashes["runtime/" + lane + ".kit/" + path], sha, "export " + path)
    equal(summary["code_bytes"], sizes, "runtime code size")
    native_costs(files, hashes, source, run, controls, summary)
    return dict(replay=result, cases=summary["jobs"], samples=summary["samples"], code_bytes=sizes,
                warnings=summary["warnings"])


def checked_series(checks, data, limits):
    require(data["passed"] is True and data["schema"] in checks["KINDS"], "missing performance measurements")
    _, evaluate = checks["KINDS"][data["schema"]]
    return evaluate(data, limits)


def feature_costs(checks, limits, data, measured, extra):
    require(data["schema"] == "pel-feature-1" and "confirmation" not in data and len(data["trials"]) == 1,
            "unexpected initial feature measurements")

    def evaluate(row):
        return checked_series(checks, row, limits)

    repeat = (lambda label, jobs: extra) if extra is not None else None
    try:
        series, verdict = confirmation({"evaluate": evaluate}, data, repeat)
    except SystemExit as error:
        raise ValueError(str(error)) from error
    require(("confirmation" in series) == (extra is not None), "unexpected feature confirmation")
    equal(measured, series, "feature trials " + data["label"])
    require(verdict["passed"] is True and not verdict["failures"], "failed feature " + data["label"])


def performance_costs(files, hashes, source, tools, replay, result, system):
    prefix = "pel-tools/share/pel/hol/"
    equal(hashes[prefix + "features.json"], source["hol/features.json"], "installed feature limits")
    limits = record(files, prefix + "features")
    equal(sorted(system["features"]), sorted(limits["features"]), "feature coverage")
    baselines = {"devloop": "loop-final", "scale": "scale",
                 "toolbench": "tools" if record(files, "toolbench")["schema"] == "pel-toolbench-1" else "tools-m84"}
    for label, initial in system["features"].items():
        name = "feature-" + label
        baselines[name] = name
        confirm = "confirm-" + label
        equal(initial["label"], label, "feature name")
        equal(initial["tools"], tools, "feature tools " + label)
        equal(initial["replay_tools"], replay, "feature checkers " + label)
        equal(confirm in result["seconds"], confirm + ".json" in files, "feature stage " + label)
        extra = record(files, confirm) if confirm in result["seconds"] else None
        feature_costs(loops, limits, initial, record(files, name), extra)
    comparisons = record(files, "performance")
    equal(sorted(comparisons), sorted(baselines), "performance series")
    for name, baseline in baselines.items():
        path = "experiments/devloop/" + baseline + ".json"
        prior = HERE.parent / path
        equal(upgrade["sha"](prior), source[path], "retained baseline " + name)
        change = loops["compare_files"](prior, files[name + ".json"])
        equal(change, comparisons[name], "comparison " + name)
    stages = {k: len(v["stages"]) for k, v in comparisons.items()}
    equal(result["performance"], dict(sha256=hashes["performance.json"],
          feature_budget=source["hol/features.json"], stages=stages), "performance results")


def access_costs(files, hashes, source, tools, replay, result):
    section = "benchmarks/access/"
    families = {path[len(section + "suite-"):-5] for path in source
                if path.startswith(section + "suite-") and path.endswith(".json")}
    applied = {k[7:] for k in result["seconds"] if k.startswith("access-")}
    require(applied == families == set(result.get("access", {})), "missing access measurements")
    if not families:
        return {}
    checks = runpy.run_path(str(HERE.parent / section / "budget.py"))
    prefix = "pel-tools/share/pel/"
    costs = {}
    for family in sorted(families):
        name = "access-" + family
        item = name + "/result"
        directory = files[item + ".json"].parent
        run = record(files, item)
        equal({k: run["host"]["tools"][k] for k in tools}, tools, name + " tools")
        equal(run["host"]["checkers"], replay, name + " checkers")
        equal(run["suite"], record(files, prefix + section + "suite-" + family), name + " cases")
        equal(run["suite"]["after"], family, name + " suite")
        library = run["suite"]["library"]
        inputs = run["inputs"]
        sources = {"examples/" + library + "lib/" + f: h for f, h in inputs["sources"]["pel"].items()}
        limits = section + "budget-" + family + ".json"
        paths = {**inputs["files"], **sources, limits: source[limits]}
        require(section + "suite-" + family + ".json" in paths and sources
                and inputs["policy"] == paths["hol/clients/" + library + ".policy"], name + " missing inputs")
        for path, digest in paths.items():
            equal(digest, source[path], name + " source " + path)
            equal(hashes[prefix + path], digest, name + " installed " + path)
        for lane in checks["report"]["LANES"]:
            equal(hashes[name + "/" + lane + ".asm"], run["images"][lane]["listing_sha256"], name + " listing")
        checks["report"]["validate"](directory, run)
        reference = record(files, prefix + limits, suffix="")
        verdict = dict(checks["evaluate"](run, reference), sha256=source[limits])
        require(verdict["passed"] is True and verdict["failures"] == [], name + " budget")
        expected = checks["release_summary"](directory, run, verdict)
        equal(expected, result["access"][family], name + " results")
        costs[family] = {k: expected[k] for k in ("jobs", "samples", "code_bytes")}
        costs[family].update(replay=upgrade["replay"](expected["replay"]), warnings=verdict["warnings"])
    return costs


def edit_costs(files, hashes, source, tools, replay, result):
    enabled = "hol/edit.json" in source
    require(enabled == ("editcheck" in result["seconds"]) == ("editcheck" in result)
            == ("editcheck.json" in files), "missing edit evidence")
    if not enabled:
        return {}
    prefix = "pel-tools/share/pel/"
    limits = "hol/edit.json"
    equal(hashes[prefix + limits], source[limits], "installed edit limits")
    data = record(files, "editcheck")
    require(data["passed"] is True and data["keep_work"] is False
            and 0 <= data["scratch"]["retained_bytes"] < data["scratch"]["distinct_bytes"],
            "incomplete editor trial")
    equal(data["tools"], tools, "editor tools")
    equal(data["replay_tools"], replay, "editor checkers")
    section = "benchmarks/editloop/"
    scripts = {p[len(section):]: h for p, h in source.items() if p.startswith(section) and p.endswith(".py")}
    equal(data["full"]["harness"], scripts, "editor sources")
    for name, digest in scripts.items():
        equal(hashes[prefix + section + name], digest, "installed " + name)
    if "idle" in data:
        stages = [name + "/" + phase for name, trial in data["trials"].items() for phase in trial["phases"]]
        runpy.run_path(str(HERE / "runbudget.py"))["check_pauses"](data["idle"], stages)
    check = runpy.run_path(str(HERE / "editbudget.py"))["assess"]
    verdict = check(data, record(files, prefix + "hol/edit"))
    equal(data["budget"], dict(verdict, sha256=source[limits]), "edit verdict")
    require(verdict["passed"] and not verdict["failures"], "edit budget failure")
    equal(result["editcheck"], dict(budget=source[limits], checks=verdict["checks"], scratch=data["scratch"]),
          "edit measurements")
    return {name: dict(graph=row["graph"], values=row["values"],
                       under_500_ms=data["trials"][name]["summary"]["under_500_ms"], edits=data["edits"])
            for name, row in verdict["checks"].items()}


def development(files, hashes, source, tools, replay, result):
    counts = {}
    for name in ("devloop", "scale", "toolbench"):
        data = record(files, name)
        budget = data["budget"]
        require(data["passed"] is True and budget["passed"] is True and budget["failures"] == []
                and budget["checks"], "incomplete " + name)
        counts[name] = len(budget["checks"])
        equal(budget["sha256"], source["hol/" + name + ".json"], name + " budget")
        equal(result[name]["budget"], budget["sha256"], name + " budget identity")
        path = "pel-tools/share/pel/hol/" + name
        equal(hashes[path + ".json"], budget["sha256"], name + " installed limits")
        verdict = checked_series(loops, data, record(files, path))
        equal(budget, dict(verdict, sha256=budget["sha256"]), name + " decision")
        if name == "toolbench":
            equal(result[name]["median"], data["median"]["iterate"], "toolchain costs")
            equal(result[name]["target_bytes"], budget["target_bytes"], "toolchain size")
            continue
        require(data["strict"] is True, "expected strict " + name)
        names = ("pel", "pel-prover", "pel-check") if name == "scale" else tools
        equal(data["tools"], {k: tools[k] for k in names}, name + " binaries")
        equal(data["replay_tools"], replay, name + " checkers")
        if name == "devloop":
            equal(result[name]["trials"], len(data["trials"]), "development trials")
            equal(result[name]["median"], data["median"], "development costs")
        else:
            require(data["functions"] >= 205, "missing large project")
            keys = ["functions", "seconds", "replay", "edit_replay", "changed_groups"]
            if "shift_replay" in data or "shifted_groups" in data:
                keys.extend(("shift_replay", "shifted_groups"))
                check_replay("shift", data["shift_replay"], "go")
            if data["schema"] == "pel-scale-3":
                keys.append("images")
            check_replay("scale", data["replay"], "selected")
            check_replay("edit", data["edit_replay"], "go")
            equal(result[name], dict({k: data[k] for k in keys}, budget=budget["sha256"]), "scale costs")
    cache = record(files, "cachecheck")
    require(cache["passed"] is True and cache["rows"], "missing cache checks")
    equal(cache["tools"], tools, "cache binaries")
    equal(cache["replay_tools"], replay, "cache replay tools")
    expected = {k: v for k, v in cache.items() if k not in ("tools", "rows")}
    equal(result["cachecheck"], dict(expected, steps=len(cache["rows"])), "cache results")
    counts["cachecheck"] = len(cache["rows"])
    return counts


def evidence(release):
    files, hashes, facts = release
    source = upgrade["manifest"](files["source.sha256"].read_text())
    report = record(files, "result")
    stages = upgrade["STAGES"] | {"unpack", "linux-unpack", "rust", "runbench", "runreport", "runcontrol", "toolbench"}
    require(report["passed"] is True and stages <= report["seconds"].keys()
            and all(type(t) in (int, float) and math.isfinite(t) and t >= 0 for t in report["seconds"].values()),
            "expected a complete candidate including benchmarks")
    tools = {n: hashes["pel-tools/bin/" + n] for n in ("pel", "pel-prover", "pel-check", "pel-verify")}
    replay = {n: hashes["pel-tools/share/pel/hol/" + n] for n in ("check.py", "checkall.py", "guard.py")}
    for name, sha in replay.items():
        equal(sha, source["hol/" + name], "independent checker source")
    equal(report["batch"], record(files, "batch"), "batch results")
    require(report["batch"]["wrong_policy_refused"] is True and report["batch"]["cases"] > 0
            and report["batch"]["verifier"] == tools["pel-verify"], "incomplete batch verification")
    if "hol/test_receiver.py" in source or "reuse" in report["batch"]:
        runpy.run_path(str(HERE / "receiver.py"))["audit"](report["batch"], record(files, "trial"), record(files, "revisions"))
    system = record(files, "systems")
    performance_costs(files, hashes, source, tools, replay, report, system)
    linux = dict(executions=len(system["linux"]), receivers=len(system["linux_receivers"]))
    for k, count in linux.items():
        require(count > 0, "missing Linux " + k)
        equal(count, report["systems"]["linux_" + k], "Linux " + k)
    comparisons = access_costs(files, hashes, source, tools, replay, report)
    extras = {"access": comparisons} if comparisons else {}
    edits = edit_costs(files, hashes, source, tools, replay, report)
    if edits:
        extras["edits"] = edits
    return dict(**extras, sources=facts["sources"], stages=sorted(report["seconds"]), linux=linux,
                kernel_sha256=report["kernel_sha256"], batch_cases=report["batch"]["cases"],
                development=development(files, hashes, source, tools, replay, report),
                runtime=runtime(files, hashes, source, tools, replay, report["runtime"]))


def align(sources, policy, trial, drill, review):
    require(drill["drill"] is True and drill["requested"] == [], "expected a complete withdrawal drill")
    equal(drill["deliveries"], trial["deliveries"], "withdrawal deliveries")
    equal(review["sources"], sources["candidate"][2]["sources"], "candidate source manifest")
    equal(drill["kernel_sha256"], trial["kernel_sha256"], "drill guest kernel")
    equal(drill["kernel_sha256"], review["kernel_sha256"], "candidate guest kernel")
    for role in roles:
        _, hashes, facts = sources[role]
        equal(drill["releases"][role], facts, "withdrawal release " + role)
        equal(drill["checkers"][role], {k: hashes[path] for k, path in withdrawal["CHECKERS"].items()},
              "withdrawal verifier " + role)
        equal(policy, trial["deliveries"][role]["policy_sha256"], "independent policy " + role)


def rebuild_record(path, pin):
    raw = path.read_bytes()
    equal(hashlib.sha256(raw).hexdigest(), audit["digest"](pin), "rebuild digest")

    data = decode(raw)
    require(isinstance(data, dict), "expected rebuild record")
    return data


def rebuild_summary(path, pin, release):
    data = rebuild_record(path, pin)
    runpy.run_path(str(HERE / "rebuild.py"))["audit"](data, release)
    kits = {key: dict(sha256=row["rebuilt"], files=row["files"], bytes=row["bytes"])
            for key, row in data["kits"].items()}
    return dict(sha256=pin, source_sha256=data["release"]["sources"], sources=data["sources"], kits=kits)


def review(paths, pins, policy, *, rebuild=None, rebuild_pin=None):
    require((rebuild is None) == (rebuild_pin is None), "supply both --rebuild and --rebuild-sha256")
    sources = {k: upgrade["inspect_release"](paths[k], pins[k]) for k in roles}
    inputs = boundary["changes"](*(boundary["inventory"](sources[k]) for k in roles))
    files = {k: retained(paths[k], pins[k]) for k in ROUTES}
    trial = audit["Audit"](files["upgrade"])
    migration = trial.check(sources)
    candidate = evidence(sources["candidate"])
    drill = record(files["withdrawal"], "result")
    align(sources, policy, trial.data, drill, candidate)
    summary = withdrawal["validate"](drill, output=paths["withdrawal"])
    equal(drill["summary"], summary, "withdrawal totals")
    changes = {k: {name: spec["changes"] for name, spec in migration[k].items()}
               for k in ("previous_steps", "proposed_steps")}
    report = dict(schema="pel-candidate-evidence-1", scope="internal-linux-arm64-batch", publication_authorized=False,
                manifests=pins, policy_sha256=policy, candidate=candidate,
                upgrade={k: migration[k] for k in ("measurements", "projects", "replay", "changed_programs",
                                                   "review_required")} | changes
                | {k: migration[k] for k in ("changed_reasons",) if migration[k]},
                withdrawal=summary)
    if rebuild is not None:
        report["rebuild"] = rebuild_summary(rebuild, rebuild_pin, sources["candidate"])
        report["inputs"] = inputs
        report["schema"] = "pel-candidate-evidence-3"
    return report


def main():
    parser = argparse.ArgumentParser(description="Cross-check a retained Pel release, upgrade and withdrawal drill.")
    keys = (*roles, *ROUTES)
    for key in keys:
        parser.add_argument("--" + key, required=True, type=Path)
        parser.add_argument("--" + key + "-sha256", required=True)
    parser.add_argument("--policy-sha256", required=True)
    parser.add_argument("--rebuild", type=Path)
    parser.add_argument("--rebuild-sha256")
    args = parser.parse_args()
    try:
        paths = {k: getattr(args, k).resolve(strict=True) for k in keys}
        pins = {k: audit["digest"](getattr(args, k + "_sha256")) for k in keys}
        result = review(paths, pins, audit["digest"](args.policy_sha256), rebuild=args.rebuild,
                        rebuild_pin=args.rebuild_sha256)
        print(json.dumps(result, indent=2, allow_nan=False))
    except (OSError, ValueError, KeyError, TypeError, IndexError, AttributeError, OverflowError) as e:
        sys.exit(f"Candidate evidence check failed: {e}")


if __name__ == "__main__":
    main()
