import json
import math
from pathlib import Path
import re
import runpy


HERE = Path(__file__).resolve().parent
sessions = runpy.run_path(str(HERE.parent / "benchmarks/editloop/session.py"))
account = sessions["base"]["account"]
workers = runpy.run_path(str(HERE.parent / "benchmarks/editloop/worker.py"))
common = sessions["fixture"]
require = common["require"]
FIXTURES = ("checker", "shared-1025", "tree-205", "slice", "shared-8191")
MODE = dict(prover="worker", scope="local", inputs="incremental", proposal="native")
METRICS = ("wall_s", "cpu_s", "peak_mib")
FIELDS = ("wall_p50_s", "wall_p95_s", "cpu_p50_s", "peak_mib", "warm_s", "invalid_s", "restore_s",
          "initial_s", "proof_rate", "replay_rate")


def digest(value):
    return isinstance(value, str) and re.fullmatch("[0-9a-f]{64}", value) is not None


def positive(value):
    return type(value) in (int, float) and value > 0 and math.isfinite(value)


def graph(files, target):
    names = {name[:-4] for name in files if name.endswith(".pel")}
    calls = {}
    for name in names:
        body = files[name + ".pel"].decode().split("{", 1)[1]
        calls[name] = set(re.findall(r"\b(\w+)\s*\(", body)) & names
    seen = set()
    pending = ["main"]
    while pending:
        node = pending.pop()
        if node not in seen:
            seen.add(node)
            pending.extend(calls[node])
    require(target in seen and seen == names, "unreachable function in fixture")
    return dict(local_sources=len(names), direct_callers=sum(target in children for children in calls.values()))


def workload(fixture, count):
    sources, name = common["sources"](fixture)
    files = {p: common["digest"](data) for p, data in sources.items()}
    initial = sources[name + ".pel"]
    rows = {"initial": common["digest"](initial)}
    rows.update((label, common["digest"](raw)) for label, raw in common["variants"](fixture, initial, count))
    key = common["digest"](json.dumps([name, files, rows], sort_keys=True, separators=(",", ":")).encode())
    return name, files, rows, key, graph(sources, name)


def process(row):
    require(all(positive(row[k]) for k in METRICS) and type(row["samples"]) is int and row["samples"] >= 0,
            "invalid timing sample")


def profile(name, label, row):
    stats = row["profile"]
    seconds = stats["seconds"]
    tail = ["bodies", "end"] if label == "invalid" else ["bodies", "generated", "checked", "replayed", "end"]
    wall = row["process"]["wall_s"]
    require(list(seconds)[:2] == ["inputs", "sources"] and list(seconds)[-len(tail):] == tail
            and all(type(n) in (int, float) and math.isfinite(n) and n >= 0 for n in seconds.values())
            and sum(seconds.values()) <= wall + .002, "missing or inconsistent edit stages")
    if label == "invalid":
        require(not {"generated", "checked", "replayed"}.intersection(seconds), "rejected proof was replayed")
    else:
        after = seconds["checked"] + seconds["replayed"] + seconds["end"]
        require(sum(seconds.values()) - after <= row["generated_s"] + .002, "invalid generation timing")
    for part in ("proof", "body", "target"):
        account["check_counts"](label + "/" + part, stats[part])
    proposals = stats["proposals"]
    require(len(proposals) == 1 and proposals[0]["name"] == name and proposals[0]["kind"] == "native"
            and type(proposals[0]["instructions"]) is int and proposals[0]["instructions"] > 0 and name + "_draft" not in stats["target_cost_s"],
            "missing native instruction proposal or unexpected draft proof")
    status = stats["body_status"]
    hit = label in {"warm", "restore"}
    expected = account["HITS"] if hit else {"failed" if label == "invalid" else "proved"}
    require(status in expected and stats["body"]["statuses"] == {status: 1}
            and stats["body"]["searched"] == ([] if hit else [name + "_body"])
            and not stats["link_cost_s"] and positive(stats["body_s"])
            and stats["body_s"] <= row["process"]["wall_s"] + .01, "wrong body proof or timing")
    if label != "initial":
        require(stats["proof"] == stats["target"] and stats["proof"]["count"] >= 1
                and all(s.startswith(name + "_") for s in stats["proof"]["searched"]),
                "editor performed nonlocal work")
    if hit:
        require(stats["workers"] == 0 and not stats["proof"]["searched"], "unexpected search on restored input")


def replay(name, label, row, first):
    require(row["stages"] == ["generated", "checked"] and row["linked"] is False and digest(row["inputs"])
            and positive(row["generated_s"]) and row["generated_s"] < row["process"]["wall_s"], "wrong response stages or latency")
    local, check = row["local"], row["checker"]
    proofs = local["proofs"]
    require(proofs.keys() == local["inferences"].keys() and {"face", "code", "body"} <= proofs.keys()
            and all(map(digest, [*proofs.values(), *local["inferences"].values(), local["instructions"],
                                 check["Code"], check["Evidence"]])), "missing local evidence")
    require(check["OK"] is True and check["Name"] == name and check["Calls"] == row["calls"] == []
            and all(check[k] == proofs[p] for k, p in (("Proof", "body"), ("Face", "face"), ("Machine", "code")))
            and all(check[k] == first["checker"][k] for k in ("Contract", "Face"))
            and f"pel_{name}_spec" in check["Contract"] and type(check["LocalStack"]) is int and check["LocalStack"] >= 0
            and set(check["Axioms"]) <= {"eta", "infinity", "select"}, "editor evidence does not match")
    hits, files, steps, replayed = (check[k] for k in ("Hits", "Files", "Steps", "Replayed"))
    require(all(type(n) is int for n in (hits, files, steps, replayed, check["Bytes"]))
            and 0 <= hits <= files and files >= 3 and check["Bytes"] > 0 and check["Bytes"] % 4 == 0 and 0 < steps
            and 0 <= replayed <= steps and (hits == files) == (replayed == 0), "invalid replay work")
    if label == "initial":
        require(hits == 0 and replayed == steps, "first proof was not checked from scratch")
    elif label in ("warm", "restore"):
        require(local == first["local"] and row["inputs"] == first["inputs"]
                and all(check[k] == first["checker"][k] for k in ("Code", "Bytes", "Evidence", "Steps", "Files",
                                                                 "Axioms", "LocalStack")), "failed proof restoration")
        require(label != "warm" or hits == files, "unchanged graph was replayed")
    else:
        require(replayed > 0 and hits < files and check["Proof"] != first["checker"]["Proof"]
                and check["Evidence"] != first["checker"]["Evidence"], "missing independent check after edit")


def session(trial, fixture, count, jobs, tools, keep, *, cache=None):
    if cache is None:
        cache = "empty" if fixture == FIXTURES[0] else "preexisting"
    name, files, expected, key, shape = workload(fixture, count)
    require(trial["schema"] == "pel-edit-session-2" and trial["passed"] is True and trial["fixture"] == fixture
            and trial["compiler"] == MODE and trial["jobs"] == jobs and trial["target"] == name
            and trial["cache"] == cache
            and trial["files"] == files and trial["kept_proofs"] is keep and trial["tools"] == tools,
            "different editor inputs or mode")
    rows = trial["phases"]
    require(list(rows) == list(expected), "missing or reordered phase")
    for label, row in rows.items():
        require(row["source"] == expected[label], "wrong edit bytes")
        process(row["process"])
        profile(name, label, row)
        if label == "invalid":
            require(row["stages"] == ["rejected"] and row["rejected"] == "no proof"
                    and all(k not in row for k in ("local", "checker", "generated_s")), "invalid edit produced a proof")
        else:
            replay(name, label, row, rows["initial"])
    sums = {k: sum(r["process"][k] for r in rows.values()) for k in ("cpu_s", "wall_s", "samples")}
    all_rows = trial["session"]
    measured = all_rows["total_cpu_s"]
    require(all_rows["status"] == 0 and sessions["cpu_account"](rows, all_rows) == trial["request_cpu_s"]
            and positive(measured) and positive(all_rows["total_wall_s"]) and positive(all_rows["peak_mib"])
            and type(all_rows["samples"]) is int and all_rows["samples"] >= sums["samples"] > 0
            and positive(all_rows["interval_s"]) and all_rows["interval_s"] <= .02
            and positive(all_rows["cpu_tick_s"]) and all_rows["cpu_tick_s"] <= .05
            and all_rows["peak_mib"] >= max(r["process"]["peak_mib"] for r in rows.values())
            and abs(measured - all_rows["last_snapshot_cpu_s"] - all_rows["shutdown_cpu_s"]) < .000002
            and all_rows["total_wall_s"] + .001 >= sums["wall_s"]
            and abs(trial["request_cpu_s"] - sums["cpu_s"]) < .000002, "unreliable session accounting")
    stats = sessions["summarize"](rows)
    require(stats == trial["summary"] and stats["distinct"]["bodies"] == count
            and len({row["inputs"] for row in rows.values() if "inputs" in row}) == count + 1,
            "repeated changes or wrong distribution")
    values = dict(wall_p50_s=stats["wall_s"]["p50"], wall_p95_s=stats["wall_s"]["p95"],
                  cpu_p50_s=stats["cpu_s"]["p50"], peak_mib=stats["peak_mib"]["maximum"],
                  proof_rate=stats["proof"]["hits"] / stats["proof"]["requests"],
                  replay_rate=stats["checker"]["Hits"] / stats["checker"]["Files"])
    values.update({k + "_s": rows[k]["process"]["wall_s"] for k in ("initial", "warm", "invalid", "restore")})
    fresh = [row["profile"]["seconds"] for k, row in rows.items() if k.startswith("edit-")]
    costs = {stage: sessions["distribution"]([times[stage] for times in fresh])
             for stage in ("inputs", "sources", "code", "bodies", "generated", "checked", "replayed")}
    return dict(inputs=key, graph=shape, values=values, stages_s=costs)


def consistency(result, trial, tools):
    full = result["full"]
    require(full["proposal"] == "compare" and full["cache"] == "empty" and full["tools"] == tools and full["replay"] is True
            and full["summary"] == sessions["base"]["summary"](full["phases"])
            and list(full["phases"]) == list(trial["phases"]), "wrong full-build control")
    compare = sessions["compare"](trial["phases"], full, trial)
    require(result["comparison"] == compare, "different function evidence")
    for label, row in full["phases"].items():
        process(row["process"])
        native, = trial["phases"][label]["profile"]["proposals"]
        require(row["profile"]["proposals"] == [native | dict(kind="matched")]
                and row["process"]["status"] == int(label == "invalid"), "full-build status or instruction mismatch")
        if label == "invalid":
            require("evidence" not in row and "replay" not in row, "full build accepted invalid input")
        else:
            evidence = row["evidence"]
            require(evidence["linked_bytes"] == trial["phases"][label]["checker"]["Bytes"]
                    and digest(evidence["link"]["program"])
                    and all(map(digest, evidence["local"]["proofs"].values())),
                    "incomplete full program or wrong linked size")
        if label in {"initial", "edit-0", "restore"}:
            require(row["replay"]["status"] == 0 and re.search(
                r"checked: [1-9]\d* traces, [1-9]\d* inferences, [1-9]\d* bytes by check.go; "
                r"[1-9]\d* traces, [1-9]\d* inferences, [1-9]\d* bytes by check.py; unchecked: 0$", row["checked"]),
                "incomplete full-build replay")
    final = full["phases"]["restore"]["evidence"]["local"]["proofs"]
    worker = result["worker"]
    require(worker["schema"] == "pel-resident-prover-1" and worker["passed"] is True and worker["rounds"] >= 4
            and worker["tool"] == tools["pel-prover"]
            and all(worker["proofs"][p]["holproof"] == final[p] for p in ("code", "body"))
            and all(len(worker["rows"][m][k]) == worker["rounds"]
                    for m in ("process", "worker") for k in ("draft", "code", "body"))
            and set(worker["checks"]["failed"]) == {"not_in_next_request", "empty_after_success", "same_size_same_time",
                                                    "same_size_prove", "missing", "missing_file"}
            and set(worker["checks"]["passed"]) == {"theory", "same_theory", "unchanged", "copy", "restored", "after_errors"},
            "incomplete prover isolation or stale worker export")
    require(worker["profile"] is True and worker["name"] == trial["target"] and positive(worker["peak_mib"])
            and set(worker["rows"]) == {"process", "worker"}
            and all(set(parts) == {"draft", "code", "body"} for parts in worker["rows"].values())
            and all(positive(row["cpu_s"]) and positive(row["wall_s"]) for parts in worker["rows"].values()
                    for series in parts.values() for row in series)
            and worker["medians"] == workers["summarize"](worker["rows"], worker["rounds"])
            and all(digest(proof[k]) for proof in worker["proofs"].values() for k in ("holproof", "lib")),
            "invalid worker measurements")
    inv = result["invalidation"]
    probes = inv["checks"]
    rejected = {"syntax", "name", "missing_imports", "cycle", "relative", "removed_code", "missing_body", "truncated_code",
                "corrupt_body", "missing_face", "model_same_size_time", "wrong_contract", "wrong_installed", "body_newline"}
    changed = {"order", "changed_code", "transitive_face"}
    restores = {s + "_restore" for s in (rejected | changed) - {"syntax", "name"}}
    required = rejected | changed | restores | {"initial", "unchanged", "after_invalid_request", "restored"}
    history = inv["schema"] == "pel-editor-invalidation-2"
    require((history or inv["schema"] == "pel-editor-invalidation-1") and inv["passed"] is True
            and inv["checker"] == tools["pel-check"] and inv["body"] == final["body"]
            and probes.keys() == required and inv["files"] >= 3 and probes["initial"]["hits"] == 0,
            "incomplete checker invalidation checks")
    for label, row in probes.items():
        require(row["accepted"] is (label not in rejected), f"wrong result after {label}")
        if label in rejected:
            continue
        require(row["files"] == inv["files"] and 0 <= row["hits"] <= row["files"]
                and (row["hits"] == row["files"]) == (row["replayed"] == 0) and row["replayed"] >= 0
                and digest(row["evidence"])
                and (row["evidence"] != probes["initial"]["evidence"]) == (label in changed)
                and (row["replayed"] > 0) == (label == "initial" or label in changed or
                    (not history and label.removesuffix("_restore") in changed))
                and (label != "order" or row["hits"] == row["files"] - 1)
                and (label != "changed_code" or row["hits"] == row["files"] - 2)
                and (label != "transitive_face" or row["hits"] <= row["files"] - 3),
                f"unexpected reuse on {label}")


def changes(data):
    graph = data["graph"]["rows"]
    instances = data["instances"]["rows"]
    bad = {"raced", "bad_body", "weaker_contract", "settings", "illegal_name", "bad_unit", "foreign_approval"}
    require(data["schema"] == "pel-edit-changes-1" and data["passed"] is True
            and graph.keys() == bad | {"initial", "repeat", "same_size_and_time", "caller", "conditional",
                                       "restore", "approved", "approval_restore"}
            and instances.keys() == {"byte", "word", "generic_call", "generic_interface", "generic_restore"},
            "incomplete dependency checks")
    for label, row in (graph | instances).items():
        if label in bad | {"generic_interface"}:
            stages = ["generated", "rejected"] if label == "raced" else ["rejected"]
            require(row["stages"] == stages and row["reason"] and "proof" not in row, f"accepted {label}")
        else:
            require(row["stages"] == ["generated", "checked"] and all(digest(row[k]) for k in
                    ("code", "face", "inputs", "proof")), f"missing evidence on {label}")
    first, edited, caller = (graph[k] for k in ("initial", "same_size_and_time", "caller"))
    require(first["proof"] == graph["repeat"]["proof"] and not graph["repeat"]["replayed"]
            and all(first[k] != edited[k] for k in ("proof", "code", "inputs")) and first["face"] == edited["face"]
            and graph["raced"]["reason"] == "changed during independent replay"
            and caller["proof"] == graph["conditional"]["proof"] == graph["restore"]["proof"]
            and caller["inputs"] != graph["conditional"]["inputs"] and caller["calls"] == ["node_3"]
            and first["inputs"] != graph["approved"]["inputs"] == graph["approval_restore"]["inputs"]
            and instances["byte"]["code"] != instances["word"]["code"]
            and instances["generic_call"]["calls"] == ["get__pel_u64"]
            and instances["generic_call"]["proof"] == instances["generic_restore"]["proof"],
            "wrong dependency identity")


def assess(result, limits=None):
    jobs, count, trials = (result[k] for k in ("jobs", "edits", "trials"))
    tools = {k: result["tools"][k] for k in ("pel", "pel-prover", "pel-check")}
    require(result["schema"] == "pel-editcheck-1" and list(trials) == list(FIXTURES)
            and type(jobs) is int and 1 <= jobs <= 64 and type(count) is int and 1 <= count <= 1024
            and all(trial[k] == result["full"][k] for trial in trials.values() for k in ("cpu", "os", "python", "harness"))
            and {"session.py", "worker.py", "baseline.py", "monitor.py", "workload.py"} <= result["full"]["harness"].keys()
            and all(map(digest, result["full"]["harness"].values()))
            and type(result["keep_work"]) is bool and set(result["tools"]) == set(tools) | {"pel-verify"}
            and set(result["replay_tools"]) == {"check.py", "checkall.py", "guard.py"}
            and all(map(digest, [*result["tools"].values(), *result["replay_tools"].values()])),
            "unexpected editor measurement")
    checks = {key: session(trials[key], key, count, jobs, tools, result["keep_work"]) for key in FIXTURES}
    consistency(result, trials["slice"], tools)
    changes(result["changes"])
    failures = []
    if limits is not None:
        require(limits["schema"] == "pel-edit-budget-1" and limits["jobs"] == jobs and limits["edits"] == count >= 20
                and set(limits["fixtures"]) == set(FIXTURES), "wrong edit budget")
        for key, measurement in checks.items():
            bound = limits["fixtures"][key]
            require(bound["inputs"] == measurement["inputs"] and set(bound["limits"]) == set(FIELDS)
                    and all(positive(n) for n in bound["limits"].values()) and bound["limits"]["wall_p95_s"] <= .5
                    and all(bound["limits"][k] <= 1 for k in ("proof_rate", "replay_rate")),
                    f"changed edit workload or invalid limits for {key}")
            for metric, target in bound["limits"].items():
                actual = measurement["values"][metric]
                minimum = metric.endswith("_rate")
                if (actual < target if minimum else actual > target):
                    failures.append(f"{key} {metric} {actual:.6f}, expected {'>=' if minimum else '<='} {target}")
    return dict(passed=not failures, failures=failures, checks=checks)
