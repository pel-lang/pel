import argparse
import json
import os
from pathlib import Path
import runpy
import time


HERE = Path(__file__).resolve().parent
pairs = runpy.run_path(str(HERE / "pairs.py"))
transactions = runpy.run_path(str(HERE / "transactions.py"))
work, verdict, require, session, snap, scratch = (transactions[k] for k in (
    "base", "verdict", "require", "session", "snap", "scratch"))
CASES = ("checker", "shared-1025", "shared-16383")


def plan(case, count):
    if case == "checker":
        files, first = work["workload"]("read")
        second, changed, kind = "put", "tm_kind", "call"
    else:
        files, first = work["workload"](case)
        index = int(case.split("-")[1]) // 2
        second, changed, kind = f"node_{index+1}", f"node_{index+2}", case
    changes = dict(work["edits"](kind, changed, files, count))
    edits = [(changed + ".pel", changes[f"edit-{i}"]) for i in range(count)]
    require(len(set(edits)) == count, "repeated sibling edit")
    return files, first, second, edits


def trial(out, folder, tools, jobs, case, count, idle, reuse, cache):
    files, a, b, edits = plan(case, count)
    path = folder / "project"
    path.mkdir(parents=True)
    for key, data in files.items():
        (path / key).write_bytes(data)
    env = {k: v for k, v in os.environ.items() if not k.startswith("PEL_")}
    env.update(PEL_CACHE=str(cache or folder / "cache"), PEL_JOBS=str(jobs), PEL_FAST="1", PEL_NO_DIAGNOSE="1",
               PEL_EDIT_RETAIN=str(int(reuse)))
    out.update(files=len(files), lines=sum(len(raw.splitlines()) for raw in files.values()), targets=[a, b],
               changed=edits[0][0])
    known = {}
    rows = out["phases"] = {}
    tree = None

    def ask(label, target, changes):
        nonlocal tree
        client_cpu = 0
        if label != "initial":
            idle.before(case + "/" + label)

        def prepare():
            nonlocal tree, client_cpu
            start = time.thread_time()
            if tree is None:
                tree = snap["root"](files)
            tree, payload = snap["request"](tree, target, changes)
            client_cpu = time.thread_time() - start
            return payload

        def confirm(events):
            nonlocal client_cpu
            start = time.thread_time()
            require(all(e["inputs"] == snap["identity"](tree) and e["snapshot"] == snap["SCHEMA"]
                        and e["applied"] is True for e in events.values()), "wrong snapshot for " + label)
            client_cpu += time.thread_time() - start

        events, metrics = editor.request(target, prepare=prepare, confirm=confirm)
        files.update(changes)
        require(snap["identity"](snap["root"](files)) == snap["identity"](tree), "wrong tree for " + label)
        metrics["client_cpu_s"] = round(client_cpu, 6)
        checked = events.get("checked", {})
        expected = target in known and reuse
        if expected:
            prior = known[target]
            require(list(events) == ["checked"] and checked["reused_from"] == prior["id"]
                    and checked["reused_inputs"] == prior["inputs"] and checked["checker"] == prior["checker"],
                    "wrong cross-request verdict for " + label)
        else:
            session["check"](events, label, target)
        prior = known.setdefault(target, checked)
        report = checked["checker"]
        require("reused_from" in checked if expected else "reused_from" not in checked, "wrong reuse mode")
        require(checked["name"] == target and checked["calls"] == prior["calls"] and checked["linked"] is False
                and verdict(report) == verdict(prior["checker"]), "changed verdict in " + label)
        rows[label] = dict(process=metrics, target=target, input=checked["inputs"], evidence=report["Evidence"],
                           reused=checked.get("reused_from"), replayed=0 if expected else report["Replayed"])
        print(case, label, round(metrics["confirmed_s"] * 1000, 3), flush=True)

    idle.before(case + "/initial")
    with session["Session"]((tools / "pel", "edit", path, "--snapshot"), env, folder / "editor.log") as editor:
        out["session"] = editor.summary
        ask("initial", a, {})
        ask("other", b, {})
        for i, (key, raw) in enumerate(edits):
            ask(f"edit-{i}", a, {key: raw})
            ask(f"switch-{i}", b, {})
    require(not (path / "build").exists(), "editing published artifacts")
    out["cpu_s"] = session["cpu_account"](rows, out["session"])
    out["summary"] = summarize(rows)


def drivers():
    helpers = {f: pairs["sha"](HERE / (f + ".py")) for f in ("transactions", "unrelated")}
    return {**pairs["drivers"](), **helpers}


def expected(files, a, b, edits):
    tree = snap["root"](files)
    yield "initial", a, snap["identity"](tree), 1
    yield "other", b, snap["identity"](tree), 2
    for index, (key, raw) in enumerate(edits):
        tree, _ = snap["request"](tree, a, {key: raw})
        yield f"edit-{index}", a, snap["identity"](tree), 1
        yield f"switch-{index}", b, snap["identity"](tree), 2


def summarize(rows):
    result = {}
    for prefix in ("edit", "switch"):
        values = [row for key, row in rows.items() if key.startswith(prefix + "-")]
        result[prefix] = {field: work["distribution"]([r["process"][field] for r in values])
                          for field in pairs["METRICS"]}
        result[prefix]["reused"] = sum(r["reused"] is not None for r in values)
    return result


def validate(result, retained=False):
    count, cases = result["count"], result["cases"]
    require(result["schema"] == "pel-unrelated-edits-3" and result["passed"] is True
            and type(count) is int and 1 <= count <= 512 and cases and set(cases) <= set(CASES)
            and type(result["jobs"]) is int and 1 <= result["jobs"] <= 32
            and type(result["shared"]) is type(result["reuse"]) is bool
            and result["drivers"] == drivers() and set(result["tools"]) == {"pel", "pel-prover", "pel-check"}
            and all(pairs["fingerprint"](h) for h in result["tools"].values()), "invalid benchmark inputs")
    if retained:
        require(set(cases) == set(CASES) and count >= 20 and not result["shared"]
                and result.get("idle", {}).get("limit", 0) > 0, "incomplete benchmark")
    pauses = []
    for case, report in cases.items():
        files, a, b, edits = plan(case, count)
        rows = report["phases"]
        steps = list(expected(files, a, b, edits))
        require(list(rows) == [label for label, *_ in steps] and report["targets"] == [a, b]
                and report["files"] == len(files) and report["lines"] == sum(len(v.splitlines()) for v in files.values())
                and report["changed"] == edits[0][0] and edits[0][0] not in (a + ".pel", b + ".pel"), "wrong workload")
        proofs = {}
        for label, target, root, index in steps:
            pauses.append(case + "/" + label)
            row = rows[label]
            cost = row["process"]
            require(row["target"] == target and row["input"] == root and pairs["fingerprint"](row["evidence"])
                    and proofs.setdefault(target, row["evidence"]) == row["evidence"], "verdict changed")
            require(type(row["replayed"]) is int and row["replayed"] >= 0
                    and all(pairs["number"](cost[k]) for k in pairs["METRICS"]) and cost["peak_mib"] > 0
                    and 0 <= cost["prepare_s"] <= cost["wall_s"] <= cost["confirmed_s"] and cost["wall_s"] > 0
                    and type(cost["samples"]) is int and cost["samples"] >= 0, "invalid measurements")
            if label in ("initial", "other"):
                require(row["reused"] is None and row["replayed"] > 0, "initial verdict missing")
            else:
                require(row["replayed"] == 0, "unrelated edit caused proof replay")
                if result["reuse"]:
                    require(type(row["reused"]) is int and row["reused"] == index, "wrong retained verdict")
                else:
                    require(row["reused"] is None, "baseline skipped request")
        require(len(set(proofs.values())) == 2 and report["summary"] == summarize(rows), "invalid summary")
        stats = report["session"]
        require(stats["status"] == 0 and stats["peak_mib"] >= max(r["process"]["peak_mib"] for r in rows.values())
                and session["cpu_account"](rows, stats) == report["cpu_s"], "incorrect editor totals")
    if "idle" in result:
        runpy.run_path(str(work["ROOT"] / "hol/runbudget.py"))["check_pauses"](result["idle"], pauses)


def compare(before, after, retained=False):
    for lane in (before, after):
        validate(lane, retained)
    require(not before["reuse"] and after["reuse"]
            and all(before[k] == after[k] for k in ("count", "jobs", "shared", "drivers", "tools"))
            and before["cases"].keys() == after["cases"].keys(), "incomparable benchmark runs")
    for case, original in before["cases"].items():
        for label, a in original["phases"].items():
            b = after["cases"][case]["phases"][label]
            require(all(a[k] == b[k] for k in ("target", "input", "evidence")), "different proof or edit")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("--bin", type=Path, required=True)
    parser.add_argument("--case", choices=CASES, action="append")
    parser.add_argument("--count", type=int, default=20)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--baseline", action="store_true")
    parser.add_argument("--cache", type=Path)
    args, idle = scratch["options"](parser)
    cases = args.case or CASES
    require(1 <= args.count <= 512 and 1 <= args.jobs <= 32 and len(set(cases)) == len(cases), "bad arguments")
    folder = args.output.resolve()
    folder.mkdir(parents=True)
    tools = args.bin.resolve()
    result = dict(schema="pel-unrelated-edits-3", drivers=drivers(), cases={}, count=args.count, jobs=args.jobs,
                  tools=work["identity"](tools), shared=args.cache is not None, reuse=not args.baseline, passed=False)
    try:
        with scratch["workspace"](folder, result, True) as temp:
            for case in cases:
                current = result["cases"][case] = {}
                trial(current, temp / case, tools, args.jobs, case, args.count, idle, result["reuse"],
                      args.cache.resolve() if args.cache else None)
        require(work["identity"](tools) == result["tools"], "tools changed")
        idle.record(result)
        result["passed"] = True
        validate(result)
    except Exception:
        result["passed"] = False
        raise
    finally:
        idle.record(result)
        (folder / "result.json").write_text(json.dumps(result, allow_nan=False, indent=2) + "\n")


if __name__ == "__main__":
    main()
