import argparse
from contextlib import closing, ExitStack
import hashlib
import json
import math
from pathlib import Path
import platform
import runpy


HERE = Path(__file__).resolve().parent
src = runpy.run_path(str(HERE / "scenarios.py"))
require, snap, scratch, sha = (src[k] for k in ("require", "snap", "scratch", "sha"))
distribution = src["distribution"]
SIDES = ("before", "after")
METRICS = ("wall_s", "confirmed_s", "prepare_s", "client_cpu_s", "cpu_s", "peak_mib")
WORK = ("Files", "Hits", "Steps", "Replayed", "Obligations", "ObligationHits", "SavedSteps", "Captured")
CHANGED = src["CASES"]
THRESHOLDS = (20, 100, 250, 500)


def digest(value):
    return hashlib.sha256(json.dumps(value, separators=(",", ":"), sort_keys=True, allow_nan=False).encode()).hexdigest()


def fingerprint(value):
    return isinstance(value, str) and len(value) == 64 and all(c in "0123456789abcdef" for c in value)


def drivers():
    files = ("pairs", "scenarios", "snapshot", "session", "baseline", "workload", "monitor", "costs")
    return {name: sha(HERE / (name + ".py")) for name in files}


def sequence(name, target, files, count):
    tree = snap["root"](files)
    for label, kind, target, changes in src["schedule"](name, files, target, count):
        tree, _ = snap["request"](tree, target, changes)
        yield label, snap["identity"](tree), kind, target


def order(index, phase):
    return SIDES if (index + phase // 2) % 2 == 0 else SIDES[::-1]


def readout(record):
    stats = dict(process=record["process"], inputs=record["inputs"], stages=record["stages"])
    if "reused_from" in record:
        stats.update(reused_from=record["reused_from"])
        return stats
    profile = record["profile"]
    proof = profile["proof"]
    stats.update(proofs=proof["count"], hits=proof["hits"], body=profile["body_status"],
                 searched=proof["searched"], seconds=profile["seconds"])
    if "checker" in record:
        stats.update(generated_s=record["generated_s"], check={k: record["checker"].get(k, 0) for k in WORK})
    return stats


def compare(a, b, before, after, same_work=True):
    def stable(item):
        report = item["checker"]
        return {k: v for k, v in report.items() if k not in WORK[3:] and k != "Hits"}

    if "rejected" in a or "rejected" in b:
        require(a.get("rejected") == b.get("rejected") == "no proof", "disagreement about proof failure")
        return None
    require(stable(a) == stable(b) and a["calls"] == b["calls"] and a["updates"] == b["updates"]
            and a["linked"] is b["linked"] is False, "independent checks disagree")
    if "local" in a and "local" in b:
        require(a["local"] == b["local"], "instructions or proof traces differ")
    if same_work and "check" in before and "check" in after:
        require(before["check"]["Hits"] == after["check"]["Hits"]
                and before["check"]["Replayed"] + before["check"]["SavedSteps"]
                == after["check"]["Replayed"] + after["check"]["SavedSteps"], "different proof graph work")
    r = stable(a)
    return dict(code=r["Code"], machine=r["Machine"], proof=r["Proof"], face=r["Face"],
                graph=r["Evidence"], contract=digest(r["Contract"]), calls=r["Calls"], axioms=r["Axioms"],
                files=r["Files"], steps=r["Steps"], size=r["Bytes"], stack=r["LocalStack"])


def summarize(rows):
    out = {}
    for stage in ("edit", "repeat"):
        selected = [r for label, r in rows.items() if label.startswith(stage + "-")]
        group = out[stage] = {}
        for side in SIDES:
            series = [row[side] for row in selected]
            lane = group[side] = {key: distribution([r["process"][key] for r in series]) for key in METRICS}
            lane["within_ms"] = {str(k): sum(r["process"]["confirmed_s"] * 1000 <= k for r in series)
                                 for k in THRESHOLDS}
            lane["memoized"] = sum("reused_from" in r for r in series)
            lane["proof"] = {k: sum(r.get(k, 0) for r in series) for k in ("proofs", "hits")}
            lane["checker"] = {k: sum(r.get("check", {}).get(k, 0) for r in series) for k in WORK}
            if stage == "edit":
                lane["generated_s"] = distribution([r["generated_s"] for r in series])
                lane["checked_s"] = distribution([round(r["process"]["wall_s"]-r["generated_s"], 6) for r in series])
        group["over_before"] = {key: group["after"][key]["p50"] / group["before"][key]["p50"]
                                for key in ("confirmed_s", "peak_mib", "cpu_s") if group["before"][key]["p50"] > 0}
    return out

def by_kind(rows):
    return {kind: summarize({k: r for k, r in rows.items() if r["kind"] == kind}) for kind in src["MIXED"]}


def run_case(folder, index, key, tools, modes, jobs, count, idle, preparation):
    files, target = src["workload"](key)
    values = {k: {} for k in SIDES}
    rows = {}
    data = dict(target=target, files=len(files), lines=sum(len(v.splitlines()) for v in files.values()),
                source=snap["identity"](snap["root"](files)), phases=rows)
    with ExitStack() as entered:
        active = {s: entered.enter_context(closing(src["stream"](
            values[s], folder / s, tools[s], jobs, count, key, modes[s], idle,
            prefix=f"{key}/{s}/", profile_enabled="compiler", preparation=preparation[s]))) for s in SIDES}
        for i, (label, identity, kind, name) in enumerate(sequence(key, target, files, count)):
            pair = order(index, i)
            for side in pair:
                require(next(active[side]) == label, "incompatible edit sequence")
            a, b = (values[s]["phases"][label] for s in SIDES)
            before, after = readout(a), readout(b)
            require(all(v["target"] == name and v["kind"] == kind for v in (a, b)), "wrong target")
            common = values["before"]["tools"]["pel-check"] == values["after"]["tools"]["pel-check"]
            proof = compare(a, b, before, after, key != "mixed" or common)
            row = rows[label] = dict(target=name, kind=kind, first=pair[0], snapshot=identity, before=before, after=after, evidence=proof)
            if proof is not None and (label == "warm" or label.startswith("repeat-")):
                require(proof == list(rows.values())[-2]["evidence"], "repeat produced different proof")
        for side in SIDES:
            require(next(active[side], None) is None, "extra edit response")
    for side in SIDES:
        sample = values[side]
        data[side] = dict(session=sample["session"], cpu_s=sample["cpu_s"])
    data["summary"] = summarize(rows)
    if key == "mixed":
        data["by_kind"] = by_kind(rows)
    return data


def number(value, minimum=0):
    return type(value) in (int, float) and math.isfinite(value) and value >= minimum


def validate_lane(row, label, index, target, side, resident):
    data = row[side]
    sample = data["process"]
    require(all(number(sample[k]) for k in METRICS) and sample["peak_mib"] > 0 and
            0 <= sample["prepare_s"] <= sample["wall_s"] <= sample["confirmed_s"] and sample["wall_s"] > 0 and
            type(sample["samples"]) is int and sample["samples"] >= 0 and number(sample["idle_cpu_s"]),
            "invalid response timings")
    if resident:
        require(data["inputs"] == row["snapshot"], "wrong snapshot")
    elif label == "invalid":
        require(data["inputs"] is None, "unexpected input on rejection")
    else:
        require(fingerprint(data["inputs"]), "missing disk identity")
    repeat = label == "warm" or label.startswith("repeat-")
    if repeat and resident:
        require(data["stages"] == ["checked"] and data["reused_from"] == index and
                set(data) == {"inputs", "process", "stages", "reused_from"}, "wrong immutable response")
        return
    require("reused_from" not in data and type(data["proofs"]) is type(data["hits"]) is int and
            0 <= data["hits"] <= data["proofs"] and data["proofs"] > 0 and
            len(data["searched"]) == data["proofs"] - data["hits"], "invalid proof totals")
    if label == "invalid":
        require(data["stages"] == ["rejected"] and data["body"] == "failed" and "check" not in data
                and "generated_s" not in data and target + "_body" in data["searched"], "wrong failed proof")
        return
    check = data["check"]
    evidence = row["evidence"]
    require(data["stages"] == ["generated", "checked"] and 0 < data["generated_s"] <= sample["wall_s"] and
            all(type(check[k]) is int and check[k] >= 0 for k in WORK) and
            check["Files"] == evidence["files"] and check["Steps"] == evidence["steps"] and
            check["Hits"] <= check["Files"] and check["Captured"] <= check["Files"] and
            (resident or not check["Captured"]) and check["Replayed"] + check["SavedSteps"] <= check["Steps"] and
            check["ObligationHits"] <= min(check["SavedSteps"], check["Obligations"]) and
            (check["ObligationHits"] == 0) == (check["SavedSteps"] == 0), "bad independent replay totals")
    if label == "initial":
        require(check["Replayed"] == check["Steps"] and check["Hits"] == check["Captured"] == 0 and
                data["body"] == "proved" and target + "_body" in data["searched"], "cold run skipped work")
    elif repeat:
        require(not data["searched"] and data["body"] == "unchanged" and check["Hits"] == check["Files"]
                and check["Replayed"] == check["SavedSteps"] == 0, "disk repeat did not reuse")
    elif label.startswith(("edit-", "prime-")):
        require(data["body"] == "proved" and target + "_body" in data["searched"] and
                0 < check["Replayed"] <= check["Steps"] and check["Hits"] < check["Files"], "not a fresh proof")
    else:
        require(label == "restore" and not data["searched"] and data["body"] in {"shared", "unchanged", "kept"},
                "restoration did not reuse original evidence")

def validate(result, retained=False):
    count, cases = result["count"], result["cases"]
    modes = result["modes"]
    preparation = result["preparation"]
    require(result["schema"] == "pel-edit-pairs-1" and result["passed"] is True and
            type(count) is int and 1 <= count <= 512 and type(result["jobs"]) is int and 1 <= result["jobs"] <= 32 and
            set(modes) == set(SIDES) and all(mode in ("disk", "snapshot") for mode in modes.values()) and
            set(preparation) == set(SIDES) and all(preparation[s] is None or
            (modes[s] == "snapshot" and type(preparation[s]) is int and 0 <= preparation[s] <= 2) for s in SIDES) and
            cases and cases.keys() <= set(CHANGED) and result["drivers"] == drivers() and
            set(result["tools"]) == set(SIDES) and
            all(set(v) == {"pel", "pel-prover", "pel-check"} and all(map(fingerprint, v.values()))
                for v in result["tools"].values()), "invalid edit comparison")
    if retained:
        require(count >= 20 and set(cases) == set(CHANGED) and result.get("idle", {}).get("limit", 0) > 0 and
                modes == {"before": "disk", "after": "snapshot"} and all(v is None for v in preparation.values()),
                "incomplete retained comparison")
    pauses = []
    for i, (case, value) in enumerate(cases.items()):
        files, target = src["workload"](case)
        phases = value["phases"]
        expected = list(sequence(case, target, files, count))
        require(value["target"] == target and value["files"] == len(files) and
                value["lines"] == sum(len(v.splitlines()) for v in files.values()) and
                value["source"] == expected[0][1] and list(phases) == [r[0] for r in expected], "workload differs")
        proofs = {}
        for step, (label, root, kind, name) in enumerate(expected):
            row = phases[label]
            require(row["target"] == name and row["kind"] == kind, "unexpected target or change")
            require(row["first"] == order(i, step)[0] and row["snapshot"] == root, "changed order or input")
            report = row["evidence"]
            previous = phases[expected[step-1][0]] if step else None
            if label == "invalid":
                require(report is None, "invalid proof accepted")
            else:
                require(all(fingerprint(report[k]) for k in ("code", "machine", "proof", "face", "graph", "contract"))
                        and report["size"] > 0 and report["size"] % 4 == 0
                        and report["files"] > 0 and report["steps"] > 0 and report["stack"] >= 0
                        and set(report["axioms"]) <= {"eta", "select", "infinity"}
                        and (kind not in ("call", "callee") or "get" in report["calls"]), "missing independent result")
                if label.startswith("edit-"):
                    proofs.setdefault(kind, []).append(report)
                if label == "warm" or label.startswith("repeat-"):
                    require(report == previous["evidence"] and all(row[s]["inputs"] == previous[s]["inputs"] for s in SIDES),
                            "stale repeat")
                if label == "restore":
                    require(report == phases["initial"]["evidence"] and
                            all(row[s]["inputs"] == phases["initial"][s]["inputs"] for s in SIDES), "bad restoration")
            for side in order(i, step):
                pauses.append(f"{case}/{side}/{label}")
                validate_lane(row, label, step, name, side, modes[side] == "snapshot")
            common = result["tools"]["before"]["pel-check"] == result["tools"]["after"]["pel-check"]
            if (case != "mixed" or common) and all("check" in row[s] for s in SIDES):
                a, b = (row[s]["check"] for s in SIDES)
                require(a["Hits"] == b["Hits"] and a["Replayed"] + a["SavedSteps"] ==
                        b["Replayed"] + b["SavedSteps"], "inconsistent replay work")
        for kind, reports in proofs.items():
            require(len({r["graph"] for r in reports}) == count and
                    len({r["code"] for r in reports}) == (1 if kind == "contract" else count), "duplicate edits")
        if case == "mixed":
            require(set(proofs) == set(src["MIXED"]) and value["by_kind"] == by_kind(phases), "bad mixed timing")
            for a, b in zip(proofs["call"], proofs["callee"]):
                require(a["machine"] == b["machine"] and a["code"] == b["code"] and a["graph"] != b["graph"],
                        "callee interface change failed to invalidate the caller")
        for side in SIDES:
            lane = value[side]
            require(src["session"]["cpu_account"]({k: v[side] for k, v in phases.items()}, lane["session"]) == lane["cpu_s"]
                    and lane["session"]["status"] == 0 and lane["session"]["peak_mib"] >=
                    max(r[side]["process"]["peak_mib"] for r in phases.values()), "bad process accounting")
        require(summarize(phases) == value["summary"], "recomputed edit summaries differ")
    if "idle" in result:
        budget = runpy.run_path(str(src["ROOT"] / "hol/runbudget.py"))
        budget["check_pauses"](result["idle"], pauses)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("output", type=Path)
    ap.add_argument("--before", type=Path, required=True)
    ap.add_argument("--after", type=Path, required=True)
    ap.add_argument("--before-mode", choices=("disk", "snapshot"), default="disk")
    ap.add_argument("--after-mode", choices=("disk", "snapshot"), default="snapshot")
    for side in SIDES:
        ap.add_argument(f"--{side}-prepare", type=int, choices=(0, 1, 2))
    ap.add_argument("--case", choices=CHANGED, action="append")
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--count", type=int, default=20)
    args, idle = scratch["options"](ap)
    cases = args.case or list(CHANGED)
    require(1 <= args.count <= 512 and 1 <= args.jobs <= 32 and len(set(cases)) == len(cases), "bad arguments")
    tools = {side: getattr(args, side).resolve() for side in SIDES}
    modes = {side: getattr(args, side + "_mode") for side in SIDES}
    preparation = {side: getattr(args, side + "_prepare") for side in SIDES}
    require(all(preparation[s] is None or modes[s] == "snapshot" for s in SIDES), "preparation requires snapshot mode")
    out = args.output.resolve()
    out.mkdir(parents=True)
    result = dict(schema="pel-edit-pairs-1", passed=False, jobs=args.jobs, count=args.count, modes=modes, preparation=preparation, cases={},
                  tools={s: src["identity"](v) for s, v in tools.items()}, drivers=drivers(), cpu=platform.machine(),
                  os=platform.platform(), python=platform.python_version())
    try:
        with scratch["workspace"](out, result, True) as work:
            for i, case in enumerate(cases):
                result["cases"][case] = run_case(work / case, i, case, tools, modes, args.jobs, args.count, idle, preparation)
        require(all(result["tools"][s] == src["identity"](tools[s]) for s in SIDES), "tools changed")
        idle.record(result)
        validate(result | dict(passed=True))
        result["passed"] = True
    finally:
        idle.record(result)
        (out / "result.json").write_text(json.dumps(result, allow_nan=False, separators=(",", ":")) + "\n")


if __name__ == "__main__":
    main()
