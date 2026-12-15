import argparse
import json
import math
from pathlib import Path
import runpy


HERE = Path(__file__).resolve().parent
base = runpy.run_path(str(HERE / "baseline.py"))
Session = runpy.run_path(str(HERE / "monitor.py"))["Session"]
distribution, fixture = base["distribution"], base["fixture"]
sha, require = base["sha"], base["require"]


def cpu_account(rows, session):
    for row in rows.values():
        for key in ("idle_cpu_s", "cpu_s"):
            value = row["process"][key]
            require(type(value) in (int, float) and math.isfinite(value) and value >= 0, "invalid editor CPU sample")
    request = round(sum(row["process"]["cpu_s"] for row in rows.values()), 6)
    idle = sum(row["process"]["idle_cpu_s"] for row in rows.values())
    total = session["total_cpu_s"]
    tolerance = .000001 * (len(rows) + 1)
    require(session["cpu_boundary"] == "request" and rows["initial"]["process"]["idle_cpu_s"] == 0
            and all(type(session[k]) in (int, float) and math.isfinite(session[k])
                    for k in ("total_cpu_s", "idle_cpu_s", "last_snapshot_cpu_s", "shutdown_cpu_s", "cpu_tick_s"))
            and 0 < session["cpu_tick_s"] <= .05 and 0 <= session["idle_cpu_s"] <= total and total > 0
            and abs(idle - session["idle_cpu_s"]) < tolerance
            and abs(session["last_snapshot_cpu_s"] - request - idle) < tolerance + session["cpu_tick_s"]
            and abs(total - session["last_snapshot_cpu_s"] - session["shutdown_cpu_s"]) < .000002
            and abs(total - request - idle) <= max(.15, .03 * (total - idle)),
            "process and session CPU accounting disagree")
    return request


def check(events, label, name):
    if label == "invalid":
        require(list(events) == ["rejected"] and name + ": no proof" in events["rejected"]["error"],
                "invalid implementation was not rejected in the proof stage")
        return dict(rejected="no proof", stages=list(events))
    require(list(events) == ["generated", "checked"], f"failed to prove or replay {label}: {str(events)[-550:]}")
    pending, done = events["generated"], events["checked"]
    proof = Path(pending["proof"])
    report = done["checker"]
    require(pending["inputs"] == done["inputs"] and pending["calls"] == done["calls"] and
            0 < pending["latency_s"] <= done["latency_s"] and report["OK"] is True and
            report["Name"] == name and report["Proof"] == sha(proof), "proof differs at replay")
    face = proof.with_name(name + "_face.holproof")
    code = proof.with_name(name + "_code.holproof")
    graph, count = fixture["evidence"](proof)
    require(count == report["Files"] and graph == report["Evidence"] and
            sha(face) == report["Face"] and sha(code) == report["Machine"] and
            done["calls"] == report["Calls"] and report["LocalStack"] >= 0 and
            pending["linked"] is done["linked"] is False, "wrong proof dependencies")
    require(report["Files"] > 0 and 0 <= report["Hits"] <= report["Files"] and report["Bytes"] > 0 and
            report["Code"] and report["Contract"] and 0 <= report["Replayed"] <= report["Steps"] and
            report["Steps"] > 0 and set(report["Axioms"]) <= {"eta", "infinity", "select"},
            "incomplete independent replay")
    require(all(not (proof.parent / f).exists() for f in ("program.holproof", "report.json", "report.sha256")),
            "editing generated a full build receipt")
    return dict(stages=list(events), linked=done["linked"], inputs=done["inputs"], generated_s=pending["latency_s"], calls=done["calls"],
                local=fixture["inspect"](proof.parent, name), checker=report)


def compare(rows, before, out):
    require(before["passed"] and before["schema"] == "pel-edit-baseline-1" and
            all(out[k] == before[k] for k in ("files", "fixture", "target", "jobs")),
            "different baseline work or inputs")
    exact = []
    for label, row in rows.items():
        old = before["phases"][label]
        require(old["source"] == row["source"], f"edit sources differ at {label}")
        if label != "invalid":
            previous = old["evidence"]["local"]
            current = row["local"]
            exact.append(previous == current)
            require(previous == current or (previous["inferences"] == current["inferences"] and
                                             previous["instructions"] == current["instructions"]),
                    f"edit differs from full proofs at {label}")
    return dict(same_inferences=True, identical_proofs=all(exact), full=before["summary"])


def summarize(rows):
    edits = [row for label, row in rows.items() if label.startswith("edit-")]
    result = {k: distribution([row["process"][k] for row in edits]) for k in ("wall_s", "cpu_s", "peak_mib")}
    result["generated_s"] = distribution([row["generated_s"] for row in edits])
    result["replay_s"] = distribution([round(row["process"]["wall_s"] - row["generated_s"], 6) for row in edits])
    result["distinct"] = dict(bodies=len({row["checker"]["Proof"] for row in edits}),
                              machine_images=len({row["checker"]["Code"] for row in edits}))
    result["proof"] = dict(hits=sum(r["profile"]["proof"]["hits"] for r in edits),
                           requests=sum(r["profile"]["proof"]["count"] for r in edits))
    result["checker"] = {key: sum(row["checker"][key] for row in edits)
                         for key in ("Files", "Hits", "Steps", "Replayed")}
    result["under_500_ms"] = sum(row["process"]["wall_s"] <= .5 for row in edits)
    return result


def trial(out, work, tools, jobs, cache, count, keep=False, idle=None):
    project = work / "project"
    name, env = base["setup"](out, tools, project, jobs, cache)
    source = project / (name + ".pel")
    original = source.read_bytes()
    profile = work / "session.tsv"
    current = 0
    rows = out["phases"] = {}
    mode = out["compiler"]
    env["PEL_EDIT_PROVER"] = mode["prover"]
    if mode["inputs"] == "full":
        env["PEL_EDIT_INPUTS"] = "full"
    if mode["scope"] == "all":
        env["PEL_EDIT_SCOPE"] = "all"
    if mode["proposal"] != "native":
        env["PEL_PREVIEW"] = mode["proposal"]
    env["PEL_PROFILE"] = str(profile)
    command = (tools / "pel", "edit", project) + (("--keep",) if keep else ())
    private = None
    if idle is not None:
        idle.before(out["fixture"] + "/initial")
    with Session(command, env, work / "editor.log") as editor:
        out["session"] = editor.summary
        updates = fixture["variants"](out["fixture"], original, count)
        for label, raw in [("initial", original), *updates]:
            if idle is not None and label != "initial":
                idle.before(out["fixture"] + "/" + label)
            source.write_bytes(raw)
            events, metrics = editor.request(name)
            row = rows[label] = dict(process=metrics, source=sha(source))
            row.update(check(events, label, name))
            if label != "invalid":
                generated = events["generated"]
                private = Path(generated["proof"]).parent.parent
                require(generated["temporary"] is (not keep) and generated["proof_sha256"] == row["checker"]["Proof"],
                        "edit workspace or proof identity changed")
            require(not (project / "build").exists(), "editing wrote to the project build directory")
            with profile.open("rb") as stream:
                stream.seek(current)
                part = stream.read()
                current = stream.tell()
            path = work / (label + ".tsv")
            path.write_bytes(part)
            require(part.count(b"stage\tstart\t") == 1 and part.count(b"stage\tend\t") == 1,
                    f"incomplete profile at {label}")
            cost = row["profile"] = base["profile"](path, name)
            require(cost["body"]["count"] == 1 and not cost["link_cost_s"], "unexpected nonlocal work")
            if label.startswith("edit-"):
                require(cost["body_status"] == "proved" and row["checker"]["Replayed"] > 0,
                        f"fresh change reused the body at {label}")
            if label in {"warm", "restore"}:
                first = rows["initial"]
                require(row["inputs"] == first["inputs"] and row["local"] == first["local"] and
                        cost["body_status"] in base["account"]["HITS"] and
                        all(row["checker"][k] == first["checker"][k]
                            for k in ("Proof", "Face", "Machine", "Calls", "Evidence", "Code", "Bytes", "Contract", "Steps", "Files", "Axioms", "LocalStack")),
                        f"original proof was not restored at {label}")
            if label == "warm":
                require(row["checker"]["Replayed"] == 0 and row["checker"]["Hits"] == row["checker"]["Files"],
                        "no-change replay missed the cache")
            print(f"{label} produced {row.get('generated_s', 0):.3f} s, response {metrics['wall_s']:.3f} s, "
                  f"CPU {metrics['cpu_s']:.3f} s, peak {metrics['peak_mib']:.1f} MiB, "
                  f"{cost['proof']['hits']}/{cost['proof']['count']} proof hits", flush=True)
    require(private is not None and private.exists() == keep, "wrong workspace lifetime")
    out["kept_proofs"] = keep
    out["request_cpu_s"] = cpu_account(rows, out["session"])
    out["summary"] = summarize(rows)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("work", type=Path)
    ap.add_argument("--keep-work", action="store_true", help="retain generated projects and the local cache")
    ap.add_argument("--bin", type=Path, required=True)
    ap.add_argument("--fixture", default="checker")
    ap.add_argument("--edits", type=int, default=20)
    ap.add_argument("--jobs", type=int, default=2)
    ap.add_argument("--cache", type=Path)
    ap.add_argument("--baseline", type=Path)
    ap.add_argument("--prover", default="worker", choices=("worker", "process"))
    ap.add_argument("--inputs", default="incremental", choices=("incremental", "full"))
    ap.add_argument("--scope", default="local", choices=("local", "all"))
    proposal = ap.add_mutually_exclusive_group()
    proposal.add_argument("--proposal", choices=("native", "compare", "theory", "0"), default="native")
    proposal.add_argument("--full-draft", dest="proposal", action="store_const", const="0")
    scratch = runpy.run_path(str(HERE.parents[1] / "hol/benchwork.py"))
    args, idle = scratch["options"](ap)
    require(1 <= args.edits <= 1024 and 1 <= args.jobs <= 64, "invalid edit count or job count")
    work = args.work.resolve()
    work.mkdir(parents=True)
    out = dict(schema="pel-edit-session-2", fixture=args.fixture, passed=False)
    out["compiler"] = dict(prover=args.prover, scope=args.scope, inputs=args.inputs, proposal=args.proposal)
    try:
        with scratch["workspace"](work, out, not args.keep_work) as temp:
            trial(out, temp, args.bin.resolve(), args.jobs, args.cache.resolve() if args.cache else None, args.edits, args.keep_work, idle)
            if args.baseline:
                out["comparison"] = compare(out["phases"], json.loads(args.baseline.read_bytes()), out)
                out["comparison"]["sha256"] = sha(args.baseline)
            out["passed"] = True
    finally:
        idle.record(out)
        (work / "result.json").write_text(json.dumps(out, indent=2, allow_nan=False) + "\n")


if __name__ == "__main__":
    main()
