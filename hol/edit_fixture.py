from copy import deepcopy
import hashlib
import json
from pathlib import Path
import runpy


HERE = Path(__file__).resolve().parent
KIT = HERE.parent / "benchmarks/editloop"
REPLAY = "checked: 7 traces, 120 inferences, 480 bytes by check.go; 7 traces, 120 inferences, 480 bytes by check.py; unchecked: 0"


def digest(*parts):
    return hashlib.sha256(json.dumps(parts).encode()).hexdigest()


def tools():
    return {k: digest(k) for k in ("pel", "pel-prover", "pel-check")}


def idle(labels):
    return dict(limit=60, paused=0, groups={k: [.15] for k in labels})


def request(budget, name, label, source):
    hit = label in ("warm", "restore")
    bad = label == "invalid"
    state = "failed" if bad else "unchanged" if hit else "proved"
    stages = ["inputs", "sources", "code", "bodies"] + ([] if bad else ["generated", "checked", "replayed"]) + ["end"]
    counts = budget["account"]["counts"]
    body = [(name + "_body", .01, state)]
    proof = counts([(name + "_" + k, .01, "shared") for k in ("face", "code")] + body)
    profile = dict(seconds=dict.fromkeys(stages, .01), proof=proof, target=deepcopy(proof), body=counts(body),
                   body_status=state, body_s=.04, workers=int(not hit), target_cost_s={}, link_cost_s={},
                   proposals=[dict(name=name, kind="native", instructions=4)])
    row = dict(source=source, profile=profile, process=dict(wall_s=.10, cpu_s=.06, idle_cpu_s=0, samples=5, peak_mib=80))
    if bad:
        return dict(row, stages=["rejected"], rejected="no proof")
    proofs = dict(face=digest(name), code=digest("code", source), body=digest("body", source))
    code = digest("instructions", source)
    local = dict(proofs=proofs, inferences={k: digest(v) for k, v in proofs.items()}, instructions=code)
    checker = dict(OK=True, Name=name, Calls=[], Proof=proofs["body"], Face=proofs["face"], Machine=proofs["code"],
                   Contract="pel_" + name + "_spec", LocalStack=0, Axioms=["eta"], Code=code, Evidence=digest(source),
                   Files=32, Steps=256, Hits=32 if hit else 0 if label == "initial" else 30,
                   Replayed=0 if hit else 256 if label == "initial" else 16, Bytes=16)
    return dict(row, stages=["generated", "checked"], linked=False, calls=[], inputs=digest(name, source),
                local=local, checker=checker, generated_s=.05)


def controls(budget, trial):
    phases = {}
    for key, row in trial["phases"].items():
        proposal, = row["profile"]["proposals"]
        profile = dict(row["profile"], proposals=[dict(proposal, kind="matched")])
        step = phases[key] = dict(source=row["source"], profile=profile, process=dict(row["process"], status=int(key == "invalid")))
        if key != "invalid":
            step["evidence"] = dict(local=row["local"], linked_bytes=16, link=dict(program=digest(row["source"])))
        if key in ("initial", "edit-0", "restore"):
            step.update(replay=dict(status=0), checked=REPLAY)
    full = dict(trial, schema="pel-edit-baseline-1", cache="empty", proposal="compare", replay=True,
                phases=phases, summary=budget["sessions"]["base"]["summary"](phases))
    proofs = phases["restore"]["evidence"]["local"]["proofs"]
    rows = {mode: {k: [dict(cpu_s=.1, wall_s=.2) for _ in range(4)] for k in ("draft", "code", "body")}
            for mode in ("worker", "process")}
    checks = dict(failed="not_in_next_request empty_after_success same_size_same_time same_size_prove missing missing_file".split(),
                  passed="theory same_theory unchanged copy restored after_errors".split())
    worker = dict(schema="pel-resident-prover-1", passed=True, tool=trial["tools"]["pel-prover"],
                  name=trial["target"], profile=True, peak_mib=80, rounds=4, rows=rows, checks=checks,
                  medians=budget["workers"]["summarize"](rows, 4),
                  proofs={k: dict(holproof=v, lib=digest(v)) for k, v in proofs.items()})
    rejected = "syntax name missing_imports cycle relative removed_code missing_body truncated_code corrupt_body missing_face model_same_size_time wrong_contract wrong_installed body_newline".split()
    changed = dict(order=1, changed_code=2, transitive_face=3)
    probes = {k: dict(accepted=False) for k in rejected}
    restored = [k + "_restore" for k in [*rejected[2:], *changed]]
    for key in ["initial", "unchanged", "after_invalid_request", "restored", *changed, *restored]:
        missing = 8 if key == "initial" else changed.get(key, 0)
        probes[key] = dict(accepted=True, files=8, hits=8 - missing, replayed=missing * 10,
                           evidence=digest(key if key in changed else "initial"))
    inv = dict(schema="pel-editor-invalidation-2", passed=True, files=8, checks=probes,
               checker=trial["tools"]["pel-check"], body=proofs["body"])
    return dict(full=full, worker=worker, invalidation=inv, comparison=budget["sessions"]["compare"](trial["phases"], full, trial))


def dependencies():
    def accepted(key):
        return dict(stages=["generated", "checked"], code=digest("code", key), proof=digest("proof", key),
                    inputs=digest(key), face=digest("face"), replayed=0)

    def refused():
        return dict(stages=["rejected"], reason="invalid input")

    graph = {k: refused() for k in ("bad_body", "weaker_contract", "settings", "illegal_name", "bad_unit", "foreign_approval")}
    caller = dict(accepted("caller"), calls=["node_3"])
    graph.update(initial=accepted("initial"), repeat=accepted("initial"), same_size_and_time=accepted("edit"),
                 caller=caller, restore=caller, conditional=dict(caller, inputs=digest("other")),
                 approved=accepted("approved"), approval_restore=accepted("approved"),
                 raced=dict(stages=["generated", "rejected"], reason="changed during independent replay"))
    generic = dict(accepted("generic"), calls=["get__pel_u64"])
    instances = dict(byte=accepted("byte"), word=accepted("word"), generic_call=generic, generic_restore=generic,
                     generic_interface=refused())
    return dict(schema="pel-edit-changes-1", passed=True, graph=dict(rows=graph), instances=dict(rows=instances))


def editcheck(budget):
    raw = (HERE / "edit.json").read_bytes()
    limits = json.loads(raw)
    common = dict(tools=tools(), jobs=limits["jobs"], passed=True, os="test", cpu="test", python="test",
                  harness={p.name: budget["common"]["sha"](p) for p in KIT.glob("*.py")})
    trials = {}
    for key in budget["FIXTURES"]:
        name, files, variants, _, _ = budget["workload"](key, limits["edits"])
        rows = {k: request(budget, name, k, raw) for k, raw in variants.items()}
        cpu = round(.06 * len(rows), 6)
        session = dict(status=0, samples=len(rows) * 5, interval_s=.02, cpu_tick_s=.01, cpu_boundary="request",
                       idle_cpu_s=0, shutdown_cpu_s=0, last_snapshot_cpu_s=cpu, total_cpu_s=cpu,
                       peak_mib=80, total_wall_s=len(rows) * .1)
        trials[key] = dict(common, schema="pel-edit-session-2", fixture=key, target=name, files=files,
                           cache="preexisting" if trials else "empty", kept_proofs=False, compiler=budget["MODE"],
                           phases=rows, summary=budget["sessions"]["summarize"](rows), request_cpu_s=cpu, session=session)
    data = dict(schema="pel-editcheck-1", keep_work=False, edits=limits["edits"], jobs=limits["jobs"],
                scratch=dict(retained_bytes=1, distinct_bytes=2), trials=trials, tools=dict(tools(), **{"pel-verify": digest("verify")}),
                replay_tools={k: budget["common"]["sha"](HERE / k) for k in ("check.py", "checkall.py", "guard.py")},
                changes=dependencies(), **controls(budget, trials["slice"]))
    data = json.loads(json.dumps(data))
    data["budget"] = dict(budget["assess"](data, limits), sha256=hashlib.sha256(raw).hexdigest())
    data["passed"] = data["budget"]["passed"]
    return data


def session(rows):
    cpu = round(sum(row["process"]["cpu_s"] for row in rows), 6)
    return dict(status=0, peak_mib=128, cpu_boundary="request", cpu_tick_s=.01,
                total_cpu_s=cpu, last_snapshot_cpu_s=cpu, idle_cpu_s=0, shutdown_cpu_s=0)


def evidence(replay, nodes, project, target, label, snapshot, mode, shared):
    def add(value, deps):
        key = replay["identity"](value, deps)
        nodes[key] = dict(sha256=value, imports=deps, size=32, steps=10)
        return key

    base = digest(project, target)
    change = label.removeprefix("edit-").removeprefix("value-").split("-")[0]
    key = snapshot if label.startswith("edit-") else base
    code = digest("code", mode, base if change in ("contract", "invariant") else key)
    face = digest("face", snapshot if change == "contract" else base)
    face_id = add(face, [])
    machine = add(digest("machine", code), [])
    result = dict(machine=machine, claims=dict(code=code, contract=digest("contract", base),
                  instructions=digest("instructions", code), size=16, stack=16, calls=[], axioms=["eta"]))
    imports = [face_id, machine]
    if shared:
        result["rules"] = add(digest("rules", base), [face_id])
        imports.append(result["rules"])
        result["reused"] = label.startswith("edit-")
    proof = digest("proof", code, key)
    result["evidence"] = dict(proof=proof, graph=add(proof, imports), machine=nodes[machine]["sha256"],
                              face=face, inferences=digest("trace", proof), files=len(imports) + 1, steps=10 * (len(imports) + 1))
    return result


def lane(saved, index, target, label):
    repeat = label == "warm" or label.startswith("repeat-")
    wall = .005 if repeat else .12
    sample = dict(wall_s=wall, confirmed_s=wall + .001, prepare_s=.001, client_cpu_s=.001, samples=1,
                  peak_mib=120, cpu_s=wall / 2, idle_cpu_s=0)
    row = dict(inputs=saved["inputs"], process=sample)
    if repeat:
        return dict(row, stages=["checked"], reused_from=index)
    restore = label == "restore"
    row.update(proofs=3, hits=3 if restore else 2, searched=[] if restore else [target + "_body"],
               seconds=dict(bodies=.02, code=.01))
    if label == "invalid":
        return dict(row, stages=["rejected"], body="failed")
    proof = saved["evidence"]
    files, steps = proof["files"], proof["steps"]
    fresh = not restore and index > 0
    check = dict(Files=files, Steps=steps, Hits=files if restore else int(fresh), Captured=0,
                 Replayed=0 if restore else steps - 12 if fresh else steps, SavedSteps=2 if fresh else 0,
                 Obligations=3, ObligationHits=int(fresh))
    return dict(row, check=check, stages=["generated", "checked"], generated_s=.05,
                body="shared" if restore else "proved", prechecked=int(fresh),
                claims=saved["claims"], evidence=proof)


def graph(replay, mode="4", recursion=False):
    motion = replay["motion"]
    suite = replay["recursive" if recursion else "ordinary"]
    snap = motion["snap"]
    nodes, projects, costs = {}, {}, {}
    for project in suite["PROJECTS"]:
        files = suite["files_for"](project)
        tree = snap["root"](files)
        cases = projects[project] = {}
        rows = {}
        for index, (target, label, delta) in enumerate(suite["plan"](project, files)):
            tree, _ = snap["request"](tree, target, delta)
            key = target + "/" + label
            saved = cases[key] = dict(inputs=snap["identity"](tree))
            if label in ("initial", "restore") or label.startswith("edit-"):
                saved.update(evidence(replay, nodes, project, target, label, saved["inputs"], mode,
                                      recursion and project in suite["SHARED"]))
            row = rows[key] = lane(saved, index, target, label)
            saved["stages"] = row["stages"]
            if recursion:
                for field in ("claims", "evidence", "prechecked"):
                    row.pop(field, None)
                if label == "invalid":
                    rows[key] = dict(saved, process=row["process"])
        costs[project] = dict(rows=rows, session=session(rows.values()))
    selected, edit = replay["challenge"](projects)
    refused = [projects[selected][edit.split("/")[0] + "/initial"]["evidence"]["graph"]]
    totals = dict(files=len(nodes), steps=len(nodes) * 10, bytes=len(nodes) * 32)
    sha = motion["src"]["sha"]
    graph = dict(schema=suite["SCHEMA"], projects=projects, mode=mode, nodes=nodes, tools=tools(),
                 drivers=motion["drivers"](), python_checker=sha(HERE / "check.py"), replay_driver=sha(replay["HERE"]),
                 replay=dict(go=totals, python=totals),
                 refused=dict(project=selected, edit=edit, checks=dict(go=refused, python=refused)))
    if recursion:
        graph.update(jobs=4, costs=costs, recursion_driver=sha(replay["RECURSION"]),
                     idle=idle(p + "/" + k for p, case in projects.items() for k in case),
                     summary=suite["summarize"](costs, motion))
        graph["binding"] = suite["binding"](graph, motion)
    return json.loads(json.dumps(graph))


def paired(suite, change="pel", modes=None):
    replay = runpy.run_path(str(KIT / "replay_motion.py"))
    graphs = {k: graph(replay, k) for k in modes or ("4",)}
    sides = suite["sides"]
    cases, stages = {}, []
    for index, project in enumerate(suite["projects"]):
        files = suite["structural"]["files_for"](project)
        rows = {}
        for step, (target, label, _) in enumerate(suite["plan"](project, files)):
            key = target + "/" + label
            row = rows[key] = {}
            for side in suite["pairs"]["order"](index, step):
                mode = modes[sides.index(side)] if modes else "4"
                saved = graphs[mode]["projects"][project][key]
                row[side] = lane(saved, step, target, label)
                stages.append(project + "/" + key + "/" + side)
            row["snapshot"] = row["before"]["inputs"]
        sessions = {s: session(row[s] for row in rows.values()) for s in sides}
        cases[project] = dict(inputs=suite["inputs"](project, files), rows=rows, sessions=sessions)
    versions = {s: tools() for s in sides}
    if change:
        versions["before"][change] = digest("baseline", change)
    data = dict(schema=suite["SCHEMA"], passed=True, jobs=4, cases=cases, idle=idle(stages),
                settings=dict(zip(sides, modes)) if modes else suite["SETTINGS"], drivers=suite["drivers"](),
                tools=tools() if modes else versions, scratch=dict(retained_bytes=1, distinct_bytes=2))
    data.update(binding=suite["binding"](data), summary=suite["totals"](cases))
    return json.loads(json.dumps(data))


def reverse(data, suite):
    result = deepcopy(data)
    versions = result["tools"]
    versions["before"], versions["after"] = versions["after"], versions["before"]
    result["binding"] = suite.binding(result)
    return result
