from pathlib import Path
import re
import runpy


SCHEMA = "pel-edit-recursion-1"
PROJECTS = ("depth", "pingpong", "round", "walk", "heap_list", "hilbert", "json", "checker")
SHARED = ("heap_list", "hilbert", "json", "checker")
BROKEN = ("depth", "pingpong", "round")
EDITS = {
    "chk_bound": (b"return 0;", b"return 1;"),
    "tm_tvs": (b"return 0;", b"return 1;"),
    "tm_occ": (b"if fuel == 0 {", b"if fuel < 1 {"),
}


def files_for(project):
    if project not in PROJECTS:
        raise ValueError("unknown project")
    root = Path(__file__).resolve().parents[2] / "examples" / project
    return {p.name: p.read_bytes() for p in sorted(root.iterdir()) if p.name == "pel.toml" or p.suffix in (".pel", ".peli")}


def plan(project, files):
    for path, raw in files.items():
        if not path.endswith(".pel") or not re.search(rb"^    decreases ", raw, re.M):
            continue
        target = path[:-4]
        yield target, "initial", {}
        yield target, "warm", {}
        if project == "checker" and target in EDITS:
            old, new = EDITS[target]
            yield target, "edit-body", {path: raw.replace(old, new, 1)}
            yield target, "repeat-body", {}
        elif project in BROKEN:
            old = b"return s + 1;"
            yield target, "invalid", {path: raw.replace(old, b"return s;", 1)}
        else:
            continue
        if old not in raw:
            raise ValueError("missing recursive return")
        yield target, "restore", {path: raw}


def reject(editor, target, changes, motion):
    snap, require = motion["snap"], motion["require"]

    def prepare():
        editor.tree, request = snap["request"](editor.tree, target, changes)
        return request

    def confirm(events):
        require(list(events) == ["rejected"], "accepted an invalid recursive return")
        result = events["rejected"]
        require(result["snapshot"] == snap["SCHEMA"] and result["applied"] is True
                and result["linked"] is False and result["inputs"] == snap["identity"](editor.tree)
                and f"the ensures of {target} at this return" in result["error"]
                and not (editor.path / "build").exists(), "unexpected recursive proof failure")

    events, process = editor.session.request(target, prepare=prepare, confirm=confirm)
    result = events["rejected"]
    editor.prior = None
    editor.pos = editor.profile.stat().st_size
    return dict(inputs=result["inputs"], process=process, stages=["rejected"])


def capture(path, target, graph, row, saved, require):
    rule = graph.current[path.with_name(target + "_rules.holproof")]
    require(rule in graph.nodes[saved["evidence"]["graph"]]["imports"]
            and all(Path(p).name != target + "_loading.lib"
                    for p in path.with_name(target + "_rules.uses").read_text().splitlines()),
            "unexpected split rule dependencies")
    saved["rules"] = rule
    return row["body"] == "proved" and target + "_rules" not in row["searched"]


def validate(project, cases, nodes, closure, motion):
    require = motion["require"]
    for key, row in cases.items():
        target, label = key.split("/")
        if "evidence" not in row:
            continue
        proof, initial = row["evidence"], cases[target + "/initial"]
        require(motion["equivalent"](initial["claims"], row["claims"]), "different obligations for recursive edit")
        if project not in SHARED:
            require("rules" not in row, "extra call rules")
            continue
        rule = row["rules"]
        deps = set()
        closure(rule, deps, set())
        imports = nodes[proof["graph"]]["imports"]
        require(rule == initial["rules"] and imports[-1:] == [rule] and imports.count(rule) == 1
                and imports.count(row["machine"]) == 1 and rule != row["machine"]
                and nodes[rule]["imports"] == [k for k in imports if k not in (rule, row["machine"])]
                and row["machine"] not in deps and initial["machine"] not in deps and nodes[rule]["steps"] > 0,
                "missing or machine-dependent recursive call rules")
        if label.startswith("edit-"):
            require(row["machine"] != initial["machine"] and row["claims"]["code"] != initial["claims"]["code"]
                    and proof["graph"] != initial["evidence"]["graph"] and row["reused"] is True,
                    "missing recursive proof reuse or code change")


def summarize(costs, motion):
    result = {}
    for group, labels in [("initial", ("initial",)), ("edit", ("edit-body",)), ("same", ("warm", "repeat-body")),
                          ("restore", ("restore",)), ("invalid", ("invalid",))]:
        rows = [r for case in costs.values() for k, r in case["rows"].items() if k.split("/")[1] in labels]
        if not rows:
            continue
        info = result[group] = dict(count=len(rows))
        info.update({k: motion["pairs"]["distribution"]([r["process"][k] for r in rows])
                     for k in ("confirmed_s", "cpu_s", "peak_mib")})
        info["total_wall_s"] = round(sum(r["process"]["wall_s"] for r in rows), 6)
        info["total_cpu_s"] = round(sum(r["process"]["cpu_s"] for r in rows), 6)
        if "proofs" in rows[0]:
            info.update({k: sum(r[k] for r in rows) for k in ("proofs", "hits")})
            info["bodies_s"] = round(sum(r["seconds"].get("bodies", 0) for r in rows), 6)
            info["checks"] = {k: sum(r["check"][k] for r in rows) for k in motion["pairs"]["WORK"]}
    return result


def binding(data, motion):
    return motion["pairs"]["digest"]({k: data[k] for k in (
        "mode", "tools", "drivers", "recursion_driver", "replay_driver", "python_checker", "projects", "jobs", "costs")})


def check_costs(data, motion):
    require, costs = motion["require"], data["costs"]
    require(type(data["jobs"]) is int and 1 <= data["jobs"] <= 32 and list(data["projects"]) == list(costs),
            "wrong number of jobs or measurements")
    stages = []
    for project, cases in data["projects"].items():
        record = costs[project]
        rows = record["rows"]
        require(list(cases) == list(rows), "missing measurements")
        for index, (key, lane) in enumerate(rows.items()):
            evidence = cases[key]
            target, label = key.split("/")
            stages.append(project + "/" + key)
            require(lane["stages"] == evidence["stages"] and lane["inputs"] == evidence["inputs"],
                    "different measured inputs or status")
            if label == "invalid":
                require(lane.keys() == {"inputs", "process", "stages"} and lane["process"]["wall_s"] > 0,
                        "unexpected work on invalid request")
                continue
            stage = "prime-" + target if label == "initial" and index else label
            motion["pairs"]["validate_lane"](dict(snapshot=evidence["inputs"], request=lane,
                                                  evidence=evidence.get("evidence")), stage, index, target, "request", True)
            if label == "edit-body":
                require(target + "_rules" not in lane["searched"] and lane["hits"] > 0, "call rules were searched again")
        by_index = {str(i) if i else "initial": row for i, row in enumerate(rows.values())}
        motion["caller"]["session"]["cpu_account"](by_index, record["session"])
        require(record["session"]["status"] == 0 and
                record["session"]["peak_mib"] >= max(r["process"]["peak_mib"] for r in rows.values()), "bad editor peak or status")
    require(data["summary"] == summarize(costs, motion) and data["binding"] == binding(data, motion), "changed measurements")
    if "idle" in data:
        runpy.run_path(str(motion["src"]["ROOT"] / "hol/runbudget.py"))["check_pauses"](data["idle"], stages)
