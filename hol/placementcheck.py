import json
from pathlib import Path
import runpy


ROOT = Path(__file__).resolve().parents[1]
LIB = runpy.run_path(str(ROOT / "hol/library.py"))
H = runpy.run_path(str(ROOT / "hol/heapcheck.py"))
require = H["require"]
sha = H["FW"]["sha"]
PROJECTS = {"heap": "blockheap", "gvec": "growing", "utext": "textlib", "collections": "collections"}
SUITES = {key: runpy.run_path(str(ROOT / "hol" / (key + "check.py"))) for key in PROJECTS}
CHOICE = dict(name="placement", version="1.0.0", path="../lastfit")
REPLACED = {"scan.peli", "find_run.pel"}
EDITS = {
    "backwards": ("locate", "find_run.pel", "end = at;", "end = i;", "find_run"),
    "lemma": ("locate", "scan.peli", "    ensures p == q\n{\n    if p != 0", "    ensures p < q\n{\n    if p != 0", "unique_search"),
}


def selection(folder):
    spec, files, _ = LIB["manifest"](folder, True)
    return dict(spec, providers=[CHOICE]), files


def inputs(root, name, project):
    folder = root / "examples" / project
    _, before, base = LIB["collect"](folder)
    _, after, graph = LIB["collect"](folder, selection(folder))
    require(after.keys() == before.keys() and {k for k in before if before[k] != after[k]} == REPLACED
            and before["find_run.pel"].split(b"{", 1)[0] == after["find_run.pel"].split(b"{", 1)[0],
            "provider changed the consumer or search interface")
    affected = {k for k in base if depends(base, k, "placement")}
    require(base.keys() == graph.keys() and affected == {k for k in graph if base[k] != graph[k]}
            and all(base[k]["files"] == graph[k]["files"] and base[k]["sha256"] != graph[k]["sha256"]
                    for k in affected - {"placement"}), "untracked provider substitution")
    files = {k: LIB["digest"](v) for k, v in after.items()}
    clients = {ext: sha(root / "hol/clients" / (name + "." + ext)) for ext in ("c", "rs")}
    return dict(graph=graph, sources=files, clients=clients)


def depends(graph, name, target):
    return name == target or any(depends(graph, k, target) for k in graph[name]["dependencies"])


def placement(s):
    for folder in sorted({k for suite in SUITES.values() for k in suite["PACKAGES"]} | {"lastfit"}):
        s.example(folder)
    results = {}
    env = dict(H["FW"]["SETTINGS"], PEL_FACTS="auto", PEL_CACHE=str(s.work / "placement-cache"), PEL_JOBS="1")
    for name, project in PROJECTS.items():
        tag = "lastfit-" + name
        source = s.example(project, tag + "-source")
        spec, _ = selection(source)
        (source / "pel.lib.json").write_bytes(LIB["json_bytes"](spec))
        policy = s.share / "hol/clients" / (tag + ".policy")
        app, kit, _, built = s.component(project, name, tag=tag, policy=policy, source=source, env=env)
        selected = inputs(s.share, name, project)
        require(built["dependencies"] == selected["graph"], "wrong package choice")
        data, roots, _, _ = record_project(s, app, kit, policy, built, name, tag, whole=True, slices=True, approval=tag,
                                          flags=("-DPEL_HIGH=1",), rust_flags=("--cfg", "pel_high"))
        results[name] = dict(verified=data, **selected)
        s.run(s.verifier, "--library", kit, "--policy", s.share / "hol/clients" / (name + ".policy"), "--json",
              env={"PATH": "/no-tools"}, reject="contract differs from policy", name=tag + " reject order")
        if name == "heap":
            H["reject_source"](s, roots, EDITS, env, "heap")
    return results


def compare_policies(root, name, suite):
    def exports(tag):
        return json.loads((root / "hol/clients" / (tag + ".policy")).read_bytes())["exports"]

    before = exports(name)
    after = exports("lastfit-" + name)
    require(before.keys() == after.keys() == suite["SPECS"].keys(), "provider changed exported symbols")
    affected = set()
    for symbol, old in before.items():
        new = after[symbol]
        changes = {k for k in old.keys() | new.keys() if old.get(k) != new.get(k)}
        if "find_run" in suite["CALLS"][symbol]:
            require(changes == {"contract_sha256", "definitions_sha256", "review"}, "unbound search policy " + symbol)
            affected.add(symbol)
        else:
            require(not changes, "unrelated contract changed " + symbol)
    return affected


def release_placement(root, system, logs):
    data = system["placement"]
    require(data.keys() == PROJECTS.keys() | {"elapsed_seconds"} and data["elapsed_seconds"] > 0, "wrong placement coverage")
    commands = [c for c in system["commands"] if c["phase"] == "placement"]
    rejects = [("heap reject " + key, H["denial"](key, edit[-1])) for key, edit in EDITS.items()]
    passed, summary, common = [], {}, {}
    for name, project in PROJECTS.items():
        tag = "lastfit-" + name
        suite = SUITES[name]
        selected = inputs(root, name, project)
        require(all(data[name][k] == v for k, v in selected.items()), "different provider inputs " + name)
        lib = data[name]["verified"]
        units, proof = H["FW"]["clients"](root, system, logs, "placement", tag, lib, name, project, tag, suite["SPECS"])
        changed = compare_policies(root, name, suite)
        shared = {}
        for symbol, unit in units.items():
            bodies = {k + "_body" for k in suite["CALLS"][symbol]}
            require(set(unit["bodies"]) == {"main_body", *bodies}, "incomplete helpers for " + symbol)
            for key in [*("vocab_" + k for k in suite["VOCAB"]), *sorted(bodies)]:
                digest = unit["proofs"][key]
                require(digest == shared.setdefault(key, digest), "unshared provider proof " + key)
                if key in ("vocab_" + k for k in H["VOCAB"]):
                    require(digest == common.setdefault(key, digest), "provider differs across containers " + key)
        summary[name] = dict(exports=len(units), changed=sorted(changed), search=shared["find_run_body"],
                             evidence=proof, independent=lib["independent"],
                             code_bytes=sum(unit["image"][0] for unit in units.values()))
        passed.extend(["build " + tag, "replay " + tag + " functions"])
        rejects.append((tag + " reject order", "contract differs from policy"))
    require(all(sum(c["name"] == k and c["status"] == 0 for c in commands) == 1 for k in passed)
            and all(c["status"] == int("rejection" in c) for c in commands)
            and sorted((c["name"], c["rejection"]) for c in commands if "rejection" in c) == sorted(rejects),
            "missing placement checks")
    require(common.keys() == {"vocab_" + k for k in H["VOCAB"]}, "incomplete common allocation proofs")
    return dict(consumers=summary, rejections=len(rejects), shared=common)
