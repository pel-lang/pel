import argparse
from contextlib import ExitStack
from hashlib import sha256
import json
from pathlib import Path
import re
import runpy
import subprocess
import sys


HERE = Path(__file__).resolve()
motion = runpy.run_path(str(HERE.with_name("motion.py")))
require = motion["require"]
SCHEMA = "pel-edit-register-proofs-1"
RECURSION = HERE.with_name("recursion.py")
recursive = runpy.run_path(str(RECURSION))
ordinary = dict(SCHEMA=SCHEMA, PROJECTS=motion["projects"], files_for=motion["structural"]["files_for"], plan=motion["plan"])


def identity(content, deps):
    return sha256(b"pel-edit-deps-1" + (content + "".join(deps)).encode()).hexdigest()


class Responses:
    def __init__(self, session):
        self.session = session

    def request(self, *args, **kwargs):
        self.last, elapsed = self.session.request(*args, **kwargs)
        return self.last, elapsed


class Graph:
    def __init__(self, root):
        self.root = root
        self.nodes = {}

    def capture(self, path, target, evidence):
        current = {}

        def visit(proof):
            if proof in current:
                require(current[proof], "cycle in proof imports")
                return current[proof]
            current[proof] = None
            uses = proof.with_suffix(".uses")
            require(uses.is_file() or proof.name == "base.holproof", "missing imports")
            deps = [visit(Path(p).with_suffix(".holproof")) for p in uses.read_text().splitlines()] if uses.is_file() else []
            raw = proof.read_bytes()
            content = sha256(raw).hexdigest()
            key = identity(content, deps)
            if key not in self.nodes:
                (self.root / (key + ".holproof")).write_bytes(raw)
                self.nodes[key] = dict(sha256=content, size=len(raw), imports=deps)
            current[proof] = key
            return key

        key = visit(path)
        self.current = current
        machine = current[path.with_name(target + "_code.holproof")]
        require(key == evidence["graph"] and len(current) == evidence["files"] and
                self.nodes[key]["sha256"] == evidence["proof"] and self.nodes[machine]["sha256"] == evidence["machine"],
                "captured a different proof or machine dependency")
        return machine

    def listing(self, roots, replace=None):
        table = {}

        def visit(key):
            if replace:
                key = replace.get(key, key)
            if key in table:
                return key
            children = [visit(item) for item in self.nodes[key]["imports"]]
            table[key] = children
            return key

        for item in roots:
            visit(item)
        target = self.root / "graphs.list"
        target.write_text("".join(json.dumps([v + ".holproof" for v in [k, *deps]]) + "\n" for k, deps in table.items()))
        return target, table


def sample(work, tools, jobs, project, mode, graph, suite, costs, idle):
    files = suite["files_for"](project)
    rows, initial, readings = {}, {}, {}
    with ExitStack() as stack:
        editor = motion["Editor"](stack, work / project, tools, files, jobs, mode, work / "cache")
        responses = editor.session = Responses(editor.session)
        for step, (target, label, changes) in enumerate(suite["plan"](project, files), 1):
            key = target + "/" + label
            if idle is not None:
                idle.before(project + "/" + key)
            if suite is recursive and label == "invalid":
                row = suite["reject"](editor, target, changes, motion)
            else:
                row = editor.step(target, label, changes, step)
            saved = rows[key] = dict(inputs=row["inputs"], stages=list(responses.last))
            if suite is recursive:
                readings[key] = {k: v for k, v in row.items() if k not in ("claims", "evidence")}
            if "generated" not in responses.last:
                continue
            info = row["evidence"]
            path = Path(responses.last["generated"]["proof"])
            machine = graph.capture(path, target, info)
            saved.update(machine=machine, evidence=info, claims=row["claims"])
            if suite is recursive and project in suite["SHARED"]:
                reused = suite["capture"](path, target, graph, row, saved, require)
                if label.startswith("edit-"):
                    saved["reused"] = reused
            if label == "initial":
                initial[target] = saved
            if label == "restore":
                require(initial[target]["evidence"] == info, "restoration changed the proof")
    if suite is recursive:
        costs[project] = dict(rows=readings, session=responses.session.summary)
    return rows


def replay(root, command, listing, nodes):
    run = subprocess.run([*command, "--graph", listing], cwd=root, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, text=True)
    text = run.stdout
    require(run.returncode == 0, "graph rejected " + str([s[:300] for s in text.splitlines() if s.startswith("rejected:")][:2]))
    accepted = {}
    for match in re.finditer(r"^file ([a-f0-9]{64})\.holproof: (\d+) steps, .*?, (\d+) bytes, .*?, sha256 ([a-f0-9]{64})$", text, re.M):
        key, steps, size, digest = match.groups()
        require(key not in accepted and digest == nodes[key]["sha256"] and int(size) == nodes[key]["size"],
                "checker read different proof content")
        accepted[key] = int(steps)
    require(accepted.keys() == nodes.keys(), f"missing graph verdicts {len(accepted)}/{len(nodes)}")
    stats = dict(files=len(nodes), steps=sum(accepted.values()), bytes=sum(n["size"] for n in nodes.values()))
    summary = "ok: {files} files, {steps} inference steps, {bytes} bytes".format(**stats)
    require(summary in text.splitlines() and "axioms: eta, infinity, select" in text.splitlines(), "wrong totals or axioms")
    return stats, accepted


def challenge(rows):
    choices = []
    for project, cases in rows.items():
        for key, row in cases.items():
            name, label = key.split("/")
            if not label.startswith("edit-"):
                continue
            base = cases[name + "/initial"]
            if base["claims"]["code"] != row["claims"]["code"]:
                choices.append((base["claims"]["size"], project, key))
    require(choices, "no machine code changes")
    _, project, key = max(choices)
    return project, key


def exercise(work, tools, selected, mode, jobs, suite=ordinary, idle=None):
    root = work / "proofs"
    root.mkdir()
    graph = Graph(root)
    rows, costs = {}, {}
    for project in selected:
        rows[project] = sample(work, tools, jobs, project, mode, graph, suite, costs, idle)
        print(project, len(rows[project]), len(graph.nodes), flush=True)
    commands = dict(go=(tools / "pel-check",), python=(sys.executable, "-IB", tools.parent / "share/pel/hol/check.py"))
    listing, table = graph.listing(graph.nodes)
    require(table.keys() == graph.nodes.keys(), "partial archive")
    passes = {}
    expected = None
    for name, command in commands.items():
        totals, steps = replay(root, command, listing, graph.nodes)
        require(expected is None or steps == expected, "different inference counts")
        expected = steps
        passes[name] = totals
        print(name, totals, flush=True)
    project, edit = challenge(rows)
    target = edit.split("/")[0]
    base = rows[project][target + "/initial"]
    altered = rows[project][edit]
    old = base["machine"]
    new = altered["machine"]
    listing, table = graph.listing([base["evidence"]["graph"]], {old: new})
    require(old not in table and new in table, "wrong code substitution")
    refused = {}
    for name, command in commands.items():
        result = subprocess.run([*command, "--graph", listing], cwd=root, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, text=True)
        ids = sorted(re.findall(r"^rejected: ([a-f0-9]{64})\.holproof:", result.stdout, re.M))
        require(result.returncode != 0 and ids and all(k in table and k != new for k in ids)
                and f"file {new}.holproof:" in result.stdout, f"{name} did not reject proof of the other machine code")
        refused[name] = ids
    nodes = {key: node | dict(steps=expected[key]) for key, node in graph.nodes.items()}
    result = dict(projects=rows, nodes=nodes, replay=passes, refused=dict(project=project, edit=edit, checks=refused))
    if suite is recursive:
        result.update(jobs=jobs, costs=costs, summary=recursive["summarize"](costs, motion))
    return result


def validate(data, timing=None, *, recursion=False):
    suite = recursive if recursion else ordinary
    if recursion:
        require(timing is None and data["recursion_driver"] == motion["src"]["sha"](RECURSION), "wrong recursion driver")
    valid = motion["pairs"]["fingerprint"]
    items = data["projects"]
    require(data["schema"] == suite["SCHEMA"] and data["mode"] in motion["MODES"]
            and data["drivers"] == motion["drivers"]() and data["replay_driver"] == motion["src"]["sha"](HERE)
            and valid(data["python_checker"]) and data["tools"].keys() == {"pel", "pel-prover", "pel-check"}
            and all(valid(v) for v in data["tools"].values()) and items and items.keys() <= set(suite["PROJECTS"]),
            "unknown driver, mode or tool")
    if timing is not None:
        require(data["tools"] == timing["tools"] and list(items) == list(timing["cases"]) and
                data["mode"] in timing["settings"].values(), "measured other tools, projects or register assignments")
        side = next(k for k, mode in timing["settings"].items() if mode == data["mode"])
    nodes = data["nodes"]
    for key, node in nodes.items():
        require(node.keys() == {"sha256", "size", "imports", "steps"} and valid(node["sha256"])
                and type(node["size"]) is int and node["size"] > 0 and type(node["steps"]) is int and node["steps"] >= 0
                and type(node["imports"]) is list and set(node["imports"]) <= nodes.keys()
                and key == identity(node["sha256"], node["imports"]), "proof content or ordered dependency mismatch")

    def closure(key, found, path):
        require(key in nodes and key not in path, "missing or cyclic proof")
        if key not in found:
            for dependency in nodes[key]["imports"]:
                closure(dependency, found, path | {key})
            found.add(key)

    covered = set()
    for project, cases in items.items():
        files = suite["files_for"](project)
        tree = motion["snap"]["root"](files)
        plans = list(suite["plan"](project, files))
        require(list(cases) == [t + "/" + label for t, label, _ in plans], "wrong edit order or target")
        for target, label, delta in plans:
            key = target + "/" + label
            row = cases[key]
            tree, _ = motion["snap"]["request"](tree, target, delta)
            stages = (["rejected"] if label == "invalid" else ["checked"]
                      if label == "warm" or label.startswith("repeat-") else ["generated", "checked"])
            require(row["inputs"] == motion["snap"]["identity"](tree) and row["stages"] == stages,
                    "response belongs to a different snapshot")
            if "generated" not in stages:
                require(row.keys() == {"inputs", "stages"}, "rejection or repeat supplied a new proof")
                continue
            proof = row["evidence"]
            found = set()
            closure(proof["graph"], found, set())
            covered.update(found)
            require(row["machine"] in found and nodes[row["machine"]]["sha256"] == proof["machine"]
                    and nodes[proof["graph"]]["sha256"] == proof["proof"]
                    and any(nodes[k]["sha256"] == proof["face"] for k in found)
                    and proof["files"] == len(found) and proof["steps"] == sum(nodes[k]["steps"] for k in found),
                    "mismatched machine, contract or proof")
            if label == "restore":
                require(row == cases[target + "/initial"], "failed to restore original evidence")
            if timing is not None:
                measured = timing["cases"][project]["rows"][key][side]
                require(all(row[k] == measured[k] for k in ("inputs", "claims", "evidence")),
                        "timing and independent replay used different programs or proofs")
        if recursion:
            suite["validate"](project, cases, nodes, closure, motion)
    expected = dict(files=len(nodes), steps=sum(n["steps"] for n in nodes.values()), bytes=sum(n["size"] for n in nodes.values()))
    require(covered == nodes.keys() and data["replay"] == dict(go=expected, python=expected), "incomplete dual replay")
    if recursion:
        suite["check_costs"](data, motion)
    project, key = challenge(items)
    old = items[project][key.split("/")[0] + "/initial"]
    altered = items[project][key]
    refused = [old["evidence"]["graph"]]
    require(old["machine"] != altered["machine"] and motion["equivalent"](old["claims"], altered["claims"])
            and data["refused"] == dict(project=project, edit=key, checks=dict(go=refused, python=refused)),
            "the old body was not rejected against the changed code")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("--bin", required=True, type=Path)
    parser.add_argument("--mode", choices=motion["MODES"], default="4")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--recursive", action="store_true")
    parser.add_argument("--project", choices=sorted(set(motion["projects"]) | set(recursive["PROJECTS"])), action="append")
    args, idle = motion["scratch"]["options"](parser)
    tools, out = args.bin.resolve(), args.output.resolve()
    suite = recursive if args.recursive else ordinary
    selected = args.project or list(suite["PROJECTS"])
    require(set(selected) <= set(suite["PROJECTS"]), "project unavailable in this suite")
    if args.recursive:
        require("checker" in selected, "recursive replay needs a code substitution")
    require(1 <= args.jobs <= 32 and len(set(selected)) == len(selected), "invalid selection")
    out.mkdir(parents=True)
    data = dict(schema=suite["SCHEMA"], mode=args.mode, drivers=motion["drivers"](), tools=motion["src"]["identity"](tools),
                python_checker=motion["src"]["sha"](tools.parent / "share/pel/hol/check.py"), replay_driver=motion["src"]["sha"](HERE))
    if args.recursive:
        data["recursion_driver"] = motion["src"]["sha"](RECURSION)
    with motion["scratch"]["workspace"](out, data, True) as work:
        data.update(exercise(work, tools, selected, args.mode, args.jobs, suite, idle))
    idle.record(data)
    if args.recursive:
        data["binding"] = recursive["binding"](data, motion)
    require(data["tools"] == motion["src"]["identity"](tools), "toolchain changed")
    validate(data, recursion=args.recursive)
    (out / "result.json").write_text(json.dumps(data, separators=(",", ":"), allow_nan=False) + "\n")
    print("rejected", data["refused"], flush=True)


if __name__ == "__main__":
    main()
