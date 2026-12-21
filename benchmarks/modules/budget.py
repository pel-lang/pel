import json
from pathlib import Path
import re
import runpy
import tempfile


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
DRIVER = HERE / "compare.py"
bench = runpy.run_path(str(DRIVER))
loop = bench["loop"]
budget = loop["budgeting"]
sha = loop["sha"]
require = loop["require"]
MEASURED = ("cold", "warm", "unrelated", "restore")
LIMITS = {"wall_s": (1.35, 0.05), "cpu_s": (1.25, 0.03), "peak_mib": (1.2, 16)}


def baseline():
    value = json.loads((HERE / "baseline.json").read_bytes())
    require(value["script"] == sha(DRIVER) and value["inputs"] == budget["scale_signature"](fixtures()),
            "module inputs changed")
    require(value["reference"].keys() == set(MEASURED), "incomplete module budget")
    for phase, costs in value["reference"].items():
        require(costs.keys() == set(budget["COSTS"]), "incomplete module costs")
        for v in costs.values():
            budget["number"](v, phase, 0.000001)
    return value


def fixtures():
    with tempfile.TemporaryDirectory() as temp:
        small = bench["fixture"](Path(temp) / "consumer", True)
        app = bench["fixture"](Path(temp) / "checker", False)
        expected = dict(bootstrap=loop["sources"](small), cold=loop["sources"](app))
        lex = app / "lex.peli"
        lex.write_text(loop["replaced"](lex.read_text(), "c <= 126", "c <= 125"))
        expected.update(unrelated=loop["sources"](app), restore=expected["cold"], warm=expected["cold"])
        return expected


def digest(value):
    return isinstance(value, str) and re.fullmatch("[0-9a-f]{64}", value)


def graph_size(graph, nodes, serial):
    require(graph.keys() == nodes and len(nodes) == 27, "wrong module graph")
    for name, edges in graph.items():
        require(edges == sorted(set(edges)) and set(edges) <= nodes - {name}
                and all(set(graph[child]) <= set(edges) for child in edges), "invalid transitive imports")
    edges = sum(map(len, graph.values()))
    require(edges == 351 if serial else edges <= 231, "excessive proof imports")
    return edges


def inspect(report, serial=False):
    require(report["schema"] == "pel-modules-1" and report["script"] == sha(DRIVER)
            and report["jobs"] == 4 and report["replay"] == "all" and len(report["trials"]) == report["rounds"] == 3
            and report["tools"].keys() == set(loop["TOOLS"]) and all(map(digest, report["tools"].values()))
            and report["replay_tools"].keys() == {"check.py", "checkall.py", "guard.py"}
            and all(map(digest, report["replay_tools"].values())), "incomplete module measurement")
    expected = fixtures()
    nodes = {"vocab_" + Path(n).stem for n in expected["cold"] if n.endswith(".peli")} | {"vocab_digits"}
    graph = report["trials"][0]["graph"]
    first = report["trials"][0]["rows"]["cold"]
    require(first["code"].keys() == {"arm64-function"}
            and digest(first["code"]["arm64-function"]), "wrong project")
    edges = graph_size(graph, nodes, serial)
    for i, trial in enumerate(report["trials"]):
        rows = trial["rows"]
        require(rows.keys() == expected.keys() | ({"replay"} if i == 0 else set()) and trial["graph"] == graph,
                "inconsistent measurements")
        for name, row in rows.items():
            for metric in (*budget["COSTS"], "group_rss_mib"):
                budget["number"](row[metric], metric, 0.000001)
            require(row["status"] == 0, "unsuccessful measurement")
            if name == "replay":
                budget["check_replay"](name, row["replay"], "all")
                continue
            require(row["sources"] == expected[name] and row["code"] == first["code"], "different input or target")
            for key in ("proofs", "bodies", "auxiliary"):
                budget["check_counts"](name, row[key])
            if name == "bootstrap":
                continue
            modules = row["modules"]
            budget["check_counts"](name, modules)
            proofs = row["proof_sha256"]
            require(modules["count"] == len(nodes) and row["proofs"]["count"] == 36
                    and row["bodies"]["count"] == 2 and row["auxiliary"]["count"] == 2
                    and nodes <= proofs.keys() == first["proof_sha256"].keys() and len(proofs) == 38
                    and all(map(digest, proofs.values())), "missing module results")
            delta = {k for k, v in proofs.items() if v != first["proof_sha256"][k]}
            require(delta == ({"vocab_lex"} if name == "unrelated" else set()), "wrong invalidation")
            if name == "cold":
                reused = set() if serial else {"vocab_digits", "vocab_lex"}
                require(modules["searched"] == sorted(nodes - reused)
                        and row["proofs"]["hits"] == len(reused), "incorrect cross-project reuse")
            else:
                require(row["proofs"]["searched"] == modules["searched"] == sorted(delta)
                        and not row["bodies"]["searched"]
                        and set(row["auxiliary"]["searched"]) <= ({"header_facts", "main_facts"} if delta else set()),
                        "searched an unchanged proof")
        rebound = rows["unrelated"]["rebindings"]
        require(not rebound["changed"] and len(set(rebound["kept"])) == len(rebound["kept"])
                and (len(rebound["kept"]) == 35 if serial else len(rebound["kept"]) <= 9),
                "excessive dependency checks")
    return edges


def assess(report):
    spec = baseline()
    edges = inspect(report)
    graph = report["trials"][0]["graph"]
    reference = graph_size(spec["graph"], graph.keys(), False)
    require(graph == spec["graph"] or edges < reference,
            "unexpected module graph change")
    overview, failures = {}, []
    for phase in MEASURED:
        after = [t["rows"][phase] for t in report["trials"]]
        medians = spec["reference"][phase]
        overview[phase] = budget["assess_costs"](phase, after, medians, LIMITS, failures)
        overview[phase]["module_hits"] = [r["modules"]["hits"] for r in after]
    require(not failures, "module performance regression " + ", ".join(failures))
    return dict(edges=edges, measurements=overview, replay=report["trials"][0]["rows"]["replay"]["replay"])
