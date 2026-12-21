from copy import deepcopy
import hashlib
import json
from pathlib import Path
import runpy
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
dev = runpy.run_path(str(HERE / "devloop.py"))
budget = dev["budgeting"]
features = json.loads((HERE / "features.json").read_bytes())
library = runpy.run_path(str(HERE / "library.py"))


def digest(*keys):
    return hashlib.sha256("/".join(keys).encode()).hexdigest()


def replay(mode="go"):
    go = "14 traces, 71 inferences, 90 bytes"
    py = {"go": "0 traces, 0 inferences, 0 bytes", "all": go, "selected": "1 traces, 2 inferences, 3 bytes"}
    return f"checked: {go} by check.go; {py[mode]} by check.py; unchecked: 0"


def counts(misses, total):
    return budget["counts"]([(key, 0, "proved") for key in misses]
                            + [("cached", 0, "unchanged")] * (total - len(misses)))


def series(spec, manifests, label=None):
    rows = {}
    for name, ref in spec["reference"].items():
        row = rows[name] = dict(status=ref.get("status", int(name == "invalid")), sources=manifests.get(name, {}),
                                **{k: ref[k] for k in budget["COSTS"]})
        row.update(maxrss_mib=row["peak_mib"], group_rss_mib=row["peak_mib"] / 2)
        if "replay" in ref or name.endswith("replay"):
            row["replay"] = replay(ref.get("replay", "selected" if name == "replay" else "go"))
        if name not in spec["body_searches"]:
            continue
        bodies = spec["body_searches"][name]
        changes = bodies["allowed"]
        units = ["xunit_" + b.removeprefix("x86_64/") + "_x64" if b.startswith("x86_64/") else b + "_body"
                 for b in changes]
        units.extend(f"fact_{i}" for i in range(ref["misses"] - len(changes)))
        n = ref["auxiliary_misses"]
        row.update(prover_processes=ref["provers"], bodies=counts(changes, bodies["count"]),
                   proofs=counts(units, max(8, bodies["count"] + len(units))),
                   auxiliary=counts([f"aux_{i}" for i in range(n)], n + 1))
        if row["status"] == 0:
            targets = dict(region="linux-arm64-region", stream="linux-arm64-stream", atomic="arm64-lse-atomic")
            target = "arm64-function" if name == "bootstrap" else targets.get(label, "arm64-function")
            row.update(code={target: digest(name, "code")}, proof_bytes=128,
                       proof_sha256={"main_body": digest(name, "body")})
            if "x86_64_bytes" in ref:
                row["code"]["x86_64-function"] = digest(name, "x86")
                row.update(x86_64_bytes=ref["x86_64_bytes"], x86_64_stack_bytes=ref["x86_64_stack_bytes"])
    trials = [deepcopy(rows) for _ in range(3)]
    for trial, factor in zip(trials, (1, .98, 1.02)):
        for row in trial.values():
            row["wall_s"] *= factor
    return trials


def project(path):
    if path == "standalone":
        return {"pel.toml": digest('target = "function"\nexact = true\n')}
    folder, _, entry = path.partition("/")
    root = ROOT / "examples" / folder
    if not entry:
        return dev["sources"](root)
    if folder in ("owned", "recordlib"):
        text = (root / (entry + ".pel")).read_text().replace(f"fn {entry}(", "fn main(")
        files = {"main.pel": digest(text.strip() + "\n"),
                 "pel.toml": digest('path = "driver"\ntarget = "function"\nx86_64 = true\n')}
        if folder == "recordlib":
            files["storage.peli"] = dev["sha"](root / "storage.peli")
        return files
    files = library["inputs"](root)[2]
    return {k: hashlib.sha256(v).hexdigest() for k, v in library["project_files"](files, entry).items()}


def feature(label):
    spec = features["features"][label]
    with tempfile.TemporaryDirectory() as tmp:
        app = Path(tmp) / "scalar"
        bootstrap = dev["sources"](dev["fixture"](app, "wordlib/width"))
    manifests = {"bootstrap": bootstrap}
    bindings = json.loads((HERE / "fixtures/feature-sources.json").read_bytes())[label]
    for source, cases in bindings.items():
        base = project(source)
        for case in cases:
            for step in case["steps"]:
                manifests[step] = base | case.get("edits", {})
    if manifests.keys() != spec["reference"].keys():
        raise ValueError(f"incomplete feature sources for {label}")
    return dict(schema="pel-feature-1", passed=True, strict=True, quick=False, jobs=features["jobs"], label=label,
                tools={"pel": digest("compiler")}, replay_tools={"check.py": digest("replay")},
                trials=series(spec, manifests, label))


def development():
    spec = json.loads((HERE / "devloop.json").read_bytes())
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        get = ("get.pel", "get.peli")
        folder = dev["fixture"](root / "head", "searchlib/head_sum", (*get, "first.pel"))
        source = (folder / "lead.pel").read_text()
        inputs = {name: dev["sources"](folder) for name in budget["QUICK"]}
        for name, path, modules in (("bootstrap", "wordlib/width", ()),
                                    ("second_consumer", "editlib/replace_byte", (*get, "put.pel")),
                                    ("loop", "searchlib/find_word", get), ("arena", "scratch/fill", ())):
            inputs[name] = dev["sources"](dev["fixture"](root / name, path, modules))
        inputs["whitespace"]["lead.pel"] = digest(source + "\n")
        inputs["edit"]["lead.pel"] = digest(source.replace("return v;", "return v % 256;"))
        inputs["contract"]["lead.pel"] = digest(source.replace("r == s[0]", "r == s[0], r < 256"))
        inputs["invalid"]["lead.pel"] = digest(source.replace("return v;", "return 0;"))
    return dict(schema="pel-devloop-1", strict=True, passed=True, quick=False,
                jobs=spec["jobs"], trials=series(spec, inputs))


def tools():
    spec = json.loads((HERE / "toolbench.json").read_bytes())
    targets = set(spec["targets"])
    compiler = {"pel/bin", "pel/lib"}
    prover = {"pel-prover/bin", "pel-cpu/bin", "pel_prover/lib"}
    edits = dict(cold=targets, warm=set(), compiler=compiler, optimizer=compiler | {"pel_optimizer/lib"},
                 prover=prover, kernel=prover | {"pel_hol/lib"})
    rows, binaries = {}, {}
    for phase, stale in edits.items():
        changed = sorted(k for k in stale if k.endswith("/bin"))
        binaries.update({k: digest(phase, k) for k in changed})
        rows[phase] = dict(status=0, targets={k: k not in stale for k in sorted(targets)},
                           binaries=binaries.copy(), changed=changed, fresh=len(targets - stale),
                           count=len(targets), target_bytes=4096,
                           **{k: spec["reference"][phase][k] for k in budget["COSTS"]})
    return dict(schema="pel-toolbench-2", passed=True, jobs=spec["jobs"], trials={spec["profile"]: [rows]})


def link_costs(preview=False):
    link = runpy.run_path(str(ROOT / "benchmarks/editloop/linkcost.py"))
    lanes, count = link["LANES"], 6
    kits, checks, cases, groups = {}, {}, {}, {}
    warmup = {lane: {} for lane in lanes}
    for lane in lanes:
        tools = {k: digest(k, lane if k == "pel" and not preview else "") for k in dev["TOOLS"]}
        kits[lane] = dict(tools=tools, replay_tools={k: digest(k) for k in ("check.py", "checkall.py", "guard.py")})
        checks[lane] = dict(replay=replay("all"), process=dict(status=0))
        groups["check/" + lane] = [.1]
    for name in link["CASES"]:
        source = {k: hashlib.sha256(v).hexdigest() for k, v in link["inputs"](name).items()}
        bodies = ["main", "get_byte"] if "get_byte.pel" in source else ["main"]
        base = [b + "_body" for b in bodies] + ["program"]
        for lane in lanes:
            native = preview and lane == "after"
            requests = base if native else base + [b + "_draft" for b in bodies]
            pair = warmup[lane][name] = {}
            for step in ("build", "repeat"):
                fresh = step == "build"
                row = pair[step] = dict(status=0, sources=source.copy(), code={"arm64-function": digest(name)},
                                        proof_sha256={k: digest(name, k) for k in base},
                                        sample_interval_s=.005, cpu_s=.2, wall_s=.25, peak_mib=16,
                                        group_rss_mib=12, maxrss_mib=16, auxiliary=counts(["aux"] if fresh else [], 1),
                                        proofs=counts(requests if fresh else [], len(requests)),
                                        bodies=counts(bodies if fresh else [], len(bodies)),
                                        prover_processes=len(requests) + 1 if fresh else 0)
                if fresh:
                    row["link_overlap_s"] = 0 if lane == "after" else .025
                if preview:
                    row["proposals"] = {b: dict(kind="native" if native else "theory", instructions=11) for b in bodies}
            for prefix in ["warm-" + Path(name).name, *(f"{Path(name).name}-{i}" for i in range(count))]:
                groups[prefix + "/" + lane] = [.1]
        rows = [{lane: deepcopy(warmup[lane][name]) for lane in (lanes if i % 2 == 0 else reversed(lanes))}
                for i in range(count)]
        cases[name] = dict(trials=rows, summary=link["summary"](rows))
    return dict(schema="pel-proposal-cost-1" if preview else "pel-link-cost-1", passed=True, count=count,
                interval=.005, idle=dict(limit=1, paused=0, groups=groups), kits=kits, checks=checks,
                warmup=warmup, cases=cases)
