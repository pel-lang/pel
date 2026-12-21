import json
from pathlib import Path
import re
import runpy


ROOT = Path(__file__).resolve().parents[1]
FW = runpy.run_path(str(ROOT / "hol/forwardcheck.py"))
require, sha, folders, inventory = (FW[k] for k in ("require", "sha", "folders", "inventory"))
SPECS = {
    "views_extract": (["&[u8]", "usize", "usize"], "", 0),
    "views_length": (["&[u8]", "usize", "usize"], "", 0),
    "views_limit": (["&[u8]", "&[u8]"], "", 0),
    "views_patch": (["&mut [u8]", "usize", "usize", "usize"], "s", 0),
    "views_put16": (["&mut [u8]", "usize", "usize"], "s", 0),
    "views_replace": (["&mut [u64]", "usize", "usize"], "s", 0),
}
DEPENDENTS = {"views_extract", "views_length", "views_patch"}
SHORTER = {"views_extract", "views_length"}
RULES = {
    "length": ("parts.peli", "p.len() == n", "p.len() == n + 1", "this assert"),
    "source": ("parts.peli", "s[0..other.len()]", "other[0..other.len()]", "return lifetime must identify the source"),
    "address": ("parts.peli", "s[at..s.len()]", "s[0..s.len()]", "this assert"),
    "bound": ("extract.pel", "at + count <= s.len()", "count <= s.len()", "this assert"),
    "overlap": ("put16.pel", "let high = target(s, at + 1, 1);", "let high = target(s, at, 1);", "this assert"),
    "live": ("patch.pel", "let before = preview[0];", "block[0] = block[0]; let before = preview[0];", "this assert"),
    "unused": ("length.pel", "return block.len();", "let dead = prefix(block, count + 1); return block.len();", "this assert"),
    "strict": ("parts.peli", "requires n <= s.len()", "requires n < s.len()", "this assert"),
}
MODES = ("auto", "warm", "weaker", "restored", "plain")


def changes(app, edit, run):
    file, old, new, reason = edit
    path = app.parent / 'borrows' / file if file == 'parts.peli' else app / file
    source = path.read_text()
    require(source.count(old) == 1, "ambiguous view edit " + file)
    path.write_text(source.replace(old, new))
    try:
        return run(reason)
    finally:
        path.write_text(source)


def views(s):
    source = s.example("borrows")
    env = dict(FW["SETTINGS"], PEL_FACTS="memory", PEL_CACHE=str(s.work / "view-cache"), PEL_JOBS="1")
    policy = s.share / "hol/clients/views.policy"
    app, _, _, built = s.component("views", "views", policy=policy, tag="view", env=env)
    roots = folders(app, "views")
    initial = inventory(roots, False)
    require({k: x["code"] for k, x in initial.items()} == built["code"], "unbound view control")
    image = s.work / "view.arm64"
    image.write_bytes((roots["views_length"] / "program.bin").read_bytes())
    info, steps = {}, []

    def build(step, reject=None):
        kit = s.work / ("view-" + step + ".kit")
        config = dict(env, PEL_FACTS="memory" if step == "plain" else "auto")
        result = s.run(s.pel, "build", "--lib", app, "--policy", policy, "-o", kit, "--jobs", "1", "--json",
                       env=config, reject=reject, name=("view reject " if reject else "view ") + step)
        if reject:
            require(not kit.exists(), "failed borrow emitted a kit")
            return
        out = json.loads(result)
        observed = inventory(folders(app, "views"), False)
        require(out["verified"] and out["policy_sha256"] == sha(policy)
                and {k: x["code"] for k, x in observed.items()} == out["body_sha256"], "view changed approval")
        steps.append(dict(step=step, work=out["proof_work"], inventory=observed))
        return kit, out

    kit, result = build("auto")
    info, roots, _, _ = record_project(s, app, kit, policy, dict(code=result["body_sha256"]), "views", "view",
                                      whole=True, slices=True, approval="views")
    FW["reject_image"](s, roots["views_length"], image, "plain", "view")
    image.write_bytes((roots["views_length"] / "program.bin").read_bytes())
    build("warm")
    changes(app, ("parts.peli", "p.len() == n", "p.len() <= n", None), lambda _: build("weaker"))
    build("restored")
    build("plain")
    FW["reject_image"](s, folders(app, "views")["views_length"], image, "short", "view")
    for name, edit in RULES.items():
        changes(app, edit, lambda reason: build(name, reason))
    return dict(control=initial, verified=info, steps=steps, source=sha(source / "parts.peli"))


def release_views(root, system, logs):
    data = system["views"]
    require(data["elapsed_seconds"] > 0 and data["source"] == sha(root / "examples/borrows/parts.peli"), "wrong view input")
    units, evidence = FW["clients"](root, system, logs, "views", "view", data["verified"], "views", "views", "views", SPECS)
    commands = [c for c in system["commands"] if c["phase"] == "views"]
    required = ["build view", "replay view functions"] + ["view " + k for k in MODES]
    denied = [("view reject " + key, FW["STALE"]) for key in ("plain", "short")]
    denied += [("view reject " + key, edit[-1]) for key, edit in RULES.items()]
    require(all(c["status"] == int("rejection" in c) for c in commands)
            and all(sum(c["name"] == k and c["status"] == 0 for c in commands) == 1 for k in required)
            and sorted((c["name"], c["rejection"]) for c in commands if "rejection" in c) == sorted(denied),
            "missing view check")
    steps = data["steps"]
    require([row["step"] for row in steps] == list(MODES), "wrong view modes")
    before = data["control"]
    after, warm, weaker, restored, plain = (row["inventory"] for row in steps)
    require(before.keys() == SPECS.keys() and before == plain and after == restored == warm,
            "nondeterministic view restoration")
    totals = [0, 0]
    for name, unit in units.items():
        small, large = after[name], before[name]
        require(small["proofs"] == unit["proofs"] and [small["bytes"], small["code"]] == unit["image"]
                and small["entry"] is None and large["entry"] is None and large["proofs"].keys() == small["proofs"].keys()
                and type(large["bytes"]) is int and large["bytes"] % 4 == 0
                and all(re.fullmatch("[0-9a-f]{64}", d) for d in [large["code"], *large["proofs"].values()])
                and (large["bytes"] > small["bytes"] if name in SHORTER else large["bytes"] == small["bytes"])
                and (large["code"] != small["code"]) == (name in SHORTER)
                and weaker[name]["code"] == large["code"] and weaker[name]["bytes"] == large["bytes"],
                "unchecked length substitution " + name)
        for mode in [large, weaker[name]]:
            if name not in DEPENDENTS:
                require(mode == small, "unrelated view lost reuse " + name)
        if name in DEPENDENTS:
            require(weaker[name]["proofs"]["main_body"] != small["proofs"]["main_body"], "stale view obligation")
        totals[0] += large["bytes"]
        totals[1] += small["bytes"]
    hits = []
    for row in steps:
        require(row["inventory"].keys() == row["work"].keys() == SPECS.keys(), "missing view entry")
        total = 0
        for name, work in row["work"].items():
            fresh = work["regenerated"]
            saved = work["reused"]
            proofs = row["inventory"][name]["proofs"]
            require(sorted(fresh + saved) == sorted(proofs) and all(re.fullmatch("[0-9a-f]{64}", d) for d in proofs.values())
                    and type(work["bytes"]) is int and work["bytes"] > 0, "wrong view proof set")
            if row["step"] == "warm" or name not in DEPENDENTS:
                require(not fresh, "unnecessary view rebuild")
            if name in SHORTER and row["step"] != "warm":
                require({"main_body", "main_code", "program"} <= set(fresh), "stale view cache entry")
            total += len(saved)
        hits.append(total)
    return dict(bytes=totals, hits=hits, total=sum(len(u["proofs"]) for u in units.values()), rejections=len(denied),
                exports=len(units), evidence=evidence, independent=data["verified"]["independent"])
