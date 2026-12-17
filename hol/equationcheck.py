import json
from pathlib import Path
import re
import runpy
import shutil
import sys


ROOT = Path(__file__).resolve().parents[1]
FW = runpy.run_path(str(ROOT / "hol/forwardcheck.py"))
require, sha, folders, inventory = (FW[k] for k in ("require", "sha", "folders", "inventory"))
CASES = {"returns": "returns", "compose": "composelib"}
TARGETS = {"returns": "returns_narrow", "compose": "compose_longest"}
MODES = ("equation", "equation", "exports")
EXTRA = {"combined_entry_" + k for k in ("body", "code", "facts", "shape", "face")}
SPECS = {
    "returns": {"bucket": (1, 96), "narrow": (1, 96), "pair": (2, 192), "reduce": (1, 0)},
    "compose": {"blend": (4, 192), "row_at": (3, 96), "remaining": (3, 96), "difference": (3, 96),
                "longest": (2, 96), "pair_scale": (3, 96)},
}
MUTANTS = {
    "returns": [("main", "return result % 256;", "return 0;"), ("reduce", "return x % 256;", "return x % 255;")],
    "compose": [("main", "largest(y, x)", "largest(x, x)"), ("largest", "return right;", "return left;")],
}
DRIFT = {"parent": "missing entry dependency combined_entry_face",
         "shape": "missing entry dependency combined_entry_shape",
         "original": "missing specialized source body",
         "frame": "wrong specialized stack proof"}


def signatures(name):
    return {name + "_" + k: (["usize"] * n, "", stack) for k, (n, stack) in SPECS[name].items()}


def reject_inputs(s, root, name, env):
    build = root / "build"
    uses = (build / "program.uses").read_text().splitlines()
    def path(key):
        return next(x for x in uses if x.endswith("/" + key + ".lib"))
    for key, file, old, new in (
        ("parent", "program.uses", path("combined_entry_face"), "other/combined_entry_face.lib"),
        ("shape", "program.uses", path("combined_entry_shape") + "\n", ""),
        ("original", "program.uses", path("main_body") + "\n", ""),
        ("frame", "program.thy", "arm_std 0 pel_main_writes", "arm_std 16 pel_main_writes"),
    ):
        p = build / file
        text = p.read_text()
        require(old in text, "missing equation input " + key)
        try:
            p.write_text(text.replace(old, new))
            s.run(sys.executable, "-IB", s.share / "hol/roundtrip.py", "--quiet", root, build,
                  reject=DRIFT[key], name="equation reject " + name + "-" + key)
        finally:
            p.write_text(text)
    app = s.work / ("invalid-" + name)
    shutil.copytree(root, app, ignore=shutil.ignore_patterns("build"))
    expected = sha(build / "program.bin")
    for function, old, new in MUTANTS[name]:
        source = app / (function + ".pel")
        text = source.read_text()
        require(text.count(old) == 1, "wrong equation mutation")
        try:
            source.write_text(text.replace(old, new))
            s.run(s.pel, "build", app, env=env, reject=function + ": no proof on the new path",
                  name="equation reject " + name + "-" + function)
        finally:
            source.write_text(text)
        s.run(s.pel, "build", app, env=env, name="equation restore " + name + "-" + function)
        require(sha(app / "build/program.bin") == expected, "different restored equation")


LOSS = "main.exact.result got worse"
UNBOUND = "the proved facts are worse than"


def weaken(s, original, config):
    app = s.work / "partial-equation"
    shutil.copytree(original, app, ignore=shutil.ignore_patterns("build"))
    s.run(s.pel, "build", app, env=config, name="equation exact result")
    expected = sha(original / "build/program.bin")
    build = app / "build"
    require(sha(build / "program.bin") == expected, "changed exact code")
    for step, old, new in [("weaker", "r == x % 256", "r <= x % 256"), ("restored", "r <= x % 256", "r == x % 256")]:
        for key in ("main.pel", "main.peli"):
            src = app / key
            text = src.read_text()
            require(text.count(old) == 1, "wrong result edit")
            src.write_text(text.replace(old, new))
        s.run(s.pel, "approve", app, env=config, name="equation approve " + step)
        s.run(s.pel, "build", app, env=config, name="equation result " + step,
              reject=LOSS if step == "weaker" else None)
        if step == "weaker":
            require(not (build / "combined_entry_body.holproof").exists()
                    and "pel_combined_entry_machine" not in (build / "program.thy").read_text(),
                    "ambiguous contract reused a specialized proof")
            weaker = sha(build / "program.bin")
    return [expected, weaker, sha(build / "program.bin")]


def overflow(s):
    app = s.work / "equation-overflow"
    app.mkdir()
    (app / "pel.toml").write_text('path = "driver"\nexact = true\ntarget = "function"\n')
    (app / "main.pel").write_text("pub fn main(x: usize) -> (r: usize) ensures x + r == x + 1 { return pass(1); }\n")
    (app / "pass.pel").write_text("pub fn pass(y: usize) -> (r: usize) ensures y == r { return y; }\n")
    env = dict(FW["SETTINGS"], PEL_CACHE=str(s.work / "equation-cache"), PEL_JOBS="1", PEL_NO_DIAGNOSE="1")
    build = app / "build"
    s.run(s.pel, "approve", app, env=env, name="equation overflow contract")
    s.run(s.pel, "build", app, env=env, name="equation overflow initial", reject=UNBOUND)
    s.run(s.pel, "approve", app, env=env, name="equation overflow facts")
    s.run(s.pel, "build", app, env=env, name="equation overflow control")
    before = [sha(build / k) for k in ("program.bin", "program.holproof")]
    s.run(s.pel, "build", app, env=dict(env, PEL_FACTS="equation"), name="equation overflow retry")
    after = [sha(build / k) for k in ("program.bin", "program.holproof")]
    require(after == before and (build / "combined_entry_body.err").stat().st_size > 0
            and not list(build.glob("combined_entry*.holproof*"))
            and "combined_entry" not in (build / "program.uses").read_text(), "failure leaked a speculative proof")
    logs = s.work / "equation-overflow-check"
    replay = s.run(sys.executable, "-IB", s.share / "hol/checkall.py", "--go", s.bin / "pel-check", "--py", "all",
                   "--jobs", "1", "--log", logs, "--image", build / "program.holproof", "program_machine",
                   build / "program.bin", build, name="equation fallback replay").decode().strip().splitlines()[-1]
    return dict(before=before, after=after, replay=replay)


def equations(s):
    data = {}
    for name, project in CASES.items():
        tag = "equation-" + name
        env = dict(FW["SETTINGS"], PEL_CACHE=str(s.work / "equation-cache"), PEL_NO_DIAGNOSE="1", PEL_JOBS="1")
        source = s.example(project, tag + "-driver")
        if name == "compose":
            manifest = source / "pel.toml"
            manifest.write_text(manifest.read_text().rstrip() + '\npath = "driver"\n')
        app, _, policy, built = s.component(project, name, policy=s.share / "hol/clients" / (name + ".policy"),
                                            tag=tag, env=env, source=source)
        roots = folders(app, name)
        before = inventory(roots, False)
        require({k: x["code"] for k, x in before.items()} == built["code"], "unbound scalar control")
        symbol = TARGETS[name]
        image = s.work / (tag + ".arm64")
        image.write_bytes((roots[symbol] / "program.bin").read_bytes())
        info, steps = {}, []
        for i, mode in enumerate(MODES):
            kit = s.work / (tag + str(i) + ".kit")
            config = dict(env, PEL_FACTS=mode)
            out = json.loads(s.run(s.pel, "build", "--lib", app, "--policy", policy, "-o", kit, "--jobs", "2",
                                   "--json", env=config, name=tag + " switch " + str(i)))
            roots = folders(app, name)
            obs = inventory(roots, {k for k, v in signatures(name).items() if v[2] and mode == "equation"})
            require(out["verified"] and out["policy_sha256"] == sha(policy)
                    and {k: x["code"] for k, x in obs.items()} == out["body_sha256"], "equation changed approval")
            steps.append(dict(mode=mode, work=out["proof_work"], inventory=obs))
            if i == 0:
                info, _, _, _ = record_project(s, app, kit, policy, dict(code=out["body_sha256"]), name, tag,
                                               whole=True, slices=True, approval=name)
                FW["reject_image"](s, roots[symbol], image, name + "-old", "equation")
                reject_inputs(s, roots[symbol].parent, name, config)
                if name == "returns":
                    data["weaken"] = weaken(s, roots[symbol].parent, config)
                image.write_bytes((roots[symbol] / "program.bin").read_bytes())
            elif i == 2:
                FW["reject_image"](s, roots[symbol], image, name + "-new", "equation")
        data[name] = dict(control=before, switches=steps, verified=info)
    data["fallback"] = overflow(s)
    return data


def switches(name, data, units):
    before, rows, sig = data["control"], data["switches"], signatures(name)
    require(before.keys() == units.keys() == sig.keys() and [r["mode"] for r in rows] == list(MODES)
            and rows[0]["inventory"] == rows[1]["inventory"] and rows[2]["inventory"] == before
            and all(r["work"].keys() == r["inventory"].keys() == units.keys() for r in rows),
            "incomplete equation comparison")
    sizes, hits, totals = [0, 0], [0] * len(rows), [0] * len(rows)
    for symbol, unit in units.items():
        old, new = before[symbol], rows[0]["inventory"][symbol]
        proofs, control = unit["proofs"], old["proofs"]
        require(old["entry"] is None and new["proofs"] == proofs and [new["bytes"], new["code"]] == unit["image"]
                and {"main_shape", "main_face", "main_body", "main_code", "program"} <= control.keys()
                and type(old["bytes"]) is int and old["bytes"] % 4 == 0
                and re.fullmatch("[0-9a-f]{64}", old["code"]), "wrong equation control " + symbol)
        changed = sig[symbol][2] > 0
        if changed:
            require(new["entry"] == ["combined_entry", 0] and old["code"] != new["code"]
                    and old["bytes"] > new["bytes"] and proofs.keys() == control.keys() | EXTRA
                    and not control.keys() & EXTRA and re.fullmatch("[0-9a-f]{64}", control["program"])
                    and {k for k in control if proofs[k] != control[k]} == {"program"}
                    and len([k for k in control if k.endswith("_body")]) >= 2,
                    "different original proofs in equation mode " + symbol)
        else:
            require(old == new, "unexpected specialization " + symbol)
        sizes[0] += old["bytes"]
        sizes[1] += new["bytes"]
        for i, row in enumerate(rows):
            work = row["work"][symbol]
            fresh = set() if not changed or i == 1 else {"program"} | (EXTRA if i == 0 else set())
            expected = row["inventory"][symbol]["proofs"].keys()
            require(sorted(work["regenerated"]) == sorted(fresh)
                    and sorted(work["reused"]) == sorted(expected - fresh)
                    and type(work["bytes"]) is int and work["bytes"] > 0, "wrong equation reuse " + symbol)
            totals[i] += len(expected)
            hits[i] += len(expected) - len(fresh)
    return dict(bytes=sizes, hits=hits, totals=totals, functions=len(units))


def release_equations(root, system, logs):
    data = system["equations"]
    commands = [c for c in system["commands"] if c["phase"] == "equations"]
    require(data.keys() == CASES.keys() | {"elapsed_seconds", "weaken", "fallback"} and data["elapsed_seconds"] > 0, "wrong equation coverage")
    changes = data["weaken"]
    original = data["returns"]["switches"][0]["inventory"]["returns_narrow"]["code"]
    require(changes == [original, data["returns"]["control"]["returns_narrow"]["code"], original]
            and original != changes[1], "weaker result failed to invalidate the proposal")
    fallback = data["fallback"]
    require(fallback["before"] == fallback["after"] and len(set(fallback["before"])) == len(fallback["before"]) == 2
            and all(re.fullmatch("[0-9a-f]{64}", v) for v in fallback["after"]), "wrong overflow recovery")
    runpy.run_path(str(root / "hol/loopbudget.py"))["check_replay"]("equations", fallback["replay"], "all")
    summary = {}
    required = ["equation exact result", "equation approve weaker", "equation approve restored", "equation result restored",
                "equation overflow contract", "equation overflow facts", "equation overflow control", "equation overflow retry",
                "equation fallback replay"]
    rejected = [("equation result weaker", LOSS), ("equation overflow initial", UNBOUND)]
    for name, project in CASES.items():
        tag = "equation-" + name
        required.extend(["build " + tag, "replay " + tag + " functions", *[tag + " switch " + str(i) for i in range(len(MODES))]])
        for function, _, _ in MUTANTS[name]:
            required.append("equation restore " + name + "-" + function)
            rejected.append(("equation reject " + name + "-" + function, function + ": no proof on the new path"))
        rejected.extend(("equation reject " + name + "-" + k, v) for k, v in DRIFT.items())
        rejected.extend(("equation reject " + name + "-" + key, FW["STALE"]) for key in ("old", "new"))
        lib = data[name]["verified"]
        units, evidence = FW["clients"](root, system, logs, "equations", tag, lib, name, project, name, signatures(name))
        summary[name] = dict(switches(name, data[name], units), evidence=evidence, independent=lib["independent"])
    require(all(c["status"] == int("rejection" in c) for c in commands)
            and all(sum(c["name"] == k and c["status"] == 0 for c in commands) == 1 for k in required)
            and sorted((c["name"], c["rejection"]) for c in commands if "rejection" in c) == sorted(rejected),
            "missing equation check")
    return summary
