import json
from pathlib import Path
import re
import runpy
import shutil
import sys

ROOT = Path(__file__).resolve().parents[1]
FW = runpy.run_path(str(ROOT / "hol/forwardcheck.py"))
S = FW["S"]
require, sha, folders = (FW[k] for k in ("require", "sha", "folders"))
CASES = ("rows", "entries")
MODES = ("transfer", "transfer", "forward")
EXTRA = {"combined_entry_" + k for k in ("body", "code", "facts", "shape", "face")}
DRIFT = {
    "writes": "missing specialized entry proof",
    "spec": "missing specialized entry proof",
    "budget": "wrong retained source stack bound",
    "depth": "wrong specialized stack proof",
    "selection": "expected a unique entry implementation",
    "source": "concrete proofs differ from calls",
    "duplicate": "missing entry dependency",
    "parent": "missing entry dependency",
    "caller": "wrong retained source stack bound",
    "callee": "wrong retained source stack bound",
    "cycle": "invalid specialized call graph",
    "leaf": "missing entry dependency",
}
BROKEN = {"main": "main: no proof on the new path", "helper": "slot_get__pel_u16: no proof on the new path"}


def reject_text(s, name, symbol, build):
    target = S["instance"](*S["exports"](name)[symbol])
    program = (build / "program.thy").read_text()
    selection = next(x for x in program.splitlines() if x.startswith('  have implementation "'))
    uses = Path(build, "program.uses").read_text().splitlines()
    dep = next(x for x in uses if x.endswith("/" + target + "_body.lib"))
    face = next(x for x in uses if x.endswith("/combined_entry_face.lib"))
    for key, file, old, new in (
        ("writes", "program.thy", "pel_combined_entry_writes = pel_main_writes", "pel_main_writes = pel_main_writes"),
        ("spec", "program.thy", "pel_combined_entry_spec = pel_main_spec", "pel_main_spec = pel_main_spec"),
        ("budget", "program.thy", "arm_std 192 pel_main_writes", "arm_std 208 pel_main_writes"),
        ("depth", "program.thy", "arm_std 0 pel_main_writes", "arm_std 16 pel_main_writes"),
        ("selection", "program.thy", selection, selection + "\n" + selection),
        ("source", "program.uses", dep + "\n", ""),
        ("duplicate", "program.uses", dep, dep + "\n" + dep),
        ("parent", "program.uses", face, "elsewhere/combined_entry_face.lib"),
        ("caller", "main_body.thy", "(n + 96) pel_main_writes", "(n + 96 + 16) pel_main_writes"),
        ("callee", target + "_body.thy", "(n + 96) pel_" + target, "(n + 96 + 16) pel_" + target),
        ("cycle", "main_body.thy", "pel_" + target + "_", "pel_main_"),
        ("leaf", "program.uses", face + "\n", ""),
    ):
        p = build / file
        text = p.read_text()
        require(old in text, "missing specialized input " + key)
        try:
            p.write_text(text.replace(old, new))
            s.run(sys.executable, "-IB", s.share / "hol/roundtrip.py", "--quiet", build.parent, build,
                  reject=DRIFT[key], name="transfer reject " + name + "-" + key)
        finally:
            p.write_text(text)


def reject_source(s, project, env):
    app = s.work / "transfer-original"
    shutil.copytree(project, app, ignore=shutil.ignore_patterns("build"))
    expected = sha(project / "build/program.bin")
    for key, name, old, new in (
        ("main", "main", "(s, i, out);", "(s, 0, out);"),
        ("helper", "slot_get", "copy_from::<u8>(s, at, out, 0, T::size())", "0"),
    ):
        src = app / (name + ".pel")
        text = src.read_text()
        require(text.count(old) == 1, "missing transfer source mutation")
        try:
            src.write_text(text.replace(old, new))
            s.run(s.pel, "build", app, env=env, reject=BROKEN[key], name="transfer reject original-" + key)
        finally:
            src.write_text(text)
        s.run(s.pel, "build", app, env=env, name="transfer restore " + key)
        require(sha(app / "build/program.bin") == expected, "failed to restore transfer")


def transfers(s):
    s.example("slots")
    data = {}
    for name in CASES:
        tag = "transfer-" + name
        env = dict(FW["SETTINGS"], PEL_CACHE=str(s.work / "transfer-cache"), PEL_FACTS="forward",
                   PEL_NO_DIAGNOSE="1", PEL_JOBS="1")
        app, _, policy, built = s.component(name, name, policy=s.share / "hol/clients" / (name + ".policy"),
                                            tag=tag, env=env)
        roots = folders(app, name)
        before = FW["inventory"](roots, True)
        require({k: x["code"] for k, x in before.items()} == built["code"], "unbound transfer control")
        symbol = "rows_get16" if name == "rows" else "entries_getwire"
        image = s.work / (tag + ".arm64")
        image.write_bytes((roots[symbol] / "program.bin").read_bytes())
        info, steps = {}, []
        for i, mode in enumerate(MODES):
            kit = s.work / (tag + str(i) + ".kit")
            config = dict(env, PEL_FACTS=mode)
            out = json.loads(s.run(s.pel, "build", "--lib", app, "--policy", policy, "-o", kit, "--jobs", "2",
                                   "--json", env=config, name=tag + " switch " + str(i)))
            roots = folders(app, name)
            obs = FW["inventory"](roots, True)
            require(out["verified"] and out["policy_sha256"] == sha(policy)
                    and {k: x["code"] for k, x in obs.items()} == out["body_sha256"], "switch changed approval")
            steps.append(dict(mode=mode, work=out["proof_work"], inventory=obs))
            if i == 0:
                info, _, _, _ = record_project(s, app, kit, policy, dict(code=out["body_sha256"]), name, tag,
                                               whole=True, slices=True, approval=name)
                reject_text(s, name, symbol, roots[symbol])
                FW["reject_image"](s, roots[symbol], image, name + "-old", "transfer")
                if name == "rows":
                    reject_source(s, roots[symbol].parent, config)
                image.write_bytes((roots[symbol] / "program.bin").read_bytes())
            elif i == 2:
                FW["reject_image"](s, roots[symbol], image, name + "-new", "transfer")
        data[name] = dict(control=before, switches=steps, verified=info)
    return data


def switches(name, data, units):
    before, rows = data["control"], data["switches"]
    symbols = S["exports"](name)
    require(before.keys() == units.keys() == symbols.keys() and [r["mode"] for r in rows] == list(MODES)
            and rows[0]["inventory"] == rows[1]["inventory"] and rows[2]["inventory"] == before
            and all(r["work"].keys() == r["inventory"].keys() == units.keys() for r in rows),
            "incomplete or nondeterministic transfer switch")
    sizes, hits, totals = [0, 0], [0] * len(rows), [0] * len(rows)
    for symbol, (op, ty) in symbols.items():
        old, new, unit = before[symbol], rows[0]["inventory"][symbol], units[symbol]
        origin = S["instance"](op, ty)
        proofs = unit["proofs"]
        control = old["proofs"]
        require(old["entry"] == [origin, S["OPERATIONS"][op][2] - 96] and new["proofs"] == proofs
                and [new["bytes"], new["code"]] == unit["image"]
                and {origin + "_" + k for k in ("face", "shape", "code", "body")} <= control.keys()
                and type(old["bytes"]) is int and old["bytes"] % 4 == 0
                and re.fullmatch("[0-9a-f]{64}", old["code"]), "wrong transfer control " + symbol)
        if op == "key":
            require(old == new, "unexpected transfer for " + symbol)
        else:
            require(new["entry"] == ["combined_entry", 0] and old["code"] != new["code"]
                    and old["bytes"] > new["bytes"] and proofs.keys() == control.keys() | EXTRA
                    and not control.keys() & EXTRA and re.fullmatch("[0-9a-f]{64}", control["program"])
                    and {k for k in control if proofs[k] != control[k]} == {"program"}
                    and "copy_from__pel_u8_body" in control, "wrong transfer proof delta " + symbol)
        sizes[0] += old["bytes"]
        sizes[1] += new["bytes"]
        for i, row in enumerate(rows):
            work = row["work"][symbol]
            fresh = set() if op == "key" or i == 1 else {"program"} | (EXTRA if i == 0 else set())
            expected = row["inventory"][symbol]["proofs"].keys()
            require(sorted(work["regenerated"]) == sorted(fresh)
                    and sorted(work["reused"]) == sorted(expected - fresh)
                    and type(work["bytes"]) is int and work["bytes"] > 0,
                    "wrong transfer invalidation " + symbol)
            totals[i] += len(expected)
            hits[i] += len(expected - fresh)
    return dict(bytes=sizes, hits=hits, total=totals, functions=len(units))


def release_transfers(root, system, logs):
    data = system["transfers"]
    commands = [c for c in system["commands"] if c["phase"] == "transfers"]
    require(data.keys() == set(CASES) | {"elapsed_seconds"} and data["elapsed_seconds"] > 0, "wrong transfer coverage")
    required = ["transfer restore " + key for key in BROKEN]
    rejected = [("transfer reject original-" + k, reason) for k, reason in BROKEN.items()]
    summary = {}
    for name in CASES:
        tag = "transfer-" + name
        required.extend(["build " + tag, "replay " + tag + " functions", *[tag + " switch " + str(i) for i in range(len(MODES))]])
        rejected.extend(("transfer reject " + name + "-" + key, reason) for key, reason in DRIFT.items())
        rejected.extend(("transfer reject " + name + "-" + key, FW["STALE"]) for key in ("old", "new"))
        lib = data[name]["verified"]
        sig = {k: S["OPERATIONS"][op] for k, (op, _) in S["exports"](name).items()}
        units, evidence = FW["clients"](root, system, logs, "transfers", tag, lib, name, name, name, sig)
        summary[name] = dict(switches(name, data[name], units), evidence=evidence, independent=lib["independent"])
    require(all(c["status"] == int("rejection" in c) for c in commands)
            and all(sum(c["name"] == k and c["status"] == 0 for c in commands) == 1 for k in required)
            and sorted((c["name"], c["rejection"]) for c in commands if "rejection" in c) == sorted(rejected),
            "missing transfer check")
    return summary
