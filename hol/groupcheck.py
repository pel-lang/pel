import json
from pathlib import Path
import re
import runpy
import shutil

ROOT = Path(__file__).resolve().parents[1]
FW = runpy.run_path(str(ROOT / "hol/forwardcheck.py"))
S = FW["S"]
require, sha, folders = (FW[k] for k in ("require", "sha", "folders"))
CASES = {"packed": "packedlib", "entries": "entries"}
MODES = ("auto", "auto", "transfer")
TARGETS = {"packed": "packed_network32", "entries": "entries_keyitem"}
WIDTHS = {
    "packed_little16": (2, False), "packed_little32": (4, False), "packed_little64": (8, False),
    "packed_leading16": (2, True), "packed_network32": (4, True), "packed_network64": (8, True),
    "entries_keyitem": (4, False), "entries_keywire": (4, True),
}
MUTANTS = {
    "align": ("entries", "slot_key", "at % T::align() == 0, ", ""),
    "record": ("entries", "slot_key", "<= s.len()", "<= s.len() + 1"),
    "short": ("packed", "main", "i + 5 <=", "i + 4 <="),
}


def function(symbol):
    if symbol.startswith("packed_"):
        return "main"
    return S["instance"](*S["exports"]("entries")[symbol])


def signatures(name):
    if name == "entries":
        return {k: S["OPERATIONS"][op] for k, (op, _) in S["exports"](name).items()}
    buf, word = "&[u8]", "usize"
    return {"packed_" + k: (params, "", 0) for k, params in {
        "little16": [buf, word], "little32": [buf], "little64": [buf, word], "leading16": [buf],
        "network32": [word, buf], "network64": [buf, word], "gapped": [buf, word], "split": [buf, buf, word],
    }.items()}


def inspect(roots, name):
    data = FW["inventory"](roots, name == "entries")
    for symbol, folder in roots.items():
        if symbol not in WIDTHS and name == "entries":
            continue
        target = function(symbol)
        deps = [Path(p).stem for p in (folder / (target + "_body.uses")).read_text().splitlines()]
        definition, = (line for line in (folder / (target + "_code.thy")).read_text().splitlines()
                       if line.startswith("define pel_" + target + "_code = "))
        ops = re.findall(r"Ext \(Ld(?:sr|st) ([123]) 1 ", definition)
        require(not set(deps) & {"stores", "packedsteps", "withinsteps", "writesteps", "transfersteps"},
                "read-only body loaded store rules")
        data[symbol]["loads"] = [1 << int(n) for n in ops]
        data[symbol]["reversals"] = definition.count("Ext (Dp1 ")
        data[symbol]["rules"] = sorted(k for k in deps if k in {"loadsteps", "flipsteps"})
    return data


def reject_source(s, name, project, config):
    expected = sha(project / "build/program.bin")
    for key, (lib, source, old, new) in MUTANTS.items():
        if lib != name:
            continue
        app = s.work / ("group-invalid-" + key)
        shutil.copytree(project, app, ignore=shutil.ignore_patterns("build"))
        file = app / (source + ".pel")
        text = file.read_text()
        require(text.count(old) == 1, "missing read check")
        file.write_text(text.replace(old, new))
        if source == "main":
            s.run(s.pel, "approve", app, env=config, name="group approve invalid " + key)
        msg = function(TARGETS[name]) + ": no proof on the new path"
        s.run(s.pel, "build", app, env=config, reject=msg, name="group reject " + key)
        file.write_text(text)
        if source == "main":
            s.run(s.pel, "approve", app, env=config, name="group approve restored " + key)
        s.run(s.pel, "build", app, env=config, name="group restore " + key)
        require(sha(app / "build/program.bin") == expected, "restoring the source changed the linked bytes")


def grouped(s):
    s.example("slots")
    data = {}
    for name, project in CASES.items():
        tag = "group-" + name
        env = dict(FW["SETTINGS"], PEL_CACHE=str(s.work / "group-cache"), PEL_FACTS="transfer",
                   PEL_NO_DIAGNOSE="1", PEL_JOBS="1")
        source = None
        if name == "packed":
            source = s.example(project, tag + "-driver")
            config = source / "pel.toml"
            config.write_text(config.read_text().rstrip() + '\npath = "driver"\n')
        app, _, policy, built = s.component(project, name, policy=s.share / "hol/clients" / (name + ".policy"),
                                            tag=tag, env=env, source=source)
        roots = folders(app, name)
        before = inspect(roots, name)
        require({k: x["code"] for k, x in before.items()} == built["code"], "unbound grouped control")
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
            obs = inspect(roots, name)
            require(out["verified"] and out["policy_sha256"] == sha(policy)
                    and {k: x["code"] for k, x in obs.items()} == out["body_sha256"], "switch changed approval")
            steps.append(dict(mode=mode, work=out["proof_work"], inventory=obs))
            if i == 0:
                info, _, _, _ = record_project(s, app, kit, policy, dict(code=out["body_sha256"]), name, tag,
                                               whole=True, slices=True, approval=name)
                FW["reject_image"](s, roots[symbol], image, name + "-old", "group")
                reject_source(s, name, roots[symbol].parent, config)
                image.write_bytes((roots[symbol] / "program.bin").read_bytes())
            elif i == 2:
                FW["reject_image"](s, roots[symbol], image, name + "-new", "group")
        data[name] = dict(control=before, switches=steps, verified=info)
    return data


def switches(name, data, units):
    before, rows = data["control"], data["switches"]
    require(before.keys() == units.keys() == signatures(name).keys() and [r["mode"] for r in rows] == list(MODES)
            and rows[0]["inventory"] == rows[1]["inventory"] and rows[2]["inventory"] == before
            and all(r["work"].keys() == r["inventory"].keys() == units.keys() for r in rows),
            "incomplete or nondeterministic grouped switch")
    sizes, hits, total = [0, 0], [0] * len(rows), 0
    for symbol, unit in units.items():
        old, new = before[symbol], rows[0]["inventory"][symbol]
        target = function(symbol)
        entry = None if name == "packed" else [target if symbol in WIDTHS else "combined_entry", 0]
        proofs, control = new["proofs"], old["proofs"]
        require(old["entry"] == new["entry"] == entry and proofs == unit["proofs"]
                and [new["bytes"], new["code"]] == unit["image"] and proofs.keys() == control.keys()
                and type(old["bytes"]) is int and old["bytes"] > 0 and old["bytes"] % 4 == 0
                and re.fullmatch("[0-9a-f]{64}", old["code"]) and all(re.fullmatch("[0-9a-f]{64}", h)
                    for h in control.values()), "different grouped body " + symbol)
        changed = {k for k in control if control[k] != proofs[k]}
        fresh = {target + "_" + k for k in ("code", "body", "facts")}
        if name == "packed" or symbol in WIDTHS:
            require(old["loads"] == [] and old["reversals"] == 0 and old["rules"] == [],
                    "unbound control reads " + symbol)
            if symbol in WIDTHS:
                size, reverse = WIDTHS[symbol]
                require(new["loads"] == [size] and new["reversals"] == int(reverse)
                        and new["rules"] == (["flipsteps", "loadsteps"] if reverse else ["loadsteps"])
                        and old["code"] != new["code"] and old["bytes"] > new["bytes"]
                        and changed == fresh | {"program"}, "wrong grouped read " + symbol)
            else:
                require(old["code"] == new["code"] and old["bytes"] == new["bytes"] and new["loads"] == []
                        and new["reversals"] == 0 and new["rules"] == [] and changed == fresh,
                        "grouped a noncontiguous read " + symbol)
        else:
            require(old == new, "grouping affected a writer")
            fresh = set()
        sizes[0] += old["bytes"]
        sizes[1] += new["bytes"]
        total += len(proofs)
        for i, regenerated in enumerate((changed, set(), fresh | ({"program"} if fresh else set()))):
            work = rows[i]["work"][symbol]
            require(sorted(work["regenerated"]) == sorted(regenerated)
                    and sorted(work["reused"]) == sorted(proofs.keys() - regenerated)
                    and type(work["bytes"]) is int and work["bytes"] > 0, "wrong grouped invalidation " + symbol)
            hits[i] += len(proofs) - len(regenerated)
    return dict(bytes=sizes, hits=hits, total=total, functions=len(units))


def release_grouped(root, system, logs):
    data = system["grouped"]
    commands = [c for c in system["commands"] if c["phase"] == "grouped"]
    require(data.keys() == CASES.keys() | {"elapsed_seconds"} and data["elapsed_seconds"] > 0, "wrong grouped coverage")
    required = ["group approve invalid short", "group approve restored short", *["group restore " + k for k in MUTANTS]]
    rejected = [("group reject " + k, function(TARGETS[lib]) + ": no proof on the new path")
                for k, (lib, *_) in MUTANTS.items()]
    summary = {}
    for name, project in CASES.items():
        tag = "group-" + name
        required.extend(["build " + tag, "replay " + tag + " functions", *[tag + " switch " + str(i) for i in range(len(MODES))]])
        rejected.extend(("group reject " + name + "-" + key, FW["STALE"]) for key in ("old", "new"))
        lib = data[name]["verified"]
        units, evidence = FW["clients"](root, system, logs, "grouped", tag, lib, name, project, name, signatures(name))
        summary[name] = dict(switches(name, data[name], units), evidence=evidence, independent=lib["independent"])
    require(all(c["status"] == int("rejection" in c) for c in commands)
            and all(sum(c["name"] == k and c["status"] == 0 for c in commands) == 1 for k in required)
            and sorted((c["name"], c["rejection"]) for c in commands if "rejection" in c) == sorted(rejected),
            "missing grouped check")
    return summary
