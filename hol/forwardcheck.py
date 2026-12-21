import json
from pathlib import Path
import re
import runpy
import sys


ROOT = Path(__file__).resolve().parents[1]
F = runpy.run_path(str(ROOT / "hol/fieldcheck.py"))
S = runpy.run_path(str(ROOT / "hol/slotcheck.py"))
require, digest, sha = (F[k] for k in ("require", "digest", "sha"))
CASES = {"reserve": ("reservelib", "reserve-registers"), "rows": ("rows", "rows")}
MODES = ("forward", "forward", "exports")
WRONG = "forwarded entry does not preserve the contract of main"
STALE = "program_machine differs from "
DRIFT = ("writes", "spec", "depth", "budget", "caller", "lifting")
SETTINGS = {"PEL_OPT": "guided", "PEL_FAST": "1", "PEL_FACTS": "exports"}


def signatures(name):
    if name == "rows":
        return {k: S["OPERATIONS"][op] for k, (op, _) in S["exports"](name).items()}
    params = {}
    for bits in (8, 64):
        for op, frame in (("append", 192), ("extend", 192), ("insert", 336), ("reserve", 320)):
            extra = [f"&[u{bits}]"] if op == "append" else ["usize"] * (1 if op == "reserve" else 2)
            params[f"reserve_{op}{bits}"] = [f"&mut [u{bits}]", "usize", "usize", *extra], "s", frame
    return params


def implementation(name, symbol):
    if name == "rows":
        return S["instance"](*S["exports"](name)[symbol])
    op, width = re.fullmatch("reserve_([a-z]+)(8|64)", symbol).groups()
    return ("append_growing" if op == "append" else "buffer_" + op) + "__pel_u" + width


def folders(app, name):
    return {name + "_" + p.parent.name: p for p in sorted(app.glob("build/library-1/*/*/build"))}


def inventory(roots, enabled):
    result = {}
    for symbol, p in roots.items():
        program = (p / "program.thy").read_text()
        entries = re.findall(r'^  have implementation ".*?arm_std \((\d+)\) pel_(\w+)_writes quiet ', program, re.M)
        active = enabled if isinstance(enabled, bool) else symbol in enabled
        require(("theorem program_leaf_contract:" in program) == active and len(entries) == int(active),
                "unexpected forwarding choice " + symbol)
        entry = [entries[0][1], int(entries[0][0])] if active else None
        image = p / "program.bin"
        require(image.read_bytes() == (p / p.parent.name).read_bytes(), "entry differs from exported image")
        result[symbol] = dict(bytes=image.stat().st_size, code=sha(image), entry=entry,
                              proofs={f.stem: sha(f) for f in sorted(p.glob("*.holproof"))})
    return result


def image_error(machine):
    return machine + " differs from "


def reject_image(s, build, image, key, prefix="forward", machine="program_machine"):
    logs = s.work / (prefix + "-" + key + "-checks")
    s.run(sys.executable, "-IB", s.share / "hol/checkall.py", "--go", s.bin / "pel-check", "--py", "all",
          "--jobs", "1", "--log", logs, "--image", build / "program.holproof", machine, image, build,
          reject=image_error(machine), name=prefix + " reject " + key)
    require(all(image_error(machine) + str(image) in (logs / log).read_text() for log in ("go0.log", "py0.log")),
            "both checkers must reject " + key)


def reject_text(s, name, symbol, build):
    entry = implementation(name, symbol)
    limit = signatures(name)[symbol][2]
    need = limit - 96
    for key, target, old, wrong in (
        ("writes", "program", f"pel_{entry}_writes = pel_main_writes", "pel_main_writes = pel_main_writes"),
        ("spec", "program", f"pel_{entry}_spec = pel_main_spec", "pel_main_spec = pel_main_spec"),
        ("depth", "program", f"arm_std {need} pel_main_writes", "arm_std 0 pel_main_writes"),
        ("budget", "program", f"arm_std {limit} pel_main_writes", f"arm_std {limit + 16} pel_main_writes"),
        ("caller", "main_body", "arm_std (n + 96) pel_main_writes", "arm_std (n + 80) pel_main_writes"),
        ("lifting", "program", f'"p" "{need}" >>', '"p" "0" >>'),
    ):
        file = build / (target + ".thy")
        original = file.read_text()
        require(old in original, "missing forwarding evidence " + key)
        try:
            file.write_text(original.replace(old, wrong))
            s.run(sys.executable, "-IB", s.share / "hol/roundtrip.py", "--quiet", build.parent, build,
                  reject=WRONG, name="forward reject " + name + "-" + key)
        finally:
            file.write_text(original)


def forwarding(s):
    s.example("slots")
    data = {}
    for name, (project, approval) in CASES.items():
        tag = "forward-" + name
        env = dict(SETTINGS, PEL_CACHE=str(s.work / "forward-cache"))
        app, _, policy, built = s.component(project, name, policy=s.share / "hol/clients" / (approval + ".policy"),
                                            tag=tag, env=env)
        before = inventory(folders(app, name), False)
        require({k: x["code"] for k, x in before.items()} == built["code"], "unbound forwarding control")
        symbol = "reserve_extend8" if name == "reserve" else "rows_get16"
        image = s.work / (tag + ".arm64")
        image.write_bytes((folders(app, name)[symbol] / "program.bin").read_bytes())
        info, steps = {}, []
        for i, mode in enumerate(MODES):
            kit = s.work / (tag + str(i) + ".kit")
            out = json.loads(s.run(s.pel, "build", "--lib", app, "--policy", policy, "-o", kit, "--jobs", "2",
                                   "--json", env=dict(env, PEL_FACTS=mode), name=tag + " switch " + str(i)))
            roots = folders(app, name)
            obs = inventory(roots, mode == "forward")
            require(out["verified"] and out["policy_sha256"] == sha(policy)
                    and {k: x["code"] for k, x in obs.items()} == out["body_sha256"], "switch changed approval")
            steps.append(dict(mode=mode, work=out["proof_work"], inventory=obs))
            if i == 0:
                info, _, _, _ = record_project(s, app, kit, policy, dict(code=out["body_sha256"]), name, tag,
                                               whole=True, slices=True, approval=approval)
                reject_text(s, name, symbol, roots[symbol])
                reject_image(s, roots[symbol], image, name + "-old")
                image.write_bytes((roots[symbol] / "program.bin").read_bytes())
            elif i == 2:
                reject_image(s, roots[symbol], image, name + "-new")
        data[name] = dict(control=before, switches=steps, verified=info)
    return data


def switches(name, data, units):
    rows = data["switches"]
    before = data["control"]
    require(before.keys() == units.keys() and [r["mode"] for r in rows] == list(MODES)
            and rows[0]["inventory"] == rows[1]["inventory"] and rows[2]["inventory"] == before,
            "nondeterministic forwarding or failed restoration")
    signatures_ = signatures(name)
    total = sum(len(u["proofs"]) for u in units.values())
    sizes = [0, 0]
    for symbol, unit in units.items():
        old, new = before[symbol], rows[0]["inventory"][symbol]
        entry = implementation(name, symbol)
        depth = signatures_[symbol][2] - 96
        proofs = unit["proofs"]
        require(old["entry"] is None and new["entry"] == [entry, depth] and depth > 0
                and {entry + "_" + k for k in ("face", "shape", "code", "body")} <= proofs.keys()
                and new["proofs"] == proofs and [new["bytes"], new["code"]] == unit["image"]
                and old["code"] != new["code"] and type(old["bytes"]) is int and old["bytes"] > new["bytes"]
                and old["bytes"] % 4 == 0 and re.fullmatch("[a-f0-9]{64}", old["code"])
                and old["proofs"].keys() == proofs.keys()
                and re.fullmatch("[a-f0-9]{64}", old["proofs"]["program"])
                and {k for k, v in proofs.items() if v != old["proofs"][k]} == {"program"},
                "forwarding changed a contract or an implementation " + symbol)
        sizes[0] += old["bytes"]
        sizes[1] += new["bytes"]
    hits = []
    for i, step in enumerate(rows):
        require(step["inventory"].keys() == step["work"].keys() == units.keys(), "incomplete forwarding switch")
        count = 0
        fresh = set() if i == 1 else {"program"}
        for symbol, work in step["work"].items():
            saved = units[symbol]["proofs"].keys() - fresh
            require(sorted(work["regenerated"]) == sorted(fresh) and sorted(work["reused"]) == sorted(saved)
                    and type(work["bytes"]) is int and work["bytes"] > 0, "incorrect forwarding invalidation")
            count += len(saved)
        hits.append(count)
    return dict(bytes=sizes, hits=hits, total=total, functions=len(units))


def clients(root, system, logs, phase, tag, lib, name, project, approval, sig, tails=None, pairs=None):
    raw, entries, units, _, evidence = F["checked_record_proofs"](
        root, lib, name, project, len(sig), whole=True, slices=True, buffers=sig, approval=approval, tails=tails, pairs=pairs)
    hosts = [p["sha256"] for p in lib["linked"]]
    guests = [(i, g) for i, g in enumerate(system["linux_receivers"])
              if g["name"] == name and g["phase"] == phase]
    require({tag + "-host", tag + "-host-rust"} <= set(system["linux"]) and lib["translations"] > 0
            and sorted(p["platform"] for p in lib["linked"]) == ["linux-arm64"] * 2 + ["macos-arm64"] * 2
            and len(set(hosts)) == 4 and all(re.fullmatch("[0-9a-f]{64}", x) for x in hosts)
            and len(guests) == 1 and all(g["images"] == hosts and g["exports"] == len(entries)
                and g["linked"] == 4 and g["policy_sha256"] == digest(raw)
                and f"PEL LINUX CHECKED /libraries-{i} 4" in logs.splitlines() for i, g in guests),
            "missing linked clients for " + tag)
    return units, evidence


def release_forwarding(root, system, logs):
    data = system["forwarding"]
    commands = [c for c in system["commands"] if c["phase"] == "forwarding"]
    require(data.keys() == CASES.keys() | {"elapsed_seconds"} and data["elapsed_seconds"] > 0, "wrong forwarding coverage")
    required, rejected, summary = [], [], {}
    for name, (project, approval) in CASES.items():
        tag = "forward-" + name
        required.extend(["build " + tag, "replay " + tag + " functions", *[tag + " switch " + str(i) for i in range(len(MODES))]])
        rejected.extend(("forward reject " + name + "-" + key, WRONG) for key in DRIFT)
        rejected.extend(("forward reject " + name + "-" + key, STALE) for key in ("old", "new"))
        lib = data[name]["verified"]
        sig = signatures(name)
        units, evidence = clients(root, system, logs, "forwarding", tag, lib, name, project, approval, sig)
        summary[name] = dict(switches(name, data[name], units), evidence=evidence, independent=lib["independent"])
    require(all(c["status"] == int("rejection" in c) for c in commands)
            and all(sum(c["name"] == k and c["status"] == 0 for c in commands) == 1 for k in required)
            and sorted((c["name"], c["rejection"]) for c in commands if "rejection" in c) == sorted(rejected),
            "missing forwarding check")
    return summary
