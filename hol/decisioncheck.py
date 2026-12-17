import json
from pathlib import Path
import runpy
import sys

ROOT = Path(__file__).resolve().parents[1]
RECORD = runpy.run_path(str(ROOT / "hol/fieldcheck.py"))
GUIDE = runpy.run_path(str(ROOT / "hol/guidancecheck.py"))
capture = runpy.run_path(str(ROOT / "hol/windowcheck.py"))["capture"]
require, sha, digest = (RECORD[k] for k in ("require", "sha", "digest"))
check_replay = runpy.run_path(str(ROOT / "hol/loopbudget.py"))["check_replay"]
WRONG = GUIDE["REJECT"]
EDGES = {
    "index": ("return x % 256;", "return x;"),
    "within": ("return x / d;", "return 0;"),
    "region": ("return x / 256;", "return 4294967295;"),
}
CHANGES = {
    "threshold": ("index", "Cmp 0 1", "Cmp 1 0", WRONG),
    "zero": ("index", "Csel 1 0 0 0 31 0 2", "Csel 1 0 0 0 1 0 2", WRONG),
    "edge": ("index_edge", "Low 2 0 8", "Mov 2 0", WRONG),
    "strict": ("within_edge", "Udiv 2 0 1", "Movz 2 0", WRONG),
    "transitive": ("sorted", "CsetLo 0", "CsetEq 0", WRONG),
    "increment": ("bump", "Csel 1 0 1 0 0 0 2", "Csel 1 0 0 0 0 0 2", WRONG),
    "predicate": ("different", "Csel 1 0 1 0 31 31 0", "Csel 1 0 1 0 31 31 3", WRONG),
    "bias": ("after", "Addi 10 0 6", "Addi 10 0 7", WRONG),
    "wrap": ("lower", "Sub 10 0 1", "Add 10 0 1", WRONG),
    "guard": ("nonzero", "Udiv 0 0 1", "Udiv 0 1 0", WRONG),
    "width": ("region", "Movw 0 0 0 0 0", "Movw 1 0 0 0 0", WRONG),
    "halfword": ("fixed", "Movw 1 0 0 1 1145", "Movw 1 0 0 2 1145", WRONG),
}
RANGES = {
    "index": {1: "v_limit <= 256"},
    "index_edge": {1: "v_limit <= 257"},
    "within": {1: "1 <= v_d"},
    "within_edge": {1: "1 <= v_d"},
    "sorted": {1: "v_a < v_b", 2: "1 <= v_b"},
    "clamped": {1: "v_bound <= 255"},
    "equal": {1: "v_y <= 255"},
    "lower": {0: "v_x <= 511", 1: "256 <= v_base"},
    "after": {0: "v_x <= 4095", 1: "v_bound <= 249"},
    "nonzero": {1: "1 <= v_y"},
    "bucket": {0: "v_x <= 255", 1: "256 <= v_min"},
    "bump": {1: "v_limit <= 256"},
    "different": {1: "v_limit <= 255"},
    "region": {0: r"1099511627520 <= v_x /\ v_x <= 1099511627775"},
    "region_edge": {0: r"1099511627520 <= v_x /\ v_x <= 1099511627776"},
    "fixed": {0: r"18446744073634512888 <= v_x /\ v_x <= 18446744073634512888"},
}


def source(root, name):
    text = (root / "examples/decisions" / (name + ".pel")).read_text()
    return text.replace("fn " + name + "(", "fn main(")


def edits(s, settings):
    changes = {}
    for name, (old, wrong) in EDGES.items():
        app = s.work / ("decisions-edit-" + name)
        app.mkdir()
        (app / "pel.toml").write_text('path = "driver"\nexact = true\ntarget = "function"\n')
        main, build = app / "main.pel", app / "build"
        observations = changes[name] = {}
        for step, target in [("initial", name), ("wider", name + "_edge"), ("stale", name + "_edge"), ("restore", name)]:
            text = source(s.share, target)
            bad = step == "stale"
            main.write_text(text.replace(old, wrong) if bad else text)
            s.run(s.pel, "build", app, env=settings, name="decisions " + step + " " + name, reject=WRONG if bad else None)
            if bad:
                observations[step] = sha(main)
                continue
            observations[step] = dict(source=sha(main), bound=sha(build / "main_ranges.holproof"),
                                      body=sha(build / "main_body.holproof"), machine=sha(build / "program.bin"))
            if step == "wider":
                reply = s.run(sys.executable, "-IB", s.share / "hol/checkall.py", "--go", s.bin / "pel-check",
                              "--py", "all", "--jobs", "1", "--log", app / "replay",
                              "--image", build / "program.holproof", "program_machine", build / "program.bin",
                              build, name="decisions replay " + name).decode().strip().splitlines()[-1]
                check_replay(name, reply, "all")
                observations["replay"] = reply
    return changes


def decisions(s):
    settings = dict(PEL_OPT="guided", PEL_FACTS="1", PEL_FAST="1", PEL_NO_DIAGNOSE="1",
                    PEL_CACHE=str(s.work / "decisions-cache"))
    policy = ROOT / "hol/clients/decisions.policy"
    app, _, _, first = s.component("decisions", "decisions", policy=policy, env=dict(settings, PEL_FACTS="0"))
    plain = capture(app, "decisions")
    builds = []
    for i, enabled in enumerate(GUIDE["SWITCHES"]):
        kit = s.work / f"decisions-kit-{i}"
        report = json.loads(s.run(s.pel, "build", "--lib", app, "--policy", policy, "-o", kit,
                                  "--jobs", "2", "--json", name=f"decisions build {i}",
                                  env=dict(settings, PEL_FACTS=str(enabled))))
        require(report["verified"] is True and report["policy_sha256"] == sha(policy), "unapproved decisions build")
        if not enabled:
            require(all(GUIDE["facts"](p).keys() == {"face"} for p in GUIDE["folders"](app).values()),
                    "stale range proof")
        builds.append(dict(enabled=enabled, code=report["body_sha256"], work=report["proof_work"]))
    data, roots, _, _ = record_project(s, app, kit, policy, dict(code=report["body_sha256"]), "decisions", "decisions",
                                        whole=True, slices=True)
    return dict(data, baseline=first["code"], before=plain, after=capture(app, "decisions"), builds=builds,
                facts={k: GUIDE["facts"](p) for k, p in roots.items()}, edits=edits(s, settings),
                changes=RECORD["reject_instructions"](s, roots, "decisions", CHANGES))


def valid_hash(x):
    return isinstance(x, str) and len(x) == 64 and x != "0" * 64 and all(c in "0123456789abcdef" for c in x)


def check_images(data, units):
    sizes = []
    images = []
    for phase, hashes in (("before", "baseline"), ("after", "code")):
        sizes.append(0)
        words = {}
        for symbol, image in data[phase].items():
            raw = bytes.fromhex(image)
            require(len(raw) % 4 == 0 and raw[-4:] == bytes.fromhex("c0035fd6")
                    and digest(raw) == data[hashes][symbol] and (phase == "before" or units[symbol]["image"][0] == len(raw)),
                    "unbound return code " + symbol)
            words[symbol.removeprefix("decisions_")] = [
                int.from_bytes(raw[j:j+4], "little") for j in range(0, len(raw) - 4, 4)]
            sizes[-1] += len(raw)
        images.append(words)
    before, after = images
    edges = {n + "_edge" for n in EDGES}
    require({n for n in RANGES if before[n] == after[n]} == edges
            and 0xd3401c02 in after["index_edge"] and 0x9ac10802 in after["within_edge"]
            and after["region_edge"] == [0xd348fc00], "lost a boundary operation")
    conditional = {"index": 0x9a8023e0, "clamped": 0x9a802020, "equal": 0x9a9f0000, "within": 0x9a9f37e0,
                   "bump": 0x9a802400, "different": 0x9a9f07e0, "sorted": 0x9a9f27e0}
    require(all(after[k] == [0xeb00003f if k == "sorted" else 0xeb01001f, v] for k, v in conditional.items())
            and after["fixed"] == [0x92a08f20] and after["region"] == [0x12800000]
            and after["bucket"] == [] and after["nonzero"] == [0x9ac10800]
            and after["after"] == [0x9100180a, 0xd348fc0b, 0xeb00003f, 0x9a8b2140]
            and after["lower"] == [0xcb01000a, 0xeb01001f, 0x9a9f2140]
            and all(len(after[k]) <= len(before[k]) for k in RANGES)
            and sizes[1] < sizes[0], "unexpected conditional code")
    return sizes


def check_edits(root, data, units):
    require(data["edits"].keys() == EDGES.keys(), "incomplete decision edits")
    for name, (old, new) in EDGES.items():
        log = data["edits"][name]
        check_replay(name, log["replay"], "all")
        require(log.keys() == {"initial", "wider", "restore", "stale", "replay"}
                and log["initial"]["body"] == units["decisions_" + name]["proofs"]["main_body"]
                and log["initial"] == log["restore"] and log["initial"]["machine"] != log["wider"]["machine"]
                and log["initial"]["bound"] != log["wider"]["bound"] and log["initial"]["body"] != log["wider"]["body"],
                "stale decision edit")
        for step, target in (("initial", name), ("wider", name + "_edge")):
            event = log[step]
            symbol = "decisions_" + target
            text = source(root, target)
            require(event.keys() == {"source", "bound", "body", "machine"} and all(map(valid_hash, event.values()))
                    and event["source"] == digest(text.encode()) and event["machine"] == data["code"][symbol]
                    and event["bound"] == data["facts"][symbol]["proof"], "unverified decision edit " + target)
        require(text.count(old) == 1 and log["stale"] == digest(text.replace(old, new).encode()),
                "wrong rejection case")


def checked(root, data):
    _, entries, units, _, evidence = RECORD["checked_record_proofs"](
        root, data, "decisions", "decisions", len(RANGES), whole=True, scalar=True)
    require(entries.keys() == {"decisions_" + name for name in RANGES}
            and all(data[tag].keys() == units.keys() for tag in ("facts", "before", "after", "baseline", "code"))
            and data["translations"] > 0, "incomplete decision facts")
    amount = sum(GUIDE["check_ranges"](s, data["facts"][s], unit["proofs"], RANGES[s.removeprefix("decisions_")])
                 for s, unit in units.items())
    sizes = check_images(data, units)
    hits = GUIDE["check_switches"](data, units)
    check_edits(root, data, units)
    changes = data["changes"]
    require(changes.keys() == CHANGES.keys() and all(map(valid_hash, changes.values()))
            and len(set(changes.values())) == len(changes)
            and all(changes[k] != units["decisions_" + op]["proofs"]["main_code"] for k, (op, *_) in CHANGES.items()),
            "unchallenged decision code")
    return dict(policy=data["policy_sha256"], proofs=evidence, independent=data["independent"], facts=amount,
                before=sizes[0], after=sizes[1], hits=hits, exports=len(entries), rejections=len(EDGES) + len(CHANGES))


def release_decisions(root, system, logs):
    data = system["decisions"]
    result = checked(root, data)
    commands = [c for c in system["commands"] if c["phase"] == "decisions"]
    steps = ["build decisions", "replay decisions functions",
             *(f"decisions build {i}" for i in range(len(GUIDE["SWITCHES"]))),
             *("decisions " + k + " " + name for k in ("initial", "wider", "restore", "replay") for name in EDGES),
             *("decisions code " + k for k in CHANGES)]
    rejects = [("decisions stale " + n, WRONG) for n in EDGES] + [
        ("decisions reject " + k, reason) for k, (*_, reason) in CHANGES.items()]
    require(all(c["status"] == int("rejection" in c) for c in commands)
            and all(sum(c["name"] == k and c["status"] == 0 for c in commands) == 1 for k in steps)
            and sorted((c["name"], c["rejection"]) for c in commands if "rejection" in c) == sorted(rejects),
            "missing decision check")
    guests = [(i, r) for i, r in enumerate(system["linux_receivers"]) if r["name"] == "decisions" and r["phase"] == "decisions"]
    linked = [item["sha256"] for item in data["linked"]]
    require(len(guests) == 1 and {"decisions-host", "decisions-host-rust"} <= set(system["linux"])
            and len(set(linked)) == 4 and all(map(valid_hash, linked))
            and sorted(x["platform"] for x in data["linked"]) == ["linux-arm64"] * 2 + ["macos-arm64"] * 2
            and all(r["policy_sha256"] == result["policy"] and r["images"] == linked and r["linked"] == 4
                    and r["exports"] == len(RANGES) and f"PEL LINUX CHECKED /libraries-{i} 4" in logs.splitlines()
                    for i, r in guests), "missing decision link")
    return result
