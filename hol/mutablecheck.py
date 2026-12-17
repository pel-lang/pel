import json
from pathlib import Path
import re
import runpy

ROOT = Path(__file__).resolve().parents[1]
spans = runpy.run_path(str(ROOT / "hol/windowcheck.py"))
PROJECTS, APPROVAL, sources, capture = (spans[k] for k in ("PROJECTS", "APPROVAL", "sources", "capture"))
guide, require, digest, sha, facts, uses = (spans[k] for k in ("guide", "require", "digest", "sha", "facts", "uses"))
SWITCHES = ("memory", "memory", "1", "memory")
WRITES = {
    "nested": dict(set_value=2, set_id=4, set_kind=1),
    "records": dict(write_stamp=8, write_sample=2, write_count=4),
}
PERMISSION = "!r i. i < r 1 ==> pel_main_writes r (r 0 + i)"
EMPTY = r"(\(r:num -> num) (h:num -> num) p. r 0 <= p /\ p < r 0 + r 1 /\ r 0 + 0 <= p /\ p < r 0 + 0)"


def application(s, name):
    tag = "mutable-" + name
    source = s.work / (tag + "-source")
    source.mkdir()
    for path, content in sources(s.share, name).items():
        (source / path).write_bytes(content)
    policy = ROOT / ("hol/clients/" + APPROVAL[name] + ".policy")
    env = dict(PEL_OPT="guided", PEL_FACTS="1", PEL_CACHE=str(s.work / "mutable-cache"))
    app, _, _, baseline = s.component(PROJECTS[name], name, policy=policy, tag=tag, source=source, env=env)
    before = capture(app, name)
    original = {op: facts(folder) for op, folder in guide["folders"](app).items()}
    builds = []
    for i, mode in enumerate(SWITCHES):
        kit = s.work / (tag + "-" + str(i))
        report = json.loads(s.run(s.pel, "build", "--lib", app, "--policy", policy, "-o", kit,
                                  "--jobs", "2", "--json", name=f"{tag} switch {i}",
                                  env=dict(env, PEL_FACTS=mode)))
        require(report["verified"] is True and report["policy_sha256"] == sha(policy), "wrong write approval")
        for op, folder in guide["folders"](app).items():
            certificate = facts(folder)
            expected = mode == "memory" and op in WRITES[name]
            merged = expected and WRITES[name][op] > 1
            body = uses(folder, "main_body")
            require((PERMISSION in certificate.get("script", "")) == expected
                    and ("writesteps" in body) == merged
                    and (not expected or not {"withinsteps", "windowsteps"}.intersection(body))
                    and (expected or certificate == original[op]), "incorrect write dependency " + op)
        builds.append(dict(mode=mode, code=report["body_sha256"], work=report["proof_work"]))
    data, roots, _, _ = record_project(s, app, kit, policy, dict(code=report["body_sha256"]), name, tag,
                                       whole=True, slices=True, approval=APPROVAL[name])
    if name == "records":
        folder = roots["records_write_stamp"]
        script = facts(folder)["script"]
        for problem, bad in (("offset", PERMISSION.replace(" + i)", " + i + 1)")),
                             ("length", PERMISSION.replace("r 1", "r 2"))):
            claim = s.work / ("write-" + problem + ".thy")
            claim.write_text(script.replace(PERMISSION, bad))
            require(claim.read_text() != script, "missing write claim")
            deps = [arg for lib in (folder / "main_ranges.uses").read_text().splitlines() for arg in ("--use", lib)]
            s.run(s.bin / "pel-prover", *deps, claim, "--export", claim.with_suffix(".holproof"),
                  reject="arith cannot prove this", name="write false " + problem)
    return dict(data, before=before, after=capture(app, name), baseline=baseline["code"], builds=builds,
                original=original, bounds={symbol: facts(b) for symbol, b in roots.items()},
                sources={p: digest(blob) for p, blob in sources(s.share, name).items()})


def mutable(s):
    return {name: application(s, name) for name in PROJECTS}


def stores(code):
    require(len(code) % 4 == 0 and code[-4:] == bytes.fromhex("c0035fd6"), "invalid function extent")
    words = [int.from_bytes(code[i:i+4], "little") for i in range(0, len(code), 4)]
    require(not spans["load_widths"](code), "unexpected load from a write-only input")
    return [(1 << (word >> 30), (word >> 5) & 31) for word in words if word & 0x3fe0fc00 == 0x38206800]


def check_permission(entry, proof, original):
    require(entry["proof"] == proof and re.fullmatch("[a-f0-9]{64}", proof) and entry["face"] == original["face"]
            and "pel_main_writes " in entry["face"] and "pel_main_ensures " not in entry["script"],
            "unbound write theorem")
    key = digest((entry["face"] + "\n" + PERMISSION).encode())
    label = "pel_main_bound_write_0_" + key
    lines = [s for s in entry["script"].splitlines() if s.startswith("theorem ")]
    require(lines == [s for s in original.get("script", "").splitlines() if s.startswith("theorem ")]
            + [f"theorem {label}: {PERMISSION}"] and len(lines) == len(entry["exports"]) == len(entry["closed"]),
            "invalid write permission")
    for line, export, closed in zip(lines, entry["exports"], entry["closed"], strict=True):
        name = line.split(":")[0].split()[1]
        require(re.fullmatch(rf"fact {re.escape(name)} false [0-9]+", export)
                and re.fullmatch(rf"lemma {re.escape(name)} 0 [0-9]+", closed), "open or unrelated permission")


def check_builds(name, data, units):
    hits = []
    previous = "1"
    for mode, run in zip(SWITCHES, data["builds"], strict=True):
        require(run["mode"] == mode and run["work"].keys() == units.keys()
                and run["code"] == data["code" if mode == "memory" else "baseline"], "stale write after change")
        count = 0
        for symbol, cost in run["work"].items():
            op = symbol.removeprefix(name + "_")
            inventory = set(units[symbol]["proofs"])
            if mode == "1" and "script" not in data["original"][op]:
                inventory.discard("main_ranges")
            renewed = set()
            if op in WRITES[name] and mode != previous:
                renewed = {"main_body", "main_facts"}
                if WRITES[name][op] > 1 or mode == "1":
                    renewed.update(("main_code", "program"))
                if "main_ranges" in inventory:
                    renewed.add("main_ranges")
            require(cost["reused"] == sorted(inventory - renewed) and cost["regenerated"] == sorted(renewed)
                    and type(cost["bytes"]) is int and cost["bytes"] > 0, "wrong store proof inventory " + symbol)
            count += len(cost["reused"])
        hits.append(count)
        previous = mode
    return hits


def check_app(root, name, data):
    check = runpy.run_path(str(root / "hol/fieldcheck.py"))["checked_record_proofs"]
    _, entries, units, _, evidence = check(root, data, name, PROJECTS[name], 6, whole=True, slices=True,
                                          approval=APPROVAL[name])
    require(data["sources"] == {k: digest(blob) for k, blob in sources(root, name).items()}
            and all(data[k].keys() == entries.keys() for k in ("before", "after", "bounds", "baseline"))
            and {name + "_" + op for op in data["original"]} == entries.keys(), "changed write input")
    total = saving = merged = 0
    for symbol, entry in entries.items():
        op = symbol.removeprefix(name + "_")
        width = WRITES[name].get(op)
        source, target = (bytes.fromhex(data[k][symbol]) for k in ("before", "after"))
        require(entry["stack_bytes"] == 0 and digest(source) == data["baseline"][symbol]
                and digest(target) == data["code"][symbol] and len(target) == data["functions"][symbol]["bytes"],
                "detached write image " + symbol)
        proof = units[symbol]["proofs"].get("main_ranges")
        original = data["original"][op]
        spans["check_certificate"](original, original.get("proof"), spans["WIDTHS"][name].get(op), entry["read_window"])
        if width is None:
            require(source == target and original == data["bounds"][symbol] and original.get("proof") == proof,
                    "a write optimization changed a reader")
        else:
            check_permission(data["bounds"][symbol], proof, original)
            require(entry["parameters"][0] == "&mut [u8]" and entry["read_window"] == EMPTY
                    and stores(source) == [(1, 0)] * width and stores(target) == [(width, 0)],
                    "wrong store footprint " + symbol)
            flips = [i for i in range(0, len(target), 4)
                     if int.from_bytes(target[i:i+4], "little") & 0xfffffc00 == 0x5ac00800]
            require(len(flips) == int(op in ("write_count", "set_id")), "wrong store byte order")
            if width > 1:
                require(len(source) > len(target), "unmerged store " + symbol)
                saving += len(source) - len(target)
                merged += 1
            else:
                require(source == target, "one-byte store changed")
        total += len(source)
    return dict(before=total, after=total-saving, exports=len(entries), merged=merged, policy=data["policy_sha256"],
                hits=check_builds(name, data, units), independent=data["independent"], proofs=evidence)


def release_mutable(root, system, logs):
    results = {}
    images = set()
    commands = [c for c in system["commands"] if c["phase"] == "mutable"]
    records = system["mutable"]
    require(records.keys() == PROJECTS.keys() | {"elapsed_seconds"}
            and all(c["status"] == int("rejection" in c) for c in commands), "incomplete write checks")
    rejected = [(c["name"], c["rejection"]) for c in commands if "rejection" in c]
    require(sorted(rejected) == [("write false " + key, "arith cannot prove this") for key in ("length", "offset")],
            "missing write rejections")
    for name in PROJECTS:
        tag = "mutable-" + name
        data = records[name]
        result = results[name] = check_app(root, name, data)
        expected = [f"build {tag}", f"replay {tag} functions", *(f"{tag} switch {i}" for i in range(len(SWITCHES)))]
        require(all(sum(c["name"] == key and c["status"] == 0 for c in commands) == 1 for key in expected),
                "incomplete write builds " + name)
        guests = [(i, r) for i, r in enumerate(system["linux_receivers"])
                  if r["name"] == name and r["phase"] == "mutable"]
        linked = [item["sha256"] for item in data["linked"]]
        require(len(guests) == 1 and {tag + "-host", tag + "-host-rust"} <= set(system["linux"])
                and len(set(linked)) == 4 and all(re.fullmatch("[a-f0-9]{64}", h) and h != "0"*64 for h in linked)
                and sorted(x["platform"] for x in data["linked"]) == ["linux-arm64"]*2 + ["macos-arm64"]*2
                and not images.intersection(linked)
                and all(r["policy_sha256"] == result["policy"] and r["images"] == linked and r["linked"] == 4
                        and r["exports"] == result["exports"] and f"PEL LINUX CHECKED /libraries-{i} 4" in logs.splitlines()
                        for i, r in guests), "incomplete linked write replay " + name)
        images.update(linked)
    return results
