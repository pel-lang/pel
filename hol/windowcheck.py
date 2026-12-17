from pathlib import Path
import os
import json
import re
import runpy

ROOT = Path(__file__).resolve().parents[1]
PROJECTS = dict(nested="nested", records="recordlib")
RULES = {
    "read_stamp": "Reading::field(at,stamp)",
    "read_sample": "Reading::field(at,samples,index)",
    "read_count": "Frame::field(at,count)",
}
WIDTHS = {
    "nested": dict(get_value=2, get_id=4),
    "records": dict(read_stamp=8, read_sample=2, read_count=4),
}
APPROVAL = dict(nested="nested-lean", records="records-window")


def sources(root, name):
    project = root / "examples" / PROJECTS[name]
    files = {p.name: p.read_bytes() for p in project.iterdir() if p.suffix in (".pel", ".peli", ".toml", ".json")}
    if name == "records":
        config = json.loads(files["pel.lib.json"])
        config["read_windows"] = {op: [f"{op}.bytes[{RULES.get(op, '0..0')}]"] for op in config["exports"]}
        files["pel.toml"] = b'path = "driver"\nexact = true\n'
        files["pel.lib.json"] = (json.dumps(config, indent=2) + "\n").encode()
    return files


guide = runpy.run_path(str(ROOT / "hol/guidancecheck.py"))
require, digest, sha, facts, uses = (guide[k] for k in ("require", "digest", "sha", "facts", "uses"))
SWITCHES = (1, 1, 0, 1)
INTERVALS = dict(first="at+1..at+5", wider="at+1..at+6", restored="at+1..at+5",
                 shifted="at+2..at+6", narrow="at+1..at+4")
DENIED = "cannot prove a permitted read"
NEGATIVES = ("early", "incorrect", "padding", "sibling", "nested")


def capture(app, name):
    return {name + "_" + op: (folder / "program.bin").read_bytes().hex() for op, folder in guide["folders"](app).items()}


def application(s, name):
    tag = "span-" + name
    source = s.work / (tag + "-source")
    source.mkdir()
    for path, content in sources(s.share, name).items():
        (source / path).write_bytes(content)
    policy = ROOT / ("hol/clients/" + APPROVAL[name] + ".policy")
    env = dict(PEL_OPT="guided", PEL_FACTS="0", PEL_CACHE=str(s.work / "span-cache"))
    app, _, _, baseline = s.component(PROJECTS[name], name, policy=policy, tag=tag, source=source, env=env)
    before = capture(app, name)
    require(all(facts(p).keys() == {"face"} for p in guide["folders"](app).values()), "unexpected baseline facts")
    builds = []
    for i, enabled in enumerate(SWITCHES):
        kit = s.work / (tag + "-" + str(i))
        report = json.loads(s.run(s.pel, "build", "--lib", app, "--policy", policy, "-o", kit,
                                  "--jobs", "2", "--json", name=f"{tag} switch {i}",
                                  env=dict(env, PEL_FACTS=str(enabled))))
        require(report["verified"] is True and report["policy_sha256"] == sha(policy), "wrong span approval")
        for op, folder in guide["folders"](app).items():
            certificate = facts(folder)
            expect = enabled and op in WIDTHS[name]
            require(("bound_read_" in certificate.get("script", "")) == bool(expect)
                    and ("windowsteps" in uses(folder, "main_body")) == bool(expect)
                    and (enabled or certificate.keys() == {"face"}), "incorrect load dependency " + op)
        builds.append(dict(enabled=enabled, code=report["body_sha256"], work=report["proof_work"]))
    data, roots, _, _ = record_project(s, app, kit, policy, dict(code=report["body_sha256"]), name, tag,
                                       whole=True, slices=True, approval=APPROVAL[name])
    return dict(data, before=before, after=capture(app, name), baseline=baseline["code"], builds=builds,
                bounds={symbol: facts(b) for symbol, b in roots.items()},
                sources={p: digest(blob) for p, blob in sources(s.share, name).items()})


def manifest(interval):
    return f'path = "driver"\nexact = true\ntarget = "function"\nread_windows = ["main.bytes[{interval}]"]\n'


def changes(s):
    directory = s.work / "interval-edits"
    directory.mkdir()
    files = sources(s.share, "records")
    (directory / "main.pel").write_bytes(files["read_count.pel"].replace(b"fn read_count(", b"fn main("))
    (directory / "storage.peli").write_bytes(files["storage.peli"])
    config, out = directory / "pel.toml", directory / "build"
    env = dict(PEL_FAST="1", PEL_NO_DIAGNOSE="1", PEL_OPT="guided", PEL_CACHE=str(s.work / "span-cache"))
    edits = {}
    for step, interval in INTERVALS.items():
        config.write_text(manifest(interval))
        if not edits:
            times = config.stat()
        os.utime(config, ns=(times.st_atime_ns, times.st_mtime_ns))
        require(config.stat().st_mtime_ns == times.st_mtime_ns and config.stat().st_size == times.st_size,
                "wrong interval edit geometry")
        error = DENIED if step in ("shifted", "narrow") else None
        s.run(s.pel, "build", directory, env=env, reject=error, name="interval " + step)
        if error:
            s.run(s.pel, "report", directory, "--json", reject="no successful build receipt", name="interval report " + step)
            continue
        edits[step] = dict(manifest=sha(config), code=(out / "program.bin").read_bytes().hex(),
                           facts=facts(out), body=sha(out / "main_body.holproof"), linked=sha(out / "program.holproof"))
        if step == "first":
            script = (out / "main_ranges.thy").read_text()
            longer = s.work / "too-many-bytes.thy"
            longer.write_text(script.replace("j < 4 ==>", "j < 5 ==>"))
            require(longer.read_text() != script, "no span to change")
            deps = [arg for lib in (out / "main_ranges.uses").read_text().splitlines() for arg in ("--use", lib)]
            s.run(s.bin / "pel-prover", *deps, longer, "--export", longer.with_suffix(".holproof"), reject="arith cannot prove this", name="interval false lemma")
    invalid = runpy.run_path(str(ROOT / "hol/variantcheck.py"))["invalid_programs"]
    storage = (s.share / "examples/variants/storage.peli").read_text()
    for tag, files in invalid(storage):
        if tag in NEGATIVES:
            path = s.work / ("interval-variant-" + tag)
            path.mkdir()
            for key, text in files.items():
                (path / key).write_text(text)
            s.run(s.pel, "build", path, env=env, reject=DENIED, name="interval variant " + tag)
    return edits


def spans(s):
    result = dict(edits=changes(s))
    for name in PROJECTS:
        result[name] = application(s, name)
    return result


def load_widths(code):
    require(len(code) % 4 == 0 and code[-4:] == bytes.fromhex("c0035fd6"), "invalid function extent")
    words = [int.from_bytes(code[i:i+4], "little") for i in range(0, len(code), 4)]
    return [1 << (word >> 30) for word in words if word & 0x3fe0fc00 == 0x38606800]


def check_certificate(entry, proof, width, window):
    if proof is None:
        require(width is None and entry.keys() == {"face"}, "missing load certificate")
        return
    require(entry["proof"] == proof and re.fullmatch("[a-f0-9]{64}", proof), "unbound read proof")
    lines = [s for s in entry["script"].splitlines() if s.startswith("theorem ")]
    spans = []
    for line, export, closed in zip(lines, entry["exports"], entry["closed"], strict=True):
        match = re.fullmatch(r"theorem (pel_main_bound_(read_0_[1248]|[0-7])_([a-f0-9]{64})): (! .*)", line)
        require(match, "unknown input fact")
        label, slot, key, claim = match.groups()
        require("pel_main_requires " in claim and "pel_main_ensures" not in claim
                and digest((entry["face"] + "\n" + claim).encode()) == key
                and re.fullmatch(rf"fact {label} false [0-9]+", export) and re.fullmatch(rf"lemma {label} 0 [0-9]+", closed),
                "open or unrelated input fact")
        if slot.startswith("read_"):
            n = int(slot[-1])
            spans.append(n)
            require(claim.count("j < ") == 1 and f"j < {n} ==> {window} r h (r 0 + " in claim
                    and claim.endswith(" + j)") and "r 1 = sq_len s_" in claim, "unbound byte interval")
    require(spans == ([] if width is None else [width]) and lines, "wrong read width")


def check_builds(name, data, units):
    hits = []
    previous = 0
    for enabled, run in zip(SWITCHES, data["builds"], strict=True):
        require(run["enabled"] == enabled and run["work"].keys() == units.keys()
                and run["code"] == data["code" if enabled else "baseline"], "stale code after changing intervals")
        count = 0
        for symbol, cost in run["work"].items():
            inventory = set(units[symbol]["proofs"])
            ranges = "main_ranges" in inventory
            if not enabled:
                inventory.discard("main_ranges")
            renewed = set()
            if ranges and enabled != previous:
                renewed = {"main_body", "main_code", "main_facts", "program"}
                if enabled:
                    if data["baseline"][symbol] == data["code"][symbol]:
                        renewed = {"main_body", "main_facts"}
                    renewed.add("main_ranges")
            require(cost["reused"] == sorted(inventory - renewed) and cost["regenerated"] == sorted(renewed)
                    and type(cost["bytes"]) is int and cost["bytes"] > 0, "wrong load proof inventory " + symbol)
            count += len(cost["reused"])
        previous = enabled
        hits.append(count)
    return hits


def check_app(root, name, data):
    check = runpy.run_path(str(root / "hol/fieldcheck.py"))["checked_record_proofs"]
    _, entries, units, _, evidence = check(root, data, name, PROJECTS[name], 6, whole=True, slices=True,
                                          approval=APPROVAL[name])
    require(data["sources"] == {k: digest(blob) for k, blob in sources(root, name).items()}
            and all(data[k].keys() == entries.keys() for k in ("before", "after", "bounds", "baseline")),
            "changed span input")
    total = saving = 0
    for symbol, entry in entries.items():
        op = symbol.removeprefix(name + "_")
        width = WIDTHS[name].get(op)
        source, target = (bytes.fromhex(data[k][symbol]) for k in ("before", "after"))
        require(entry["stack_bytes"] == 0 and digest(source) == data["baseline"][symbol]
                and digest(target) == data["code"][symbol] and len(target) == data["functions"][symbol]["bytes"],
                "detached span image " + symbol)
        check_certificate(data["bounds"][symbol], units[symbol]["proofs"].get("main_ranges"), width, entry["read_window"])
        if width is None:
            require(source == target, "unexpectedly changed control " + symbol)
        else:
            require(load_widths(source) == [1] * width and load_widths(target) == [width]
                    and len(source) > len(target), "wrong access footprint " + symbol)
            require((bytes.fromhex("0008c05a") in target) == (op in ("read_count", "get_id")), "wrong byte order")
            saving += len(source) - len(target)
        total += len(source)
    return dict(before=total, after=total-saving, exports=len(entries), loads=len(WIDTHS[name]),
                policy=data["policy_sha256"], hits=check_builds(name, data, units), independent=data["independent"],
                proofs=evidence)


def check_edits(edits):
    require(edits.keys() == {"first", "wider", "restored"} and edits["first"] == edits["restored"],
            "did not restore original read proof")
    for name, record in edits.items():
        require(record["manifest"] == digest(manifest(INTERVALS[name]).encode()) and all(
            re.fullmatch("[a-f0-9]{64}", record[k]) for k in ("body", "linked")), "wrong read permission input")
    first, wider = edits["first"], edits["wider"]
    require(load_widths(bytes.fromhex(first["code"])) == [4] and load_widths(bytes.fromhex(wider["code"])) == [1]*4
            and first["body"] != wider["body"] and first["linked"] != wider["linked"]
            and "bound_read_0_4_" in first["facts"]["script"] and wider["facts"] == {"face": first["facts"]["face"]},
            "stale range after edit")


def release_spans(root, system, logs):
    results = {}
    images = set()
    commands = [c for c in system["commands"] if c["phase"] == "spans"]
    records = system["spans"]
    require(records.keys() == PROJECTS.keys() | {"edits", "elapsed_seconds"}
            and all(c["status"] == int("rejection" in c) for c in commands), "incomplete span checks")
    check_edits(records["edits"])
    expected = [("interval false lemma", "arith cannot prove this")]
    for step in ("shifted", "narrow"):
        expected.extend([("interval " + step, DENIED), ("interval report " + step, "no successful build receipt")])
    expected.extend(("interval variant " + n, DENIED) for n in NEGATIVES)
    rejected = [(c["name"], c["rejection"]) for c in commands if "rejection" in c]
    require(sorted(rejected) == sorted(expected), "missing span rejections")
    positive = ["interval " + step for step in records["edits"]]
    for name in PROJECTS:
        tag = "span-" + name
        data = records[name]
        result = results[name] = check_app(root, name, data)
        positive.extend([f"build {tag}", f"replay {tag} functions", *(f"{tag} switch {i}" for i in range(len(SWITCHES)))])
        guests = [(i, r) for i, r in enumerate(system["linux_receivers"]) if r["name"] == name and r["phase"] == "spans"]
        linked = [item["sha256"] for item in data["linked"]]
        require(len(guests) == 1 and {tag + "-host", tag + "-host-rust"} <= set(system["linux"])
                and len(set(linked)) == 4 and all(re.fullmatch("[a-f0-9]{64}", h) and h != "0"*64 for h in linked)
                and sorted(x["platform"] for x in data["linked"]) == ["linux-arm64"]*2 + ["macos-arm64"]*2
                and not images.intersection(linked)
                and all(r["policy_sha256"] == result["policy"] and r["images"] == linked and r["linked"] == 4
                        and r["exports"] == result["exports"] and f"PEL LINUX CHECKED /libraries-{i} 4" in logs.splitlines()
                        for i, r in guests), "incomplete linked replay " + name)
        images.update(linked)
    require(all(sum(c["name"] == key and c["status"] == 0 for c in commands) == 1 for key in positive),
            "incomplete span builds")
    return results
