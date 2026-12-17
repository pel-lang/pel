import hashlib
import json
import os
from pathlib import Path
import re
import runpy

ROOT = Path(__file__).resolve().parents[1]
SWITCHES = (1, 1, 0, 1)
EXPECTED = {
    "bucket": [r"512 <= v_x /\ v_x <= 767"],
    "edge": ["v_x <= 256"],
    "narrow": [],
    "offset": [r"4 <= v_x /\ v_x <= 67", "v_base <= 4095"],
    "ordered": ["v_x < v_d", "v_pivot < v_d", "1 <= v_d"],
    "quotient": ["v_x <= 1023", "1024 <= v_d"],
    "select": ["v_x <= 31", "v_y <= 31"],
    "split": ["v_x <= 255"],
    "stride": ["v_x <= 203", "v_y <= 31"],
}
REJECT = "the postcondition does not follow at the return"
DENIED = {"guidance wrong bound": "arith cannot prove this", "guidance false claim": REJECT, "guidance stale code": REJECT}
STEPS = ("initial", "repeat", "library", "trace", "source", "wider", "restore")


def require(ok, why):
    if not ok:
        raise ValueError(why)


def digest(blob):
    return hashlib.sha256(blob).hexdigest()


def sha(path):
    return digest(path.read_bytes())


def folders(app):
    return {p.parent.name: p for p in sorted(app.glob("build/library-1/*/*/build"))}


def bodies(app):
    return {"guidance_" + n: (p / "program.bin").read_bytes().hex() for n, p in folders(app).items()}


def uses(folder, name):
    return [Path(x).stem for x in (folder / (name + ".uses")).read_text().splitlines()]


def facts(folder):
    result = dict(face=(folder / "main_face.thy").read_text())
    bound = folder / "main_ranges.thy"
    present = bound.is_file()
    for item in ("main_code", "main_body", "program"):
        require(("main_ranges" in uses(folder, item)) == present, "wrong proof dependency " + item)
    if not present:
        require(not any((folder / ("main_ranges." + ext)).exists() for ext in ("lib", "holproof", "uses")),
                "unreferenced range certificate survived")
        return result
    trace = folder / "main_ranges.holproof"
    require("main_face" in uses(folder, "main_ranges") and "main_body" not in uses(folder, "main_ranges"),
            "a range fact cannot depend on its own implementation")
    return dict(result, script=bound.read_text(), proof=sha(trace),
                closed=[x for x in trace.read_text().splitlines() if x.startswith("lemma ")],
                exports=[x for x in bound.with_suffix(".lib").read_text().splitlines() if x.startswith("fact ")])


def invalidations(s):
    app = s.work / "guidance-edit"
    app.mkdir()
    (app / "pel.toml").write_text('path = "driver"\nexact = true\ntarget = "function"\n')
    src = (s.share / "examples/guidance/split.pel").read_text().replace("fn split(", "fn main(")
    main = app / "main.pel"
    main.write_text(src)
    build = app / "build"
    settings = dict(PEL_OPT="guided", PEL_FAST="1", PEL_NO_DIAGNOSE="1")
    reports = {}
    for step in STEPS:
        if step in ("library", "trace", "source"):
            extension = {"library": "lib", "trace": "holproof", "source": "thy"}[step]
            path = build / ("main_ranges." + extension)
            saved = path.stat()
            old = path.read_bytes()
            delta = old.replace(b"pel_main_bound_0_", b"pel_main_bound_1_", 1)
            require(delta != old and len(delta) == len(old), "no fact binding to alter")
            path.write_bytes(delta)
            os.utime(path, ns=(saved.st_atime_ns, saved.st_mtime_ns))
        if step in ("wider", "restore"):
            main.write_text(src.replace("258", "259") if step == "wider" else src)
        s.run(s.pel, "build", app, env=settings, name="guidance edit " + step)
        reports[step] = dict(source=sha(main), theory=sha(build / "main_ranges.thy"), library=sha(build / "main_ranges.lib"),
                             proof=sha(build / "main_ranges.holproof"), body=sha(build / "main_body.holproof"),
                             machine=(build / "program.bin").read_bytes().hex())
    path = s.work / "wrong-bound.thy"
    path.write_text((build / "main_ranges.thy").read_text().replace("v_x <= 255", "v_x <= 254"))
    deps = [arg for lib in (build / "main_ranges.uses").read_text().splitlines() for arg in ("--use", lib)]
    s.run(s.bin / "pel-prover", *deps, path, "--export", path.with_suffix(".holproof"),
          name="guidance wrong bound", reject=DENIED["guidance wrong bound"])
    main.write_text(src.replace("x + 3 <= 258", "x <= 256").replace("ensures r == x % 256", "ensures r == x"))
    s.run(s.pel, "build", app, env=settings, name="guidance false claim", reject=REJECT)
    main.write_text(src.replace("258", "259").replace("return x % 256;", "return x;"))
    s.run(s.pel, "build", app, env=settings, name="guidance stale code", reject=REJECT)
    return reports


def guidance(s):
    policy = ROOT / "hol/clients/guidance.policy"
    settings = dict(PEL_OPT="guided", PEL_FACTS="0", PEL_CACHE=str(s.work / "guidance-cache"))
    app, _, _, first = s.component("guidance", "guidance", policy=policy, env=settings)
    plain = bodies(app)
    require(all(facts(folder).keys() == {"face"} for folder in folders(app).values()), "unexpected input facts")
    builds = []
    for i, enabled in enumerate(SWITCHES):
        kit = s.work / f"guidance-kit-{i}"
        report = json.loads(s.run(s.pel, "build", "--lib", app, "--policy", policy, "-o", kit,
                                  "--jobs", "2", "--json", name=f"guidance build {i}",
                                  env=dict(settings, PEL_FACTS=str(enabled))))
        require(report["verified"] is True and report["policy_sha256"] == sha(policy), "unapproved guided build")
        for n, folder in folders(app).items():
            require(("proof" in facts(folder)) == bool(enabled and EXPECTED[n]), "unexpected facts on " + n)
        builds.append(dict(enabled=enabled, code=report["body_sha256"], work=report["proof_work"]))
    data, roots, _, _ = record_project(s, app, kit, policy, dict(code=report["body_sha256"]), "guidance", "guidance",
                                        whole=True, slices=True)
    return dict(data, baseline=first["code"], plain=plain, optimized=bodies(app), builds=builds,
                ranges={k: facts(p) for k, p in roots.items()}, edits=invalidations(s))


def check_ranges(name, data, proofs, expected=None):
    if expected is None:
        expected = dict(enumerate(EXPECTED[name]))
    if not expected:
        require(data.keys() == {"face"} and "main_ranges" not in proofs, "postconditions leaked into optimization")
        return 0
    require(data.keys() == {"face", "script", "proof", "exports", "closed"}
            and data["proof"] == proofs["main_ranges"], "unbound range trace " + name)
    found = {}
    statements = [s for s in data["script"].splitlines() if s.startswith("theorem ")]
    for line, fact, lemma in zip(statements, data["exports"], data["closed"], strict=True):
        match = re.fullmatch(r"theorem (pel_main_bound_([0-7])_([a-f0-9]{64})): (! .* ==> (.*))", line)
        require(match, "bad input range statement")
        label, reg, key, claim, consequence = match.groups()
        require(digest((data["face"] + "\n" + claim).encode()) == key and int(reg) not in found
                and claim.count("==>") == 1 and ". pel_main_requires " in claim and "pel_main_ensures" not in claim
                and re.fullmatch(rf"fact {label} false [0-9]+", fact)
                and re.fullmatch(rf"lemma {label} 0 [0-9]+", lemma), "wrong fact binding " + name)
        found[int(reg)] = consequence
    require(found == expected, "wrong input ranges " + name)
    return len(found)


def check_code(data):
    before, after = {}, {}
    for table, hashes, output in (("plain", "baseline", before), ("optimized", "code", after)):
        require(data[table].keys() == data[hashes].keys() == data["code"].keys(), "incomplete code comparison")
        for symbol, value in data[table].items():
            blob = bytes.fromhex(value)
            require(len(blob) % 4 == 0 and digest(blob) == data[hashes][symbol], "wrong ARM64 code " + symbol)
            words = [int.from_bytes(blob[i:i+4], "little") for i in range(0, len(blob), 4)]
            require(words and words[-1] == 0xd65f03c0, "missing return " + symbol)
            output[symbol.removeprefix("guidance_")] = words[:-1]
    require(before.keys() == after.keys() == EXPECTED.keys(), "incomplete functions")
    require(before["split"] == before["edge"] == before["narrow"] == after["edge"] == after["narrow"] == [0xd3401c00]
            and after["split"] == [] and before["quotient"] == [0x9ac10800] and before["ordered"] == [0x9ac20800]
            and after["quotient"] == after["ordered"] == [0xd2800000] and before["bucket"] == [0xd348fc00]
            and after["bucket"] == [0xd2800040], "unexpected scalar folding")
    for name, mask in (("offset", 0xd340156b), ("stride", 0xd340254a)):
        require(before[name][-2] == mask and after[name] == before[name][:-2] + before[name][-1:],
                "unexpected arithmetic shortcut " + name)
    require(before["select"][-1] == 0xd3401080 and after["select"] == before["select"][:-1] + [0xaa0403e0],
            "unexpected branch shortcut")
    return [sum((len(body) + 1) * 4 for body in group.values()) for group in (before, after)]


def check_switches(data, units):
    previous = 0
    hits = []
    for enabled, run in zip(SWITCHES, data["builds"], strict=True):
        require(type(run["enabled"]) is int and run["enabled"] == enabled
                and run["code"] == data["code" if enabled else "baseline"] and run["work"].keys() == units.keys(),
                "unstable guidance build")
        count = 0
        for symbol, work in run["work"].items():
            inventory = set(units[symbol]["proofs"])
            ranges = "main_ranges" in inventory
            if not enabled:
                inventory.discard("main_ranges")
            changed = {"main_body", "main_code", "main_facts", "program"} if ranges and enabled != previous else set()
            if changed and enabled:
                if data["code"][symbol] == data["baseline"][symbol]:
                    changed = {"main_facts"}
                changed.add("main_ranges")
            require(work["regenerated"] == sorted(changed) and work["reused"] == sorted(inventory - changed)
                    and type(work["bytes"]) is int and work["bytes"] > 0, "unexpected reuse " + symbol)
            count += len(work["reused"])
        hits.append(count)
        previous = enabled
    return hits


def check_edits(root, edits):
    require(edits.keys() == set(STEPS), "incomplete repair sequence")
    src = (root / "examples/guidance/split.pel").read_text().replace("fn split(", "fn main(")
    first = edits["initial"]
    require(first.keys() == {"source", "theory", "library", "proof", "body", "machine"}
            and first["machine"] == "c0035fd6" and first["source"] == digest(src.encode()), "wrong source or result")
    wide = edits["wider"]
    require(wide.keys() == first.keys() and wide["source"] == digest(src.replace("258", "259").encode())
            and wide["machine"] == "001c40d3c0035fd6" and all(wide[k] != first[k] for k in first),
            "stale optimization after weakening the input condition")
    for row in (first, wide):
        require(all(re.fullmatch("[0-9a-f]{64}", row[k]) and row[k] != "0"*64 for k in row.keys() - {"machine"}),
                "invalid proof artifact")
    require(all(row == first for step, row in edits.items() if step != "wider"), "incorrect proof repair")


def release_guidance(root, system, logs):
    data = system["guidance"]
    commands = [c for c in system["commands"] if c["phase"] == "guidance"]
    wanted = ["build guidance", "replay guidance functions"] + [f"guidance build {i}" for i in range(len(SWITCHES))]
    wanted.extend("guidance edit " + k for k in STEPS)
    require(all(sum(c["name"] == k and c["status"] == 0 for c in commands) == 1 for k in wanted)
            and all(c["status"] == int("rejection" in c) for c in commands)
            and [(c["name"], c["rejection"]) for c in commands if "rejection" in c] == list(DENIED.items()),
            "missing guidance checks")
    check = runpy.run_path(str(root / "hol/fieldcheck.py"))["checked_record_proofs"]
    raw, entries, units, sizes, evidence = check(root, data, "guidance", "guidance", 9, whole=True, scalar=True)
    require(data["ranges"].keys() == entries.keys() and data["translations"] > 0, "missing input proofs")
    amount = sum(check_ranges(symbol.removeprefix("guidance_"), data["ranges"][symbol], unit["proofs"])
                 for symbol, unit in units.items())
    before, after = check_code(data)
    require(all(len(data["optimized"][symbol]) == 2 * unit["image"][0] for symbol, unit in units.items()),
            "different code size from replay")
    hits = check_switches(data, units)
    check_edits(root, data["edits"])
    guests = [(i, r) for i, r in enumerate(system["linux_receivers"]) if r["name"] == "guidance" and r["phase"] == "guidance"]
    linked = [item["sha256"] for item in data["linked"]]
    require(len(guests) == 1 and {"guidance-host", "guidance-host-rust"} <= set(system["linux"])
            and len(set(linked)) == 4 and all(re.fullmatch("[a-f0-9]{64}", h) and h != "0"*64 for h in linked)
            and sorted(x["platform"] for x in data["linked"]) == ["linux-arm64"]*2 + ["macos-arm64"]*2
            and all(r["policy_sha256"] == digest(raw) and r["images"] == linked and r["linked"] == 4
                    and r["exports"] == len(entries) and f"PEL LINUX CHECKED /libraries-{i} 4" in logs.splitlines()
                    for i, r in guests), "incomplete guided replay")
    return dict(before=before, after=after, exports=len(entries), facts=amount, hits=hits, policy=digest(raw),
                evidence=evidence, independent=data["independent"], linked=len(linked), translations=data["translations"])
