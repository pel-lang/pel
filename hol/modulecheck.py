import hashlib
import json
from pathlib import Path
import re
import runpy
import sys


ROOT = Path(__file__).resolve().parents[1]
CLIENTS = ROOT / "hol/clients"
loop = runpy.run_path(str(ROOT / "hol/devloop.py"))
require = loop["require"]
sha = loop["sha"]
replaced = loop["replaced"]
check_replay = loop["budgeting"]["check_replay"]
LIBRARIES = {"stackread": ("top", "partread", "partview", 23936),
             "ringread": ("slot", "partview", "partread", 47872)}
MODULES = ("vocab_parts", "vocab_split", "vocab_sequence")
REJECT = {
    "bad_step": "the proof fn after_cut could not be proved from its body",
    "bad_definition": "the proof fn rejoin could not be proved from its body",
    "bad_lemma": "the proof fn after_cut could not be proved from its body",
    "bad_contract": "what peek__pel_u8 requires does not follow",
    "bad_callee": "the postcondition does not follow at the return",
    "cycle": "vocabulary files use each other in a circle",
}


def expected_reads(bits):
    return {"vocab_split": "spec_tail_part_def", "vocab_sequence": "lemma_rejoin",
            "main_body": "lemma_after_cut", f"peek__pel_u{bits}_body": "lemma_after_cut"}


def names(library):
    return {library + "_" + LIBRARIES[library][0] + width: width for width in ("8", "64")}


def verify_bindings(s, roots, tag, functions, code):
    script = s.share / "hol/checkall.py"
    logs = s.work / ("check-" + tag)
    flags = [k for p in roots.values() for k in ("--image", p / "program.holproof", "program_machine", p / p.parent.name)]
    text = s.run(sys.executable, "-IB", script, "--go", s.bin / "pel-check", "--py", "all",
                 "--jobs", "2", "--log", logs, *flags, *roots.values(), name="replay " + tag)
    line = text.decode().strip().splitlines()[-1]
    check_replay(tag, line, "all")
    return line, proof_sets(script, logs, roots, functions, code)


def evidence(s, library, app, kit, policy, tag):
    hosts = s.link(CLIENTS / (library + ".c"), kit, library, tag + "-host", CLIENTS / (library + ".rs"))
    result = s.verify(kit, policy, hosts)
    code = result["body_sha256"]
    roots = {library + "_" + p.parent.name: p for p in sorted(app.glob("build/library-1/*/*/build"))}
    require(names(library).keys() == code.keys() == roots.keys() and result["abi"] == "arm64-registers-1",
            "unexpected partition functions")
    functions = {}
    for symbol, bits in names(library).items():
        folder = roots[symbol]
        artifact = loop["artifact"](folder.parent, shape="arm64")
        require(artifact["code"] == {"arm64-function": code[symbol]}, "wrong function bytes")
        reads = {}
        for stem, key in expected_reads(bits).items():
            deps = (folder / (stem + ".lib")).read_text()
            found = re.findall(r"^read f " + re.escape(key) + r" ([a-f0-9]{64})$", deps, re.M)
            require(len(found) == 1, "missing imported fact " + key)
            reads[stem] = dict(name=key, sha256=found[0])
        functions[symbol] = dict(proofs=artifact["proof_sha256"], reads=reads,
                                 bytes=(folder / folder.parent.name).stat().st_size)
    summary, digests = verify_bindings(s, roots, tag, functions, code)
    return dict(code=code, exports=result["exports"], functions=functions, linked=result["linked"],
                policy_sha256=sha(policy), translations=dual_translations(s, app, len(roots)),
                independent=summary, proof_sets=digests)


def swap(s, library):
    _, old, new, cases = LIBRARIES[library]
    app, kit, policy, initial = s.component(library, library)
    require(sha(policy) == sha(CLIENTS / (library + ".policy")), "partition policy changed")
    first = evidence(s, library, app, kit, policy, library)
    require(initial["code"] == first["code"], "wrong original images")
    manifest = app / "pel.lib.json"
    data = json.loads(manifest.read_bytes())
    require(data["dependencies"] == [dict(name=old, version="1.0.0", path="../" + old)], "unexpected module graph")
    data["dependencies"] = [dict(name=new, version="1.0.0", path="../" + new)]
    manifest.write_text(json.dumps(data, indent=2) + "\n")
    tag = library + "-swap"
    updated = s.work / (tag + ".kit")
    built = json.loads(s.run(s.pel, "build", "--lib", app, "--policy", policy, "-o", updated, "--jobs", "2", "--json",
                             name="implementation " + library))
    second = evidence(s, library, app, updated, policy, tag)
    require(built["verified"] and built["body_sha256"] == second["code"], "replacement is unverified")
    return dict(before=first, after=second, changes=built["proof_work"], approvals=built["staged_approvals"],
                c_cases=cases, rust_cases=16384)


def exercise(s, project, tag, reject=None, **extra):
    profile = s.work / (tag + ".tsv")
    tools = dict(PEL_NO_DIAGNOSE="1", PEL_FAST="1", PEL_PROFILE=str(profile))
    text = s.run(s.pel, "build", project, env=tools | extra, name="module " + tag, reject=reject)
    if reject:
        require(not (project / "build/report.json").exists(), "failed proof returned a receipt")
        return
    data = loop["profile"](profile, text.decode())
    return dict(proofs=data["proofs"], bodies=data["bodies"], **loop["artifact"](project, shape="arm64"))


def invalidation(s):
    lib = runpy.run_path(str(ROOT / "hol/library.py"))
    _, _, files, _, _ = lib["inputs"](s.share / "examples/stackread")
    app = s.work / "module_changes"
    app.mkdir()
    for name, blob in lib["project_files"](files, "top8").items():
        (app / name).write_bytes(blob)
    (app / "pel.toml").write_text('path = "driver"\ntarget = "function"\nexact = true\n')
    before = exercise(s, app, "original")
    sequence = app / "sequence.peli"
    original = sequence.read_text()
    sequence.write_text(replaced(original, "    rejoin", "    assert cut <= i;\n    rejoin"))
    proof = exercise(s, app, "proof_step")
    sequence.write_text(original)
    restored = exercise(s, app, "undo_step", PEL_NO_SEARCH="1")
    require(restored["proof_sha256"] == before["proof_sha256"], "undo failed to restore the proof")
    sequence.write_text(replaced(original, "cut <= i", "cut < i"))
    assumption = exercise(s, app, "premise")
    sequence.write_text(original)
    exercise(s, app, "undo_premise", PEL_NO_SEARCH="1")
    for tag, path, old, new in (
        ("bad_step", sequence, "    rejoin", "    assert i < cut;\n    rejoin"),
        ("bad_definition", app / "parts.peli", "s.sub(cut,", "s.sub(0,"),
        ("bad_lemma", sequence, "== s[i]", "== s[cut]"),
        ("bad_contract", app / "peek.peli", "cut <= i", "cut < i"),
        ("bad_callee", app / "peek.pel", "get::<T>(s, i)", "get::<T>(s, cut)"),
        ("cycle", app / "split.peli", "    tail_part", "    after_cut(s, cut, cut);\n    tail_part"),
    ):
        source = path.read_text()
        path.write_text(replaced(source, old, new))
        exercise(s, app, tag, REJECT[tag])
        path.write_text(source)
        restored = exercise(s, app, "fix_" + tag, PEL_NO_SEARCH="1")
        require(before["proof_sha256"] == restored["proof_sha256"] and before["code"] == restored["code"],
                "failed to recover after " + tag)
    return dict(original=before, proof=proof, premise=assumption, rejected=REJECT)


def reverse(s):
    rows = []
    p = s.work / "reverse"
    p.mkdir()
    (p / "pel.toml").write_text('path = "driver"\ntarget = "function"\nexact = true\n')
    (p / "main.pel").write_text("pub fn main(v: usize) -> (r: usize) ensures r == v { first(v); second(v); return v; }\n")
    for i in range(3):
        for j, key in enumerate(("first", "second")):
            other = ("second", "first")[j]
            claim = "x <= x" if i != 1 else "x == x"
            proof = "" if (i + j) % 2 == 0 else other + "(x);"
            (p / (key + ".peli")).write_text(f"proof fn {key}(x: nat) ensures {claim} {{ {proof} }}\n")
        row = exercise(s, p, "reverse" + str(i))
        files = row["proof_sha256"]
        require({"vocab_first", "vocab_second"} <= files.keys(), "lost proof on dependency reversal")
        folder = p / "build"
        info = {"reverse": dict(bytes=(folder / p.name).stat().st_size, proofs=files)}
        row["bytes"] = info["reverse"]["bytes"]
        row["independent"], row["proof_sets"] = verify_bindings(
            s, {"reverse": folder}, p.name + str(i), info, {"reverse": row["code"]["arm64-function"]})
        rows.append(row)
    return rows


def partitions(s):
    for dep in ("partview", "partread", "cutproof", "elements"):
        s.example(dep)
    libraries = {name: swap(s, name) for name in LIBRARIES}
    return dict(libraries=libraries, changes=invalidation(s), reverse=reverse(s))


def hexadecimal(value):
    return isinstance(value, str) and re.fullmatch(r"[0-9a-f]{64}", value) is not None


def replayed(tag, seen, sets, units):
    check_replay(tag, seen, "all")
    digest = hashlib.sha256(json.dumps(units, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
    require(sets == {"go": digest, "py": digest}, "incomplete replay sets for " + tag)


def verify_evidence(root, library, item, shared):
    expected = names(library)
    file = root / "hol/clients" / (library + ".policy")
    pinned = sha(file)
    policy = json.loads(file.read_bytes())["exports"]
    require(item["policy_sha256"] == pinned and item["translations"] >= 100 * len(expected)
            and item["functions"].keys() == item["code"].keys() == item["exports"].keys() == expected.keys(),
            "partition export mismatch")
    units = {}
    for name, bits in expected.items():
        record = item["exports"][name]
        image = item["code"][name]
        encoded = (json.dumps(policy[name], indent=2) + "\n").encode()
        require(record["policy_sha256"] == hashlib.sha256(encoded).hexdigest(), "unapproved partition export")
        require(record["verified"] and record["target"] == "pel-arm64-function-1" and hexadecimal(image)
                and record["function_sha256"] == image and record["inference_steps"] > 0
                and record["proofs"] > record["shared_model_proofs"] >= 0
                and sorted(record["checked_theorems"]) == ["pel_main_unique", "program_machine_code", "program_sized"],
                "unchecked partition function " + name)
        data = item["functions"][name]
        proofs = data["proofs"]
        calls = ("main", "peek__pel_u" + bits, "get__pel_u" + bits)
        required = {n + "_" + role for n in calls for role in ("body", "code", "shape", "face", "facts")}
        require(proofs.keys() == required | {"vocab_digits", "program", *MODULES}
                and all(map(hexadecimal, proofs.values()))
                and type(data["bytes"]) is int and data["bytes"] > 0 and not data["bytes"] % 4,
                "wrong partition proof inventory")
        for module in MODULES:
            require(shared.setdefault(module, proofs[module]) == proofs[module], "different proof for " + module)
        reads = expected_reads(bits)
        require(data["reads"].keys() == reads.keys(), "missing theory reads")
        for stem, fact in reads.items():
            imported = data["reads"][stem]
            key = imported["sha256"]
            require(imported["name"] == fact and hexadecimal(key) and shared.setdefault(fact, key) == key,
                    "missing common fact " + fact)
        units[name] = dict(proofs=proofs, image=[data["bytes"], image])
    replayed(library, item["independent"], item["proof_sets"], units)
    return units


def verify_changes(changes, commands):
    initial = changes["original"]
    old = initial["proof_sha256"]
    require(changes["rejected"] == REJECT and {"vocab_sequence", "vocab_split", "main_body", "peek__pel_u8_body"} <= old.keys()
            and all(map(hexadecimal, old.values())) and initial["code"].keys() == {"arm64-function"}
            and hexadecimal(initial["code"]["arm64-function"]), "wrong proof edit baseline")
    for name, reason in REJECT.items():
        require(any(c["name"] == "module " + name and c["status"] == 1 and c.get("rejection") == reason for c in commands),
                "unexercised rejection " + name)
    for label in ("proof", "premise"):
        current = changes[label]
        loop["budgeting"]["check_counts"](label, current["proofs"])
        loop["budgeting"]["check_counts"](label, current["bodies"])
        fresh = current["proof_sha256"]
        require(current["code"] == initial["code"] and old.keys() == fresh.keys() and all(map(hexadecimal, fresh.values())),
                "proof edit changed code or proof inventory")
        changed = {k for k in old if old[k] != fresh[k]}
        bodies = set(current["bodies"]["searched"])
        if label == "proof":
            require(not bodies and changed == {"vocab_sequence"}
                    and set(current["proofs"]["searched"]) <= changed, "proof change escaped module")
        else:
            readers = {"peek__pel_u8", "main"}
            require({"vocab_sequence", *(f + "_body" for f in readers)} <= changed
                    and {k for k in changed if k.endswith("_body")} == {f + "_body" for f in readers}
                    and bodies <= readers, "changed premise missed a dependent proof")


def verify_reverse(rows):
    require(len(rows) == 3 and len({r["code"]["arm64-function"] for r in rows}) == 1
            and rows[0]["proof_sha256"] == rows[2]["proof_sha256"], "invalid dependency reversal")
    for name in ("vocab_first", "vocab_second"):
        require(rows[0]["proof_sha256"][name] != rows[1]["proof_sha256"][name], "stale module " + name)
    for row in rows:
        require(type(row["bytes"]) is int and row["bytes"] > 0 and not row["bytes"] % 4
                and {"program", "main_body", "vocab_first", "vocab_second"} <= row["proof_sha256"].keys()
                and all(map(hexadecimal, row["proof_sha256"].values()))
                and hexadecimal(row["code"]["arm64-function"]), "incomplete reversal")
        replayed("reverse", row["independent"], row["proof_sets"],
                 {"reverse": dict(proofs=row["proof_sha256"], image=[row["bytes"], row["code"]["arm64-function"]])})


def release_partitions(root, system, logs):
    data = system["partitions"]
    commands = [c for c in system["commands"] if c.get("phase") == "partitions"]
    require(data["libraries"].keys() == LIBRARIES.keys(), "incomplete proof consumers")
    actions = [c["name"] for c in commands if c["status"] == 0]
    steps = ["original", "proof_step", "undo_step", "premise", "undo_premise", *("fix_" + k for k in REJECT)]
    require(all(actions.count("module " + key) == 1 for key in steps)
            and actions.count("native") == actions.count("rust") == 4, "missing module checks")
    shared = {}
    translations = 0
    for name, details in LIBRARIES.items():
        entry = data["libraries"][name]
        require(all(actions.count(k + name) == 1 for k in ("policy ", "build ", "implementation ", "replay "))
                and actions.count("replay " + name + "-swap") == 1, "missing library verification")
        require(entry["before"]["code"] != entry["after"]["code"]
                and entry["before"]["linked"] != entry["after"]["linked"], "unchanged implementation")
        require(entry["c_cases"] == details[3] and entry["rust_cases"] == 16384
                and entry["changes"].keys() == names(name).keys()
                and entry["approvals"] == dict.fromkeys(names(name), "retained"), "lost approvals for " + name)
        first, second = [verify_evidence(root, name, entry[k], shared) for k in ("before", "after")]
        for symbol, bits in names(name).items():
            old, new = first[symbol], second[symbol]
            diff = entry["changes"][symbol]
            renewed = set(diff["regenerated"])
            keep = set(diff["reused"])
            callee = "peek__pel_u" + bits
            required = {"program", callee + "_body", callee + "_code"}
            changed = {n for n in old["proofs"] if old["proofs"][n] != new["proofs"][n]}
            require(len(renewed) == len(diff["regenerated"]) and len(keep) == len(diff["reused"])
                    and required <= changed <= renewed <= required | {callee + "_facts"}
                    and keep == old["proofs"].keys() - renewed and old["image"][0] != new["image"][0]
                    and old["image"][1] != new["image"][1], "caller searched or stale machine code after " + symbol)
        guests = [(i, r) for i, r in enumerate(system["linux_receivers"]) if r["name"] == name]
        require(len(guests) == 2, "missing Linux receivers for " + name)
        matched = set()
        for suffix, stage in (("", "before"), ("-swap", "after")):
            row = entry[stage]
            translations += row["translations"]
            images = [link["sha256"] for link in row["linked"]]
            platforms = sorted(link["platform"] for link in row["linked"])
            require(platforms == ["linux-arm64"] * 2 + ["macos-arm64"] * 2
                    and len(set(images)) == 4 and all(map(hexadecimal, images))
                    and {name + suffix + "-host", name + suffix + "-host-rust"} <= set(system["linux"]),
                    "incomplete replacement clients")
            found = [i for i, r in guests if r["phase"] == "partitions" and r["policy_sha256"] == row["policy_sha256"]
                     and r["exports"] == 2 and r["linked"] == 4 and r["images"] == images
                     and f"PEL LINUX CHECKED /libraries-{i} 4" in logs.splitlines()]
            require(len(found) == 1 and found[0] not in matched, "missing Linux replay after replacement")
            matched.add(found[0])
    require(f"PEL LINUX LIBRARIES {len(system['linux_receivers'])}" in logs.splitlines()
            and f"PEL LINUX PASS {len(system['linux'])}" in logs.splitlines(), "missing Linux replay")
    verify_changes(data["changes"], commands)
    verify_reverse(data["reverse"])
    return dict(exports=4, replacements=4, callers_reproved=0, translations=translations,
                shared=shared, rejections=len(REJECT), reversals=2)
