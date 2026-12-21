import hashlib
import json
from pathlib import Path
import re
import runpy
import shutil
import sys


def require(ok, why):
    if not ok:
        raise ValueError(why)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def sha(path):
    return digest(path.read_bytes())


def canonical(obj):
    return (json.dumps(obj, indent=2, ensure_ascii=False) + "\n").encode()


def reject_instructions(s, roots, prefix, changes):
    records = {}
    for label, (name, old, new, why) in changes.items():
        folder = roots[prefix + "_" + name]
        path = s.work / ("modified " + label)
        path.mkdir()
        lib = path / "main_code.lib"
        original = (folder / "main_code.thy").read_text()
        code = original.split("define pel_main_marked")[0]
        require(code.count(old) == 1, "unknown instruction to challenge")
        (path / "main_code.thy").write_text(original.replace(old, new))
        for key in ("main_code", "main_body"):
            deps = (folder / (key + ".uses")).read_text().splitlines()
            args = [arg for p in deps for arg in ("--use", lib if Path(p).name == "main_code.lib" else p)]
            if key == "main_code":
                s.run(s.bin / "pel-prover", *args, "--save", lib, path / "main_code.thy",
                      "--export", path / "main_code.holproof", name=prefix + " code " + label)
            else:
                require(sum(Path(p).name == "main_code.lib" for p in deps) == 1, "missing code import")
                s.run(s.bin / "pel-prover", *args, folder / "main_body.thy", "--export", path / "main_body.holproof",
                      name=prefix + " reject " + label, reject=why)
        records[label] = sha(path / "main_code.holproof")
    return records


def changed_code(code):
    require(len(code) > 20 and len(code) % 4 == 0, "expected ARM64 record image")
    words = [int.from_bytes(code[i:i + 4], "little") for i in range(0, len(code), 4)]
    stores = []
    for i, w in enumerate(words[1:], 1):
        if (w & 0xffe0ffe0) != 0xf8207800:
            continue
        at = i - 1
        index = (w >> 16) & 31
        while at and words[at] & 31 != index and ((words[at] & 0xffe0fc00) == 0xf8607800
                                                   or (words[at] & 0xff800000) == 0xd2800000):
            at -= 1
        if words[at] == 0xd2800020 + index:
            stores.append((i, at))
    require(stores, "missing length store at header word one")

    def encode(xs):
        return b"".join(v.to_bytes(4, "little") for v in xs)

    result = {}
    for key, new in (("write_pointer", 0), ("write_capacity", 2), ("skip_length", None)):
        copy = words[:]
        for at, mov in stores:
            if new is None:
                copy[at] = 0xd503201f
            else:
                copy[mov] += (new - 1) * 32
        result[key] = encode(copy)
    loads = [i for i in range(1, min(9, len(words) - 3))
             if words[i:i + 4] == [0xd2800002, 0xf8627802, 0xd2800043, 0xf8637803]]
    require(len(loads) == 1, "expected pointer and capacity loads")
    words[loads[0]] += 64
    words[loads[0] + 2] -= 64
    result["swap_loads"] = encode(words)
    require(len({code, *result.values()}) == 5, "identical record images")
    return result


def reject_images(s, build, symbol="line_clear", phase="fields", extra=None):
    original = (build / symbol).read_bytes()
    bad = changed_code(original)
    if extra:
        require(not bad.keys() & extra.keys(), "duplicate mutation")
        bad.update(extra)
    reason = "buffer_machine differs from "
    for name, image in bad.items():
        path = s.work / (name + ".arm64")
        path.write_bytes(image)
        logs = s.work / (name + "-checks")
        s.run(sys.executable, "-IB", s.share / "hol/checkall.py", "--go", s.bin / "pel-check", "--py", "all",
              "--jobs", "1", "--log", logs, "--image", build / "program.holproof", "buffer_machine", path, build,
              reject=reason, name=phase + " " + name)
        require(all(reason + str(path) in (logs / log).read_text() for log in ("go0.log", "py0.log")),
                "both checkers must reject " + name)
    return dict(original=original.hex(), rejected={k: digest(v) for k, v in bad.items()})


def change_policy(raw, case):
    doc = json.loads(raw)
    require(canonical(doc) == raw, "noncanonical field policy")
    entry = doc["exports"]["fields_exchange"]
    second = entry["records"][1]
    reason = "record layout differs from signature"
    if case == "word":
        second["fields"][0]["word"] = 1
    elif case == "position":
        second["parameter"] = 1
    elif case == "width":
        second["fields"][0]["type"] = "own [u64]"
    elif case == "names":
        second["fields"].reverse()
    elif case == "size":
        second["words"] -= 1
    elif case == "storage":
        entry["output"] = entry["output"].replace("field_0_1_text", "field_0_1_other")
        reason = "wrong owner storage slot"
    elif case == "omit":
        del entry["records"]
        reason = "record layout differs from policy"
    else:
        raise ValueError("unknown policy change " + case)
    changed = canonical(doc)
    require(changed != raw, "unchanged record policy")
    return changed, reason


DAMAGED = ("word", "position", "width", "names", "size", "storage", "omit")
BINDINGS = {"fields.h": ("size_t len;\n    size_t cap;", "size_t cap;\n    size_t len;"),
            "fields.rs": ("pub len: usize,\n    pub cap: usize,", "pub cap: usize,\n    pub len: usize,")}


def rejected(s, kit, policy):
    folder = s.work / "invalid"
    folder.mkdir()
    shutil.copytree(kit / "proofs", folder / "proofs")
    raw = policy.read_bytes()
    results = {}
    for case in DAMAGED:
        data, reason = change_policy(raw, case)
        altered = s.work / (case + ".policy")
        altered.write_bytes(data)
        s.run(s.verifier, "--assemble-library", folder, "--policy", altered, env={"PATH": "/no-tools"},
              reject=reason, name="fields " + case)
        require([f.name for f in folder.iterdir()] == ["proofs"], "files emitted despite wrong " + case)
        results[case] = dict(sha256=digest(data), reason=reason)
    s.run(s.verifier, "--assemble-library", folder, "--policy", policy, env={"PATH": "/no-tools"}, name="fields control")
    for name, (before, after) in BINDINGS.items():
        path = folder / name
        text = (kit / name).read_text()
        require(path.read_text() == text and before in text, "missing control declaration")
        path.write_text(text.replace(before, after, 1))
        reason = "library artifact differs: " + name
        s.verify(folder, policy, reject=reason)
        results[name] = dict(sha256=sha(path), reason=reason)
        path.write_text(text)
    return results


def invalid_inputs():
    line = "struct Line { text: own [u8], cut: usize }\n"
    pair = "struct Pair { a: own [u8], b: own [u8] }\n"
    def example(body="", claim="r == 0", params="x: &mut Line", kind=line):
        return kind + f"pub fn main({params}) -> (r: usize) ensures {claim} {{ {body} return 0; }}\n"
    alias = "let a = move x.a; let b = move x.b; x.a = move b; x.b = move a;"
    cases = {
        "move_twice": (example("let b = move x.text; let c = move x.text;"), "empty after move"),
        "whole": (example("let b = move x.text; let y = read(x);"), "before passing"),
        "copy": (example("let y = x;"), "cannot copy"),
        "no_refill": (example("let a = move x.text;"), "refill x.text"),
        "duplicate": (example("let c = use_pair(x, x);"), "duplicate exclusive borrow"),
        "overwrite": (example("let b = move x.text; x.text = move b; x.text = move b;"), "overwrite the live owner"),
        "exchange": (example(alias, params="x: &mut Pair", kind=pair), "original storage"),
        "rejoin": (example("if x.cut == 1 { let b = move x.text; }"), "inconsistent owner fields"),
        "storage": (example("x.text[0] = 3;"), "move the buffer"),
        "spare": (example(claim="forall i in 0..x.text.capacity(): x.text[i] == 0"), "spare capacity"),
        "old": (example(claim="forall i in 0..x.text.len(): old(x.text)[i] == 0"), "spare capacity"),
        "shadow": (example(claim="forall i in 0..x.text.len(): forall i in 0..x.text.capacity(): x.text[i] == 0"), "spare capacity"),
        "by_value": (example(params="x: Line"), "must be passed as &mut Line"),
        "hidden": (example("let pel__field_0_0_text = 0;"), "reserved for owner records"),
        "limit": (example(params="x: &mut Line, y: &mut Line, z: usize"), "eight argument registers"),
    }
    for name, (code, why) in cases.items():
        yield name, {"main.pel": code}, why
    helper = "pub fn take(h: &mut [u64], data: &mut [u8]) -> (r: usize) ensures r == 0 { return 0; }\n"
    wrong = "struct Line { cut: usize, text: own [u8] }\npub fn take(y: &mut Line) -> (r: usize) ensures r == 0 { return 0; }\n"
    for label, callee in (("expose", helper), ("reordered", wrong)):
        yield label, {"main.pel": example("let n = take(x);"), "take.pel": callee}, "owner record layout does not match"


def bad_programs(s, phase="fields", programs=invalid_inputs):
    refused = {}
    for name, files, why in programs():
        app = s.work / ("bad-" + name)
        app.mkdir()
        (app / "pel.toml").write_text('path = "driver"\ntarget = "function"\nexact = true\n')
        for filename, data in files.items():
            (app / filename).write_text(data)
        s.run(s.pel, "build", app, reject=why, name=phase + " source " + name,
              env={"PEL_FAST": "1", "PEL_NO_DIAGNOSE": "1"} if phase != "fields" else None)
        require(not (app / "build/report.json").exists(), "invalid owner produced evidence")
        refused[name] = why
    return refused


def register_pairs(entries):
    return {k: e["result"] for k, e in entries.items() if e.get("result", "").startswith(("Result<", "&[", "&mut ["))}


def slice_result(parameters, output):
    found = re.fullmatch(r"(?:[A-Za-z_][A-Za-z0-9_']*,pel__loan_(\d)_mut)|pel__loan_(\d)_ref", output)
    index = int(found[1] or found[2]) if found else len(parameters)
    allowed = ("&mut [u8]", "&mut [u64]") if found and found[1] else ("&[u8]", "&[u64]")
    require(index < len(parameters) - 1 and parameters[index] in allowed, "invalid returned slice source")
    require(sum(t.startswith("&mut ") for t in parameters[:-1]) == (1 if found[1] else 0), "invalid returned slice source")
    return f"{parameters[index]} (from argument {index + 1}, pointer, length)"


def complete(whole, symbol):
    return whole if isinstance(whole, bool) else symbol in whole


def record_library(s, project, phase, whole=False, fixed=False, slices=False, mode=None):
    app, kit, policy, built = s.component(project, phase, tag=phase + "lib", env={"PEL_OPT": mode} if mode else None)
    return record_project(s, app, kit, policy, built, phase, phase, whole, fixed, slices)


def record_project(s, app, kit, policy, built, phase, tag, whole=False, fixed=False, slices=False, approval=None,
                   dual=False, values=False, flags=(), rust_flags=(), tails=None, pairs=None):
    require(not dual or slices, "dual replay requires the register ABI")
    abi = "arm64-x86_64-registers-1" if dual else "arm64-registers-1" if slices else "arm64-records-1"
    if values:
        require(dual and slices, "expected portable values")
        abi = "arm64-x86_64-values-1"
    if tails:
        require(slices and not dual, "native stack arguments require ARM64")
        abi = "arm64-stack-1"
    if pairs:
        require(slices and not dual and not values, "Result entries require ARM64")
        abi = "arm64-results-1"
    require(sha(policy) == sha(CLIENTS / ((approval or phase) + ".policy")), "record policy differs from the retained version")
    manifest = json.loads((app / "pel.lib.json").read_bytes())
    entries = json.loads(policy.read_bytes())["exports"]
    names = {phase + "_" + k for k in manifest["exports"]}
    require(entries.keys() == names == built["code"].keys() and manifest["name"] == phase, "wrong record library exports")
    hosts = s.link(CLIENTS / (phase + ".c"), kit, phase, tag + "-host", CLIENTS / (phase + ".rs"),
                   flags=flags, rust_flags=rust_flags)
    if dual:
        hosts += s.link(CLIENTS / (phase + ".c"), kit, phase, tag + "-x86", CLIENTS / (phase + ".rs"),
                        arch="x86_64", flags=flags, rust_flags=rust_flags)
    checked = s.verify(kit, policy, hosts)
    require(checked["body_sha256"] == built["code"] and checked["abi"] == abi, "wrong record receipt")
    roots = {phase + "_" + p.parent.name: p for p in sorted(app.glob("build/library-1/*/*/build"))}
    require(roots.keys() == names, "missing source projects for record library")
    functions = {}
    for symbol, folder in roots.items():
        image = folder / folder.parent.name
        report = json.loads((folder / "report.json").read_bytes())
        size = image.stat().st_size
        require(report["exact"] and not any(report[k] for k in ("given", "free", "open", "assumptions"))
                and report["main_fixed"] is (fixed or complete(whole, symbol))
                and len([m for m in report.get("owner_spare", []) if m.startswith("main: free ")]) == int(not complete(whole, symbol))
                and sha(image) == built["code"][symbol] and report["linked_bytes"] == size, "unbound record proof " + symbol)
        functions[symbol] = dict(bytes=size, proofs={p.stem: sha(p) for p in folder.glob("*.holproof")},
                                 bodies={p.stem: p.stat().st_size for p in folder.glob("*_body.holproof")})
        if dual:
            alt = image.with_suffix(".x86_64")
            targets = [{"target": cpu + "-function", "file": p.name, "sha256": sha(p), "entry_theorem": label}
                       for cpu, p, label in (("arm64", image, "program_machine_code"), ("x86_64", alt, "xprogram_machine_code"))]
            require(targets == report["targets"] and checked["x86_64_body_sha256"][symbol] == sha(alt),
                    "unbound x86-64 image " + symbol)
            functions[symbol]["x86_image"] = [alt.stat().st_size, sha(alt)]
    translations = dual_translations(s, app, len(names))
    targets = sorted(roots.values())
    require(register_pairs(entries) == (pairs or {}),
            "unexpected ARM64 Result entries")
    constants = {k: "duo_machine" if pairs and k in pairs else "stackgate_machine" if tails and k in tails else "program_machine" if slices else "buffer_machine"
                 for k in roots}
    require({k: e["stack_argument_words"] for k, e in entries.items() if "stack_argument_words" in e} == (tails or {}),
            "unexpected native stack arguments")
    bindings = [arg for root in targets for arg in
                ("--image", root / "program.holproof", constants[phase + "_" + root.parent.name], root / root.parent.name)]
    if dual:
        bindings += [arg for root in targets for arg in
                     ("--image", root / "xprogram.holproof", "xprogram_machine", root / (root.parent.name + ".x86_64"))]
    logs = s.work / ("independent-" + tag)
    script = s.share / "hol/checkall.py"
    replay = s.run(sys.executable, "-IB", script, "--go", s.bin / "pel-check", "--py", "all",
                   "--jobs", "2", "--log", logs, *bindings, *targets, name="replay " + tag + " functions").decode().strip().splitlines()[-1]
    check_replay(phase, replay, "all")
    proofs = proof_sets(script, logs, roots, functions, built["code"], constant=constants)
    report = dict(policy_sha256=sha(policy), code=built["code"], functions=functions, exports=checked["exports"],
                  proof_sets=proofs, independent=replay, translations=translations,
                  linked=[dict(platform=x["platform"], sha256=x["sha256"]) for x in checked["linked"]])
    if values:
        report["values_sha256"] = checked["values_sha256"]
        report["bindings"] = {key: checked["files_sha256"][key] for key in (phase + ".h", phase + ".rs")}
    return report, roots, kit, policy


def fields(s):
    report, roots, kit, policy = record_library(s, "owner_fields", "fields")
    return dict(report, c_cases=2730, rust_cases=65536, rejections=rejected(s, kit, policy),
                invalid=bad_programs(s), images=reject_images(s, roots["fields_line_clear"]))


def checked_record_proofs(root, data, phase, project, minimum, whole=False, slices=False, approval=None, scalar=False, shared=None, stack=None, buffers=None, dual=None, values=False, tails=None, pairs=None):
    abi = "arm64-x86_64-registers-1" if dual is not None else "arm64-registers-1" if slices or scalar else "arm64-records-1"
    if values:
        require(dual is not None, "expected proofs for both value targets")
        abi = "arm64-x86_64-values-1"
    if tails:
        require(slices and buffers is not None and tails.keys() <= buffers.keys() and dual is None,
                "expected native stack arguments")
        abi = "arm64-stack-1"
    if pairs:
        require(slices and not dual and not values, "Result entries require ARM64")
        abi = "arm64-results-1"
    target = "pel-arm64-x86_64-function-1" if dual is not None else "pel-arm64-function-1"
    stored = root / "hol/clients" / ((approval or phase) + ".policy")
    raw = stored.read_bytes()
    policy = json.loads(raw)
    entries = policy["exports"]
    hex256 = re.compile(r"[0-9a-f]{64}").fullmatch
    require(canonical(policy) == raw and data["policy_sha256"] == digest(raw) and policy["abi"] == abi,
            "wrong record approval")
    exports = json.loads((root / "examples" / project / "pel.lib.json").read_bytes())["exports"]
    if shared is not None:
        require(slices and not scalar and shared and set(exports) <= shared.keys(), "unexpected shared subset")
        exports = shared
    names = {phase + "_" + n for n in exports}
    if buffers is not None:
        require(slices and shared is None and not scalar and names <= buffers.keys(), "unexpected buffer subset")
        names = set(buffers)
    require(len(names) >= minimum and names == entries.keys() == data["code"].keys() == data["functions"].keys() == data["exports"].keys()
            and all(hex256(v) for v in data["code"].values()), "missing owner record function")
    units, sizes = {}, {}
    require(register_pairs(entries) == (pairs or {}),
            "unexpected ARM64 Result signatures")
    for name, entry in entries.items():
        checked, info = data["exports"][name], data["functions"][name]
        claims = set(entry["theorem_sha256"])
        unique = "pel_main_register_unique" if values else "pel_main_unique"
        wanted = {"program_machine_code", "program_sized", unique}
        parameters = entry.get("parameters")
        if pairs and name in pairs:
            require(parameters and parameters[-1] == "&mut [u64]"
                    and (entry["output"] == "pel__outcome_payload" if pairs[name].startswith("Result<")
                         else slice_result(parameters, entry["output"]) == pairs[name])
                    and [t for t in parameters[:-1] if t not in ("usize", "&[u8]", "&[u64]")] == (
                        [pairs[name].partition(" (")[0]] if pairs[name].startswith("&mut ") else [])
                    and sum(1 if t == "usize" else 2 for t in parameters[:-1]) <= 6
                    and not entry.get("owners") and "stack_argument_words" not in entry
                    and entry["stack_bytes"] >= 32 and entry["stack_bytes"] % 16 == 0,
                    "invalid Result payload or status")
            wanted.update("duo_" + k for k in ("machine_code", "installed", "made", "bytes", "sized", "compiled", "chosen"))
        if tails and name in tails:
            require(type(entry.get("stack_argument_words")) is int and entry["stack_argument_words"] == tails[name]
                    and 1 <= tails[name] <= 254 and parameters == ["usize"] * 6 + ["&[u64]"]
                    and entry["stack_bytes"] >= 32 and not entry["output"] and not entry.get("owners"),
                    "unexpected native stack argument count")
            wanted.update("stackgate_" + label for label in ("machine_code", "installed", "made", "bytes", "sized", "compiled"))
        else:
            require("stack_argument_words" not in entry, "unapproved native stack arguments")
        if dual is not None:
            require(names == dual.keys() and not scalar and not slices and shared is None and buffers is None, "wrong dual targets")
            if values:
                args, result, frame, output = dual[name]
                wanted.update(unique + "_" + n for n in output.split(",") if n)
            else:
                args, result = dual[name]
                frame, output = 0, ""
            wanted.update(("xprogram_machine_code", "xprogram_sized"))
            if "i32" in args or result == "i32":
                wanted.add("program_i32")
            size, image = info["x86_image"]
            require(type(size) is int and size > 0 and hex256(image) and checked["x86_64_sha256"] == image
                    and not entry.get("records") and entry["output"] == output and entry["parameters"] == args
                    and entry.get("result", "usize") == result and entry["stack_bytes"] == frame
                    and "xprogram" in info["proofs"] and wanted == claims, "unexpected dual signature or image")
        elif scalar:
            require(not slices and not entry.get("records") and "read_window" not in entry and not entry["output"]
                    and entry["parameters"] and all(x == "usize" for x in entry["parameters"])
                    and entry["stack_bytes"] == (0 if stack is None else stack[name]) and wanted == claims,
                    "unexpected scalar signature")
        elif buffers is not None:
            params, output, frame = buffers[name]
            if "parameters" not in entry:
                parameters = ["&[u8]", "&mut [u8]"]
            extra = {"pel_main_unique_" + name for name in output.split(",") if name}
            require(slices and not entry.get("records") and "read_window" not in entry
                    and parameters == params and entry["stack_bytes"] == frame and entry["output"] == output
                    and wanted | extra == claims, "unexpected byte buffer signature")
        elif shared is not None:
            params = shared[name.removeprefix(phase + "_")]
            require(not entry.get("records") and "read_window" not in entry and not entry["output"]
                    and "&[u8]" in params and entry["parameters"] == params
                    and entry["stack_bytes"] == 0 and wanted == claims, "unexpected shared byte signature")
        elif slices:
            wanted.update(("program_read_window", "program_read_code"))
            require(not entry.get("records") and entry["read_window"], "unbound slice reads")
        else:
            wanted.update(("buffer_machine_code", "buffer_installed", "buffer_keeps", "buffer_step", "buffer_made", "buffer_bytes"))
            require(entry["records"], "missing owner record")
        outputs = entry["output"].split(",") if entry["output"] else []
        expected = {unique + "_" + x + ("_kept" if not complete(whole, name) and x.startswith("pel__field_") else "") for x in outputs}
        require(len(outputs) == sum(t.startswith("&mut ") for t in parameters)
                and checked["verified"] is True and checked["target"] == entry["format"] == target
                and checked["policy_sha256"] == digest(canonical(entry)) and checked["function_sha256"] == data["code"][name]
                and checked["stack_bytes"] == entry["stack_bytes"] and checked["inference_steps"] > 0
                and checked["proofs"] > checked["shared_model_proofs"] >= 0 and sorted(checked["checked_theorems"]) == sorted(claims)
                and wanted | expected <= claims, "unexpected record claims for " + name)
        proofs = info["proofs"]
        bodies = info["bodies"]
        require(type(info["bytes"]) is int and info["bytes"] > 0 and info["bytes"] % 4 == 0
                and {"program", "main_body", "main_code", "main_shape", "main_face", "main_facts"} <= proofs.keys()
                and all(hex256(v) for v in proofs.values()) and bodies.keys() == {k for k in proofs if k.endswith("_body")}
                and all(type(v) is int and v > 0 and sizes.setdefault(proofs[k], v) == v for k, v in bodies.items()),
                "wrong record proof inventory for " + name)
        units[name] = dict(proofs=proofs, bodies=bodies, image=[info["bytes"], data["code"][name]])
        if dual is not None:
            units[name]["x86_image"] = info["x86_image"]
    evidence = digest(json.dumps(units, sort_keys=True, separators=(",", ":")).encode())
    require(data["proof_sets"] == {"go": evidence, "py": evidence}, "different replay sets for records")
    runpy.run_path(str(root / "hol/loopbudget.py"))["check_replay"](phase, data["independent"], "all")
    return raw, entries, units, sizes, evidence


def checked_fields(root, data, commands):
    raw, entries, units, sizes, evidence = checked_record_proofs(root, data, "fields", "owner_fields", 13)
    hex256 = re.compile(r"[0-9a-f]{64}").fullmatch
    require(data["c_cases"] == 2730 and data["rust_cases"] == 65536 and data["translations"] >= 1000,
            "insufficient record client or contract checks")
    denied = {x: why for x, _, why in invalid_inputs()}
    require(data["invalid"] == denied, "wrong owner source rejections")
    reasons = [("fields source " + k, why) for k, why in denied.items()]
    require(data["rejections"].keys() == set(DAMAGED) | BINDINGS.keys(), "missing field policy or binding test")
    for label in DAMAGED:
        wrong, why = change_policy(raw, label)
        require(data["rejections"][label] == dict(sha256=digest(wrong), reason=why), "wrong policy test " + label)
        reasons.append(("fields " + label, why))
    for name in BINDINGS:
        result = data["rejections"][name]
        require(hex256(result["sha256"]) and result["reason"] == "library artifact differs: " + name, "wrong binding " + name)
        reasons.append(("replay", result["reason"]))
    code = bytes.fromhex(data["images"]["original"])
    bad = changed_code(code)
    require(digest(code) == data["code"]["fields_line_clear"] and len(code) == units["fields_line_clear"]["image"][0]
            and data["images"]["rejected"] == {n: digest(v) for n, v in bad.items()}, "wrong rejected record images")
    reasons.extend(("fields " + n, "buffer_machine differs from ") for n in bad)
    refused = [(c["name"], c["rejection"]) for c in commands if c.get("rejection") and c["status"] == 1]
    require(sorted(reasons) == sorted(refused) and all(c["status"] == int("rejection" in c) for c in commands),
            "record rejection evidence is incomplete")
    linked = [x["sha256"] for x in data["linked"]]
    require(sorted(x["platform"] for x in data["linked"]) == ["linux-arm64"] * 2 + ["macos-arm64"] * 2 and
            len(set(linked)) == 4 and all(hex256(v) for v in linked), "missing record callers")
    return dict(exports=len(entries), policy_sha256=digest(raw), c_cases=data["c_cases"], rust_cases=data["rust_cases"],
                translations=data["translations"], proof_sha256=evidence, body_bytes=sum(sizes.values()),
                linked=len(linked), rejected=len(reasons), independent=data["independent"])


def release_fields(root, system, logs):
    data = system["fields"]
    result = checked_fields(root, data, [c for c in system["commands"] if c.get("phase") == "fields"])
    guests = [(i, r) for i, r in enumerate(system["linux_receivers"]) if r["name"] == "fields"]
    require({"fields-host", "fields-host-rust"} <= set(system["linux"]) and len(guests) == 1
            and all(r["phase"] == "fields" and r["policy_sha256"] == result["policy_sha256"]
                    and r["exports"] == result["exports"] and r["linked"] == 4
                    and r["images"] == [x["sha256"] for x in data["linked"]]
                    and f"PEL LINUX CHECKED /libraries-{i} 4" in logs.splitlines() for i, r in guests),
            "incomplete Linux record callers")
    return result
