import json
from pathlib import Path
import runpy
import shutil
import sys
import zipfile


def application(s, folder, export, local):
    driver = runpy.run_path(str(s.share / "hol/library.py"))
    _, _, files, _, _ = driver["inputs"](s.share / "examples" / folder)
    app = s.work / local
    app.mkdir()
    for name, data in driver["project_files"](files, export).items():
        (app / name).write_bytes(data)
    return app


def xbody(name):
    return "xunit_" + name + "_x64"


def call_loop(s):
    trial = s.measurements("calls")
    app = application(s, "calllib", "sum_six", "sum_six")
    source = app / "together.pel"
    interface = app / "together.peli"
    original = source.read_text()
    face = interface.read_text()
    base = trial.build("nested", app)
    bodies = {xbody(n) for n in ("together", "triple", "main")}
    require(bodies <= base["proof_sha256"].keys() and base["x86_64_stack_bytes"] > 0, "missing modular proofs")
    require(trial.build("repeat", app, PEL_NO_SEARCH="1") == base, "changed on repeat")
    source.write_text(original.replace("return a + b;", "return (b + a) + 0;"))
    edit = trial.build("implementation", app)
    for name in ("triple", "main"):
        for unit in (name + "_body", xbody(name)):
            require(edit["proof_sha256"][unit] == base["proof_sha256"][unit], "caller changed after implementation edit")
    require(edit["code"]["x86_64-function"] != base["code"]["x86_64-function"]
            and edit["x86_64_bytes"] != base["x86_64_bytes"]
            and edit["proof_sha256"]["xprogram"] != base["proof_sha256"]["xprogram"],
            "expected a new x86-64 image after changing the callee")
    source.write_text(original)
    require(trial.build("undo", app, PEL_NO_SEARCH="1") == base, "undo changed the linked function")
    for path, text in ((source, original), (interface, face)):
        path.write_text(text.replace("ensures r == a + b", "ensures r == a + b, a <= r"))
    contract = trial.build("contract", app)
    require(contract["code"] == base["code"]
            and contract["proof_sha256"][xbody("main")] == base["proof_sha256"][xbody("main")]
            and contract["proof_sha256"][xbody("triple")] != base["proof_sha256"][xbody("triple")],
            "wrong invalidation after changing an imported contract")
    interface.write_text(face)
    source.write_text(original.replace("return a + b;", "return b;"))
    linked = app / "build/sum_six.x86_64"
    trial.build("invalid", app, reject="postcondition does not follow")
    require(not (app / "build/together_body.holproof").exists() and sha(linked) == base["code"]["x86_64-function"],
            "invalid body replaced the executable or kept a stale proof")
    source.write_text(original)
    require(trial.build("restore", app, PEL_NO_SEARCH="1") == base, "restore changed nested calls")
    clone = s.work / "moved"
    shutil.copytree(app, clone, ignore=shutil.ignore_patterns("build"))
    require(trial.build("relocate", clone, PEL_NO_SEARCH="1") == base, "moved calls differ")
    for name in ("byte_pair", "read_next", "flag"):
        target = application(s, "calllib", name, name)
        trial.build(name, target)
    trial.replay("replay", clone)
    return dict(original=base["code"], replacement=edit["code"], replay=trial.rows["replay"]["replay"],
                bytes=[base["x86_64_bytes"], edit["x86_64_bytes"]], stack=base["x86_64_stack_bytes"])


def link_checks(s, app):
    base = app / "build"
    inputs = [arg for path in (base / "xprogram.uses").read_text().splitlines() for arg in ("--use", path)]
    script = (base / "xprogram.thy").read_text()
    src = s.work / "variant.thy"
    output = s.work / "rejected.bin"
    proof = s.work / "rejected.holproof"
    command = [s.bin / "pel-prover", *inputs, "--save", s.work / "rejected.lib", src, "--require", "xprogram_machine_code",
               "--bytes", "xprogram_machine", output, "--export", proof]
    start = script.index("define xunit_triple_machine = ")
    end = script.index(";", start)
    data = script[start:end]
    changes = {
        "frame": ("Byte 236 (Byte 8", "Byte 236 (Byte 24"),
        "save": ("Byte 137 (Byte 84", "Byte 137 (Byte 76"),
        "slot": ("Byte 36 (Byte 0", "Byte 36 (Byte 8"),
        "fill": ("Byte 139 (Byte 116", "Byte 139 (Byte 124"),
        "call": ("Byte 232 (Byte", "Byte 233 (Byte"),
        "rel32": ("Byte 232 (Byte 18", "Byte 232 (Byte 17"),
        "sign": ("Byte 0 (Byte 72 (Byte 137 (Byte 199", "Byte 128 (Byte 72 (Byte 137 (Byte 199"),
        "release": ("Byte 196 (Byte 8", "Byte 196 (Byte 24"),
        "ret": ("Byte 195 (End)", "Byte 144 (End)"),
    }
    for label, (a, b) in changes.items():
        require(a in data, "missing instruction for " + label)
        src.write_text(script[:start] + data.replace(a, b, 1) + script[end:])
        s.run(*command, reject="xunit_triple_placed:", name="reject call " + label)
        require(not output.exists() and not proof.exists(), "failed link produced bytes or proof")
    prefix, found, _ = script.partition("theorem xprogram_machine_code:")
    require(found and "define xprogram_stack = 48;" in prefix, "missing stack theorem")
    src.write_text(script.replace("define xprogram_stack = 48;", "define xprogram_stack = 32;"))
    s.run(*command, reject="xprogram_machine_code:", name="reject call depth")
    src.write_text(prefix)
    s.run(*command, reject="missing local theorem xprogram_machine_code", name="reject missing call entry")
    require(not output.exists() and not proof.exists(), "unproved call theorem produced output")
    return [*changes, "depth", "entry"]


def relocations(s):
    project = s.work / "relocate"
    project.mkdir()
    config = project / "pel.toml"
    config.write_text('path = "driver"\ntarget = "function"\nx86_64 = true\nx86_calls = true\n')
    args = ", ".join(k + ": usize" for k in "abcdef")
    main = project / "main.pel"
    main.write_text(f"""pub fn main({args}) -> (r: usize)
    requires a + f < 18446744073709551616
    ensures r == a + f
{{
    let first = early(f, e, d, c, b, a);
    let last = late(a);
    return first + last;
}}
""")
    for name, params in [("early", args), ("late", "a: usize")]:
        header = f"pub fn {name}({params}) -> (r: usize)\n    ensures r == a"
        (project / (name + ".peli")).write_text(header.replace("pub fn", "pub trust fn") + ";\n")
        (project / (name + ".pel")).write_text(header + "\n{\n    return a;\n}\n")
    base = project / "build"
    image = base / (project.name + ".x86_64")
    source = project / "late.pel"
    body = source.read_text()
    policy, model = project.with_suffix(".policy"), project.with_suffix(".model")
    receipt = {}
    def verify(label):
        target = s.work / (label + ".pack")
        s.run(s.pel, "pack", project, "-o", target, "--model", model)
        receipt[label] = json.loads(s.run(s.verifier, target, "--policy", policy, "--model", model, "--json", env={"PATH": "/no-tools"}))
        require(receipt[label]["verified"] and receipt[label]["x86_64_sha256"] == sha(image),
                "unverified relocation " + label)
    def outputs():
        return {key: sha(base / (key + ".holproof")) for key in
                [xbody("main"), xbody("early"), xbody("late"), "xprogram", "main_body"]}
    def destinations():
        data = image.read_bytes()
        sites = [i for i, byte in enumerate(data) if byte == 232]
        require(len(sites) == 2, "expected two direct calls")
        return [i + 5 + int.from_bytes(data[i+1:i+5], "little", signed=True) for i in sites]
    build(s, project, env={"PEL_JOBS": "1"})
    s.run(s.pel, "approve", project)
    build(s, project, env={"PEL_APPROVED": "1", "PEL_NO_SEARCH": "1"})
    s.run(s.pel, "policy", project, "-o", policy)
    s.run(s.pel, "model", project, "-o", model)
    verify("initial")
    first, targets, length = outputs(), destinations(), image.stat().st_size
    source.write_text(body.replace("return a;", "return a + 0;"))
    build(s, project, env={"PEL_APPROVED": "1", "PEL_JOBS": "4"})
    changed, moved, growth = outputs(), destinations(), image.stat().st_size - length
    require({k for k in first if first[k] != changed[k]} == {xbody("late"), "xprogram"},
            "changed an unrelated proof when a sibling grew")
    require(growth > 0 and moved == [targets[0] + growth, targets[1]], "rel32 destinations did not move as expected")
    verify("relinked")

    require(receipt["initial"]["x86_64_sha256"] != receipt["relinked"]["x86_64_sha256"]
            and all(r["policy_sha256"] == sha(policy) for r in receipt.values()), "wrong relocation policy")
    restored = []
    for product in [xbody("main") + ".holproof", xbody("late") + ".lib", xbody("main") + ".uses", "xprogram.bin"]:
        path = base / product
        original = path.read_bytes()
        path.write_bytes(original[:-1] + bytes([original[-1] ^ 1]))
        build(s, project, env={"PEL_NO_SEARCH": "1", "PEL_APPROVED": "1"})
        require(path.read_bytes() == original and outputs() == changed
                and sha(image) == receipt["relinked"]["x86_64_sha256"], "failed recovery of " + product)
        restored.append(product)
    build(s, project, env={"PEL_JOBS": "1", "PEL_FRESH": "1", "PEL_APPROVED": "1"})
    require(outputs() == changed and sha(image) == receipt["relinked"]["x86_64_sha256"], "fresh link differs")
    delivery = delivery_checks(s, project, s.work / "relinked.pack", policy, model)
    bad = s.work / "changed-stack.policy"
    report = base / "report.json"
    original = report.read_bytes()
    data = json.loads(original)
    for key, message in [("unreported", "calls differ"), ("shorter", "stack differs")]:
        version = dict(data)
        if key == "unreported":
            del version["x86_64_stack_bytes"]
        else:
            version["x86_64_stack_bytes"] -= 16
        report.write_text(json.dumps(version))
        s.run(s.verifier, "--write-policy", project, "-o", bad, reject="x86-64 " + message + " from approval")
        require(not bad.exists(), "changed stack report produced policy")
        delivery.append(key)
    report.write_bytes(original)
    source.write_text(body.replace("return a;", "return early(a, a, a, a, a, a);"))
    build(s, project, env={"PEL_APPROVED": "1"}, reject="main.x86_64_stack_bytes changed")
    require(sha(image) == receipt["relinked"]["x86_64_sha256"], "rejected depth changed the executable")
    delivery.append("deeper")
    return dict(receipts=receipt, before=targets, after=moved, growth=growth, repaired=restored, delivery=delivery)


def delivery_checks(s, project, bundle, policy, model):
    path = project / "build"
    original = (path / "xprogram.holproof").read_bytes()
    names = [arg for f in (path / "xprogram.uses").read_text().splitlines() for arg in ("--use", f)]
    prefix, entry, _ = (path / "xprogram.thy").read_text().partition("theorem xprogram_machine_code:")
    require(entry, "missing linked x86-64 theorem")
    rejected = []
    def refuse(label, reason, *, proof=None, at=None, approval=policy):
        changed = 0
        altered = bundle
        if approval == policy:
            altered = s.work / (label + ".pack")
            with zipfile.ZipFile(bundle) as before, zipfile.ZipFile(altered, "w") as after:
                for record in before.infolist():
                    body = before.read(record)
                    if record.filename == "program.x86_64" and at is not None:
                        body = body[:at] + bytes([body[at] ^ 1]) + body[at+1:]
                        changed += 1
                    elif proof is not None and body == original:
                        body = proof
                        changed += 1
                    after.writestr(record, body)
        require(changed + (approval != policy) == 1, "wrong bundle mutation " + label)
        verdict = json.loads(s.run(s.verifier, altered, "--policy", approval, "--model", model, "--json", reject=reason,
                                   name="refuse x86-64 " + label, env={"PATH": "/no-tools"}))
        require(verdict["verified"] is False, "unexpected verification for " + label)
        rejected.append(label)
    binary = (path / "xprogram.bin").read_bytes()
    refuse("displacement", "function bytes differ from xprogram_machine", at=binary.index(232)+1)
    refuse("return", "function bytes differ from xprogram_machine", at=len(binary)-1)
    for label, theorem, error in [
        ("absent", "", "missing checked theorem xprogram_machine_code"),
        ("unrelated", "theorem xprogram_machine_code: !R W p n. xstack R W p n ==> xstack R W p n\n"
                      "proof intro; assumption qed\n", "unexpected x86-64 calling convention or contract")
    ]:
        script = s.work / (label + ".thy")
        out = script.with_suffix(".holproof")
        script.write_text(prefix + theorem)
        s.run(s.bin / "pel-prover", *names, "--save", script.with_suffix(".lib"), script, "--export", out)
        refuse(label, error, proof=out.read_bytes())
    text = policy.read_text()
    spec = json.loads(text)
    size = spec["x86_64_stack_bytes"]
    for label, change, expected in [
        ("model", text.replace(spec["x86_64_model_sha256"], "0"*64), "x86-64 model"),
        ("depth", text.replace(f'"x86_64_stack_bytes": {size}', f'"x86_64_stack_bytes": {size+16}'), "x86-64 stack requirement"),
        ("omitted", text.replace(f'  "x86_64_stack_bytes": {size},\n', ""), "x86-64 stack requirement"),
        ("contract", text.replace(spec["contract_sha256"], "0"*64), "contract"),
        ("claim", text.replace(spec["theorem_sha256"]["xprogram_machine_code"], "0"*64), "xprogram_machine_code"),
    ]:
        alternate = s.work / (label + ".policy")
        require(change != text, "unchanged policy " + label)
        alternate.write_text(change)
        refuse(label, expected + " differs from policy", approval=alternate)
    return rejected


def source_checks(s):
    project = s.work / "modes"
    project.mkdir()
    config, main = project / "pel.toml", project / "main.pel"
    settings = 'path = "driver"\ntarget = "function"\nx86_64 = true\nx86_calls = true\n'
    leaf = "pub fn main(a: usize) -> (r: usize)\n    ensures r == a\n{\n    return a;\n}\n"
    helper = leaf.replace("main", "identity")
    (project / "identity.pel").write_text(helper)
    (project / "identity.peli").write_text(helper.split("\n{")[0].replace("pub fn", "pub trust fn") + ";\n")
    header = leaf.split("\n{")[0]
    width = ", ".join(c + ": usize" for c in "abcdefg")
    many = [f"let w{i} = identity(a);" for i in range(17)]
    many += [f"let v{i} = identity(w{i});" for i in range(17)]
    checks = {
        "disabled": (leaf, settings.replace("x86_64 = true", "x86_64 = false"), "x86_calls requires x86_64"),
        "duplicate": (leaf, settings + "x86_calls = true\n", "duplicate x86_calls"),
        "flag": (leaf, settings.replace("calls = true", "calls = 1"), "expected x86_calls = true or false"),
        "wide": (leaf.replace("a: usize", width), settings, "up to six argument registers"),
        "mutable": (leaf.replace("a: usize", "a: &mut [u8]"), settings, "takes usize"),
        "narrow": (leaf.replace("r: usize", "r: u8"), settings, "compiled usize result"),
        "arity": (leaf.replace("return a;", "return identity(a, a);"), settings, "argument count differs"),
        "recursion": (leaf.replace("return a;", "return main(a);"), settings, "nonrecursive"),
        "branch": (header + "\n{\n    if a == 0 { return identity(a); }\n    return a;\n}\n",
                   settings, "straight-line bindings"),
        "live": (header + "\n{\n    " + "\n    ".join(many) + "\n    return v0;\n}\n", settings, "simultaneously live"),
    }
    for label, (source, options, why) in checks.items():
        config.write_text(options)
        main.write_text(source)
        build(s, project, reject=why)
    config.write_text(settings)
    main.write_text(leaf)
    build(s, project)
    s.run(s.pel, "approve", project)
    build(s, project, env={"PEL_APPROVED": "1", "PEL_NO_SEARCH": "1"})
    base = project / "build"
    report = base / "report.json"
    script = base / "xunit_main_x64.thy"
    proof = script.with_suffix(".holproof")
    original = sha(proof)
    policy = s.work / "zero.policy"
    s.run(s.pel, "policy", project, "-o", policy)
    require(json.loads(report.read_bytes())["x86_64_stack_bytes"] == 0
            and json.loads(policy.read_bytes())["x86_64_stack_bytes"] == 0, "lost zero-depth approval")
    config.write_text(settings.replace("x86_calls = true", "x86_calls = false"))
    build(s, project, reject="main.x86_calls is in", env={"PEL_APPROVED": "1"})
    s.run(s.pel, "approve", project)
    build(s, project, env={"PEL_APPROVED": "1"})
    require("x86_64_stack_bytes" not in json.loads(report.read_bytes()) and not script.exists() and not proof.exists()
            and not list(base.glob("xunit_*_x64.*")), "stale x86-64 proof after changing target")
    config.write_text(settings)
    s.run(s.pel, "approve", project)
    build(s, project, env={"PEL_APPROVED": "1", "PEL_NO_SEARCH": "1"})
    require(sha(proof) == original, "reenabling modular calls changed a leaf proof")
    return [*checks, "approval"]


def check_objects(root, expected):
    paths = {p.stem: p for p in root.glob("xunit_*_x64.uses")}
    require(paths.keys() == {xbody(name) for name in expected}, f"wrong x86-64 module set at {root}")
    for name, path in paths.items():
        deps = {Path(p).stem for p in path.read_text().splitlines()}
        own = name[len("xunit_"):-len("_x64")]
        require({own + "_face", "xframe", "x86"} <= deps
                and not any(d.startswith("xunit_") or d.endswith("_body") for d in deps), "body proof read another body")
    linked = {Path(p).stem for p in (root / "xprogram.uses").read_text().splitlines()}
    require(paths.keys() <= linked, "link omitted a body proof")
    return {name: sha(path.with_suffix(".holproof")) for name, path in paths.items()}


def calls(s):
    app, kit, policy, result = s.component("calllib", "calls")
    expected = {"sum_six": ["main", "triple", "together"], "byte_pair": ["main", "get_byte"],
                "read_next": ["main", "get_word"], "flag": ["main", "select_one"]}
    hosts = [p for arch in ("arm64", "x86_64")
             for p in s.link(CLIENTS / "calls.c", kit, "calls", "calls-" + arch, CLIENTS / "calls.rs", arch=arch)]
    receipt = s.verify(kit, policy, hosts)
    entries = json.loads(policy.read_bytes())["exports"]
    projects = {p.parent.name: p.parent for p in app.glob("build/library-1/*/*/main.pel")}
    require(expected.keys() == projects.keys() and set(entries) == {"calls_" + n for n in expected}
            and receipt["body_sha256"] == result["code"] and receipt["exports"].keys() == entries.keys(),
            "unexpected exported functions")
    proofs, sizes = {}, {}
    for name, modules in expected.items():
        symbol = "calls_" + name
        root = projects[name] / "build"
        proofs[symbol] = check_objects(root, modules)
        replay, reviewed = receipt["exports"][symbol], entries[symbol]
        require(replay["verified"] and replay["x86_64_stack_bytes"] == reviewed["x86_64_stack_bytes"]
                and replay["stack_bytes"] == reviewed["stack_bytes"] and replay["x86_64_stack_bytes"] > 0
                and replay["x86_64_sha256"] == receipt["x86_64_body_sha256"][symbol] == sha(root / "xprogram.bin")
                and replay["function_sha256"] == result["code"][symbol], "incomplete call receipt " + symbol)
        sizes[symbol] = (root / "xprogram.bin").stat().st_size
    linked = s.work / "changed-link"
    data = hosts[6].read_bytes()
    body = (projects["sum_six"] / "build/xprogram.bin").read_bytes()
    require(data.count(body) == 1, "missing x86-64 nested call image")
    pos = data.index(body) + body.index(232) + 1
    linked.write_bytes(data[:pos] + bytes([data[pos] ^ 1]) + data[pos+1:])
    s.verify(kit, policy, [linked], reject="linked bytes differ for calls_sum_six")
    attacked = link_checks(s, projects["sum_six"])
    rejected = source_checks(s)
    moved = relocations(s)
    translations = dual_translations(s, app, len(expected))
    roots = [p / "build" for p in projects.values()]
    log = s.run(sys.executable, "-I", "-B", s.share / "hol/checkall.py", "--go", s.bin / "pel-check",
                "--py", "all", "--jobs", "2", "--log", s.work / "independent", *roots,
                name="independent x86-64 function replay")
    replay = log.decode().strip().splitlines()[-1]
    check_replay("calls", replay, "all")
    result.update(exports=receipt["exports"], linked=[dict(platform=p["platform"], sha256=p["sha256"])
                  for p in receipt["linked"]], bodies=proofs, x86_bytes=sizes, rejected=rejected, instructions=attacked,
                  translations=translations, relocation=moved, independent=replay, c_cases=65536, rust_cases=65536,
                  edits=call_loop(s))
    return result
