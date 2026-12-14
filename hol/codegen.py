import hashlib
import json
import runpy
import sys
from pathlib import Path


def codegen_loop(s):
    trial = s.measurements("codegen")
    trial.env["PEL_OPT"] = "flow"
    app = application(s, "branchlib", "first_gap", "gap")
    file = app / "main.pel"
    original = file.read_text()
    linked = app / "build" / app.name
    basic = trial.build("basic", app, shape="arm64", PEL_OPT="basic")
    size = linked.stat().st_size
    flow = trial.build("flow", app, shape="arm64")
    require(size > linked.stat().st_size and basic["code"] != flow["code"], "loop reduction missing")
    sizes = [size, linked.stat().st_size]
    keep = {"vocab_digits", "main_face", "main_shape", "main_facts"}
    changed = {"main_body", "main_code", "program"}
    hashes = basic["proof_sha256"]
    require(hashes.keys() == flow["proof_sha256"].keys() == keep | changed
            and {p for p in hashes if hashes[p] == flow["proof_sha256"][p]} == keep,
            "unexpected code or contract proof reuse")
    require(trial.build("repeat", app, shape="arm64", PEL_NO_SEARCH="1") == flow, "loop changed on repeat")
    require(trial.build("undo", app, shape="arm64", PEL_OPT="basic", PEL_NO_SEARCH="1") == basic,
            "baseline bytes or proofs changed")
    require(trial.build("redo", app, shape="arm64", PEL_NO_SEARCH="1") == flow, "redo changed output")
    file.write_text(original.replace("r <= data.len(),", "r <= data.len(), r < data.len() ==> 0 < data.len(),"))
    contract = trial.build("contract", app, shape="arm64")
    require(contract["code"] == flow["code"]
            and contract["proof_sha256"]["main_face"] != flow["proof_sha256"]["main_face"]
            and contract["proof_sha256"]["main_code"] == flow["proof_sha256"]["main_code"],
            "unexpected invalidation after contract change")
    file.write_text(original.replace("limit < data[i] as usize", "limit <= data[i] as usize"))
    trial.build("invalid", app, shape="arm64", reject="postcondition does not follow")
    require(not (app / "build/main_body.holproof").exists() and sha(linked) == flow["code"]["arm64-function"],
            "invalid branch replaced the executable or retained a proof")
    file.write_text(original)
    require(trial.build("restore", app, shape="arm64", PEL_NO_SEARCH="1") == flow, "wrong output after recovery")
    trial.replay("replay", app)
    return dict(basic=basic["code"], flow=flow["code"], bytes=sizes, replay=trial.rows["replay"]["replay"])


def proof_plan(name, after, stable):
    if after == "inlined":
        modules = {
            "compose_blend": ["pair_scale", "plus", "times"],
            "compose_difference": ["minus", "plus"],
            "compose_longest": ["largest"],
            "compose_pair_scale": ["plus", "times"],
            "compose_remaining": ["minus"],
            "compose_row_at": ["plus", "times"],
        }[name]
        docs = {"body", "code", "face", "facts", "shape"}
        base = {"program", "vocab_digits"}
        for m in ["main", *modules]:
            base.update(m + "_" + k for k in docs)
            if m not in ("main", "pair_scale"):
                base.add(m + "_steps")
        fresh = {"combined_entry_" + k for k in docs | {"steps"}}
        change = {"program"}
        same = base - change
    else:
        change = {"main_code", "main_facts", "main_steps", "main_body", "program"}
        base = change | {"main_face", "main_shape", "vocab_digits"}
        fresh = set()
        same = base - change
        if after in ("flow", "rotated"):
            same.add("main_facts")
    if stable:
        fresh, change, same = set(), set(), base
    return dict(before=base, after=base | fresh, same=same, forward=fresh | change, undo=change)


def library_pair(s, library, before, after, *, stable=(), inspect=None, same_size=False, mismatch=0):
    app = s.example(library + "lib")
    policy = CLIENTS / (library + ".policy")
    names = set(json.loads(policy.read_bytes())["exports"])
    plans = {n: proof_plan(n, after, n in stable) for n in names}
    jobs = ("--jobs", "2", "--json")
    draft = s.work / "draft.policy"
    baseline = dict(PEL_OPT=before)
    modes = {"flow": "flow", "selected": "integer", "rotated": "loop"}
    current = dict(PEL_OPT=modes[after]) if after in modes else {}
    record = json.loads(s.run(s.pel, "policy", "--lib", app, "-o", draft, *jobs, env=baseline, name="baseline policy"))
    require(record["policy_sha256"] == sha(policy) == sha(draft), library + " contract differs")

    def build(mode, settings):
        kit = s.work / (mode + ".kit")
        built = json.loads(s.run(s.pel, "build", "--lib", app, "--policy", policy, "-o", kit, *jobs,
                                 env=settings, name="build " + mode))
        work = built["proof_work"]
        require(built["verified"] and built["name"] == library and built["policy_sha256"] == sha(policy)
                and names == built["body_sha256"].keys() == work.keys(), "incomplete build " + library)
        for name, item in work.items():
            plan = plans[name]
            invalidated = plan["forward"] if mode == after else plan["undo"] if mode == "undo" else set()
            expected = plan["before"] if mode in (before, "undo") else plan["after"]
            require(sorted(invalidated) == item["regenerated"] and sorted(expected - invalidated) == item["reused"],
                    f"wrong proof invalidation for {name} at {mode}")
        return kit, built

    kits, clients, builds, results = {}, {}, {}, {}
    for mode, settings in ((before, baseline), (after, current)):
        kit, built = build(mode, settings)
        kits[mode], builds[mode] = kit, built
        hosts = clients[mode] = s.link(CLIENTS / (library + ".c"), kit, library,
                                       library + "-" + mode, CLIENTS / (library + ".rs"))
        checked = s.verify(kit, policy, hosts)
        require(checked["body_sha256"] == built["body_sha256"] and names == checked["exports"].keys(),
                "receipt differs from build " + library)
        roots = {library + "_" + p.parent.name: p for p in sorted(app.glob("build/library-1/*/*/build"))}
        require(names == roots.keys(), "missing library projects " + library)
        sizes, proofs = {}, {}
        for name, folder in roots.items():
            report = json.loads((folder / "report.json").read_bytes())
            binary = folder / folder.parent.name
            proofs[name] = {p.stem: sha(p) for p in folder.glob("*.holproof")}
            sizes[name] = binary.stat().st_size
            require(not any(report[k] for k in ("given", "free", "open", "assumptions")) and report["exact"]
                    and report["linked_bytes"] == sizes[name] and sha(binary) == built["body_sha256"][name]
                    and proofs[name].keys() == plans[name]["before" if mode == before else "after"],
                    "non-compiled or incomplete body " + name)
        translations = dual_translations(s, app, len(names))
        out = s.run(sys.executable, "-I", "-B", s.share / "hol/checkall.py", "--go", s.bin / "pel-check",
                    "--py", "all", "--jobs", "2", "--log", s.work / ("independent-" + mode), *roots.values(),
                    name="independent replay " + library + "-" + mode)
        replay = out.decode().strip().splitlines()[-1]
        check_replay(mode, replay, "all")
        results[mode] = dict(exports=checked["exports"], sizes=sizes, proofs=proofs, translations=translations,
                             independent=replay, linked=[dict(platform=x["platform"], sha256=x["sha256"])
                                                          for x in checked["linked"]])
        if inspect:
            results[mode].update(inspect(s, mode, roots))
    for name in names:
        a, b = (results[mode]["proofs"][name] for mode in (before, after))
        x, y = (results[mode]["sizes"][name] for mode in (before, after))
        if name in stable:
            require(x == y and a == b, "stable function changed " + name)
        else:
            equal = {p for p in a if a[p] == b[p]}
            size_ok = x == y if same_size else x > y
            require(size_ok and equal == plans[name]["same"], "unexpected proof or code change " + name)
    switches = {}
    for step, mode, settings in (("repeat", after, current), ("undo", before, baseline)):
        _, built = build(step, settings)
        require(all(built[k] == builds[mode][k] for k in ("body_sha256", "files_sha256", "exports")),
                "changed bytes or receipt on " + step)
        switches[step] = built["proof_work"]
    for a, b in ((before, after), (after, before)):
        s.verify(kits[a], policy, [clients[b][mismatch]], reject="linked bytes differ for " + library + "_")
    if after == "inlined":
        s.verify(kits[before], policy, [clients[after][0]], reject="symbol is outside text: compose_blend")
        s.verify(kits[after], policy, [clients[before][0]], reject="linked bytes differ for compose_blend")
    return dict(policy_sha256=sha(policy), modes=results, switches=switches,
                **{after + "_work": builds[after]["proof_work"]})


def codegen(s):
    pair = library_pair(s, "branch", "basic", "flow")
    return dict(pair, c_cases=513 * 32, rust_cases=65536, edits=codegen_loop(s))


def integer_inspect(s, mode, roots):
    names = {"choices", "integerops"}
    rules = {}
    for name, folder in sorted(roots.items()):
        for line in (folder / "main_body.uses").read_text().splitlines():
            lib = Path(line)
            if lib.stem not in names:
                continue
            proof = lib.with_suffix(".holproof")
            entry = rules.setdefault(lib.stem, dict(sha256=sha(proof), bytes=proof.stat().st_size, users=[]))
            require(entry["sha256"] == sha(proof), "duplicate rule proof for " + lib.stem)
            entry["users"].append(name)
    if mode == "flow":
        require(not rules, "integer rules imported by baseline")
        return dict(rules={})
    obj = s.work / "encoding.o"
    src = CLIENTS / "integer.s"
    s.run("cc", "-arch", "arm64", "-c", src, "-o", obj, name="reference assembly")
    dump = s.run("otool", "-t", obj).decode().splitlines()[2:]
    expected = b"".join(int(x, 16).to_bytes(4, "little") for line in dump for x in line.split()[1:])
    images = [(folder / folder.parent.name).read_bytes() for _, folder in sorted(roots.items())]
    require(expected == b"".join(images) and names == rules.keys(), "integer encoding or shared rules differ")
    return dict(rules=rules, oracle=dict(source_sha256=sha(src), bytes=len(expected),
                                        image_sha256=hashlib.sha256(expected).hexdigest()))


def integer(s):
    pair = library_pair(s, "integer", "flow", "selected", stable={"integer_product"}, inspect=integer_inspect)
    edits = integer_loop(s)
    roots = [s.work / name / "build" for name in ("edit-signed_pick", "edit-same", "edit-join", "edit-accum", "inside", "outside", "reflect-limit")]
    out = s.run(sys.executable, "-I", "-B", s.share / "hol/checkall.py", "--go", s.bin / "pel-check",
                "--py", "all", "--jobs", "2", "--log", s.work / "independent-drivers", *roots,
                name="independent integer rules and driver predicates")
    drivers = out.decode().strip().splitlines()[-1]
    check_replay("integer drivers", drivers, "all")
    return dict(pair, c_cases=15 ** 3, rust_cases=65536, edits=edits, drivers=drivers)


def guards(s, trial):
    def run(name, app, **settings):
        return trial.build(name, app, shape="arm64", **settings)
    source = application(s, "branchlib", "mask", "inside")
    raw = (source / "main.pel").read_text()
    other = (raw.replace("marked", "outside").replace("lo <= x && x < hi", "x < lo || hi < x")
             .replace("out[j] == 1", "out[j] == data[j]").replace("out[i] = 1;", "out[i] = data[i];"))
    results = {}
    for label, text, edit in (("inside", raw, ("out[i] = 1;", "out[i] = 2;")),
                              ("outside", other, ("hi < x {", "hi <= x {"))):
        app = source if label == "inside" else application(s, "branchlib", "mask", label)
        config = app / "pel.toml"
        config.write_text(config.read_text() + 'path = "driver"\n')
        main = app / "main.pel"
        main.write_text(text)
        initial = run(label, app)
        receipt = json.loads((app / "build/report.json").read_bytes())
        image = app / "build" / label
        require(receipt["exact"] and receipt["result_fixed"] and not any(receipt[k] for k in ("given", "free", "open", "assumptions"))
                and "drive [pel_main" in (app / "build/main_body.thy").read_text(), "missing guarded loop " + label)
        require(text.count(edit[0]) == 1, "mutation did not apply")
        main.write_text(text.replace(*edit))
        run(label + "_invalid", app, reject="invariant")
        require(sha(image) == initial["code"]["arm64-function"]
                and not any((app / "build" / proof).exists() for proof in ("main_body.holproof", "program.holproof")),
                "guard failure retained the wrong image or a stale proof")
        main.write_text(text)
        require(run(label + "_restore", app, PEL_NO_SEARCH="1") == initial, "guard recovery changed bytes or proofs")
        results[label] = dict(bytes=image.stat().st_size, code=sha(image), body=sha(app / "build/main_body.holproof"),
                              restored=trial.rows[label + "_restore"]["proofs"]["hits"])
    return results


def integer_loop(s):
    trial = s.measurements("integer")
    trial.env["PEL_OPT"] = "integer"
    apps = {n: application(s, "integerlib", n, "edit-" + n) for n in ("signed_pick", "same", "join", "accum")}
    app = apps["signed_pick"]
    file = app / "main.pel"
    original = file.read_text()
    binary = app / "build" / app.name
    flow = trial.build("flow", app, shape="arm64", PEL_OPT="flow")
    sizes = [binary.stat().st_size]
    selected = trial.build("selected", app, shape="arm64")
    sizes.append(binary.stat().st_size)
    require(sizes[1] < sizes[0] and selected["code"] != flow["code"], "conditional selection missing")
    for step, expected, settings in (("repeat", selected, {}), ("undo", flow, dict(PEL_OPT="flow")), ("redo", selected, {})):
        require(trial.build(step, app, shape="arm64", PEL_NO_SEARCH="1", **settings) == expected,
                "changed proof or code on " + step)
    cache = Path(trial.env["PEL_CACHE"])
    rules = {}
    reuse = {}
    for tag, first, second in (("choices", "signed_pick", "same"), ("integerops", "join", "accum")):
        if first != "signed_pick":
            trial.build(first, apps[first], shape="arm64")
        proof, = cache.glob("extension-" + tag + "-*/" + tag + ".holproof")
        data = proof.read_bytes()
        record = proof.stat()
        result = trial.build(second, apps[second], shape="arm64")
        rules[tag] = dict(sha256=sha(proof), bytes=len(data))
        require(record.st_mtime_ns == proof.stat().st_mtime_ns and record.st_ino == proof.stat().st_ino
                and data == proof.read_bytes() and len(data) > 1024, "duplicated rule " + tag)
        for project in (apps[first], apps[second]):
            imports = (project / "build/main_body.uses").read_text().splitlines()
            require(imports.count(str(proof.with_suffix(".lib").resolve())) == 1, "wrong rule dependencies")
        altered = bytearray(data)
        altered[len(data) // 2] ^= 1
        proof.write_bytes(altered)
        rules[tag]["damaged_sha256"] = sha(proof)
        restored = trial.build("repair_" + tag, apps[second], shape="arm64")
        require(result == restored and proof.read_bytes() == data, "rule not repaired " + tag)
        rules[tag]["restored_sha256"] = sha(proof)
        reuse[second] = result["code"]
    file.write_text(original.replace("if x < y {", "if x <= y {"))
    trial.build("invalid", app, shape="arm64", reject="postcondition does not follow")
    require(not (app / "build/main_body.holproof").exists() and sha(binary) == selected["code"]["arm64-function"],
            "wrong tie was accepted or stale proof left behind")
    file.write_text(original)
    require(trial.build("restore", app, shape="arm64", PEL_NO_SEARCH="1") == selected, "failed to restore selection")
    trial.replay("replay", app)
    limit = sizes[1] // 4
    require(trial.build("below", app, shape="arm64", PEL_REFLECT_MIN=str(limit + 1), PEL_NO_SEARCH="1") == selected,
            "short selection did not reuse the same proof")
    other = application(s, "integerlib", "signed_pick", "reflect-limit")
    alt = trial.build("at_limit", other, shape="arm64", PEL_REFLECT_MIN=str(limit))
    body = alt["proof_sha256"]["main_body"]
    require(alt["code"] == flow["code"] and body != flow["proof_sha256"]["main_body"]
            and "reflect [pel_main]" in (other / "build/main_body.thy").read_text(), "reflection threshold ignored")
    boundary = dict(limit=limit, below=selected["code"], at_limit=alt["code"],
                    body=body, baseline=flow["proof_sha256"]["main_body"])
    return dict(flow=flow["code"], selected=selected["code"], bytes=sizes, boundary=boundary,
                rules=rules, reuse=reuse, guards=guards(s, trial),
                replay=trial.rows["replay"]["replay"])


def loop_inspect(s, mode, roots):
    return dict(loops={name: dict(bytes=(path / path.parent.name).read_bytes().hex(),
                                  bound=json.loads((path / "report.json").read_bytes())["steps_bound"])
                       for name, path in roots.items()})


def branch_exits(s):
    checks = runpy.run_path(str(s.share / "hol/loopcheck.py"))
    entries, projects = {}, []
    for name in checks["EXIT_FUNCTIONS"]:
        source = s.share / "examples" / checks["EXIT_FUNCTIONS"][name] / (name + ".pel")
        variants = entries[name] = {}
        for mode, env in (("integer", {"PEL_OPT": "integer"}), ("loop", {"PEL_OPT": "loop"}),
                          ("driver", {"PEL_OPT": "loop", "PEL_OLD": "0"})):
            app = s.work / (mode + "_" + name)
            app.mkdir()
            projects.append(app)
            (app / "pel.toml").write_text('target = "function"\nexact = true\n')
            text = source.read_text()
            require(text.count("fn " + name + "(") == 1, "missing exit input")
            (app / "main.pel").write_text(text.replace("fn " + name + "(", "fn main("))
            s.run(s.pel, "build", app, env=dict(env, PEL_FAST="1", PEL_NO_DIAGNOSE="1"), name="exit " + app.name)
            build = app / "build"
            output = build / app.name
            raw = output.read_bytes()
            report = json.loads((build / "report.json").read_bytes())
            target, = report["targets"]
            require(target["sha256"] == sha(output) and (build / "program.bin").read_bytes() == raw
                    and len(raw) == report["linked_bytes"] and target["target"] == "arm64-function"
                    and target["entry_theorem"] == report["contract_theorem"] == "program_machine_code"
                    and not any(report[key] for key in ("free", "given", "open", "assumptions")) and report["exact"],
                    "invalid loop exit output")
            deps = {Path(p).stem for p in (build / "main_body.uses").read_text().splitlines()}
            variants[mode] = dict(size=len(raw), bytes=raw.hex(), sha256=target["sha256"],
                                  bound=report["steps_bound"], source=sha(source),
                                  proofs={p.stem: sha(p) for p in build.glob("*.holproof")},
                                  rules=sorted(deps & {"branchops", "branchsteps"}))
    translations = dual_translations(s, s.work, 0, *projects)
    replay = s.run(sys.executable, "-I", "-B", s.share / "hol/checkall.py", "--go", s.bin / "pel-check",
                   "--py", "all", "--jobs", "2", "--log", s.work / "independent-exits",
                   *(p / "build" for p in projects), name="independent replay of early exits").decode().strip().splitlines()[-1]
    check_replay("early exits", replay, "all")
    return dict(functions=entries, profiles=checks["exit_profiles"](entries), translations=translations, independent=replay)


def rotation(s):
    stable = {"loop_width", "loop_mismatch"}
    pair = library_pair(s, "loop", "integer", "rotated", stable=stable, inspect=loop_inspect, same_size=True)
    check = runpy.run_path(str(s.share / "hol/loopcheck.py"))
    names = pair["modes"]["rotated"]["exports"].keys() - stable
    profiles = check["compare_images"](pair["modes"], names)
    return dict(pair, c_cases=514 * 8, rust_cases=16384, edits=rotation_loop(s), profiles=profiles, exits=branch_exits(s))


def rotation_loop(s):
    trial = s.measurements("loop")
    app = application(s, "looplib", "zip_add", "zip")
    path = app / "main.pel"
    source = path.read_text()
    binary = app / "build" / app.name
    snapshots, images, sizes = [], [], []
    for name, settings in (("integer", dict(PEL_OPT="integer")), ("rotated", {})):
        snapshots.append(trial.build(name, app, shape="arm64", **settings))
        sizes.append(binary.stat().st_size)
        bound = json.loads((app / "build/report.json").read_bytes())["steps_bound"]
        body = app / "build/main_body"
        require("have lp0 " in body.with_suffix(".thy").read_text(), "missing loop invariant " + name)
        images.append(dict(bytes=binary.read_bytes().hex(), bound=bound, body=sha(body.with_suffix(".holproof"))))
    baseline, rotated = snapshots
    require(baseline["code"] != rotated["code"] and sizes[0] == sizes[1], "missing rotation")
    for step, expected, settings in (("repeat", rotated, {}), ("undo", baseline, dict(PEL_OPT="integer")),
                                     ("redo", rotated, {})):
        require(trial.build(step, app, shape="arm64", PEL_NO_SEARCH="1", **settings) == expected,
                "non-reproducible loop proofs " + step)
    old = "a.len() <= b.len(),"
    path.write_text(source.replace(old, "a.len() == b.len(),"))
    revised = trial.build("contract", app, shape="arm64")
    require(revised["code"] == rotated["code"] and revised["proof_sha256"]["main_face"]
            != rotated["proof_sha256"]["main_face"], "missing loop contract change")
    path.write_text(source.replace("(x + y) as u64", "(x + y + 1) as u64"))
    trial.build("wrong_value", app, shape="arm64", reject="the loop invariant at")
    require(not (app / "build/main_body.holproof").exists() and sha(binary) == rotated["code"]["arm64-function"],
            "incorrect loop replaced executable")
    path.write_text(source.replace("while i < a.len()", "while i <= a.len()"))
    trial.build("wrong_guard", app, shape="arm64", reject="a condition is not provable")
    cause = (trial.work / "wrong_guard.log").read_text()
    require(any("could not show:" in row and " < a.len()" in row for row in cause.splitlines()),
            "missing proof of the read boundary")
    require(not (app / "build/main_body.holproof").exists() and sha(binary) == rotated["code"]["arm64-function"],
            "invalid bound replaced executable")
    path.write_text(source)
    require(trial.build("restore", app, shape="arm64", PEL_NO_SEARCH="1") == rotated, "failed restoration")
    trial.replay("replay", app)
    return dict(integer=baseline["code"], rotated=rotated["code"], bytes=sizes, images=images,
                replay=trial.rows["replay"]["replay"])



def composition_images(modes):
    sizes = {}
    for mode, row in modes.items():
        require(row["images"].keys() == row["exports"].keys(), "incomplete image list")
        for name, image in row["images"].items():
            body = bytes.fromhex(image)
            require(hashlib.sha256(body).hexdigest() == row["exports"][name]["function_sha256"]
                    and len(body) == row["sizes"][name] and len(body) % 4 == 0, "wrong image for " + name)
            if mode != "inlined" or name == "compose_longest":
                continue
            words = [int.from_bytes(body[p:p + 4], "little") for p in range(0, len(body), 4)]
            require(len(words) > 1 and words[-1] == 0xd65f03c0, "missing return for " + name)
            for word in words[:-1]:
                require(word & 0xffe0fc00 in (0x8b000000, 0xcb000000) or word & 0xffe08000 == 0x9b000000,
                        "expected register arithmetic in " + name)
            sizes[name] = len(words)
    return sizes


def composition_inspect(s, mode, roots):
    locks, images = {}, {}
    for name, folder in roots.items():
        program = (folder / "program.thy").read_text()
        uses = {Path(x).stem for x in (folder / "program.uses").read_text().splitlines()}
        expected = proof_plan(name, "inlined", name == "compose_longest")
        active = expected["after" if mode == "inlined" else "before"]
        locks[name] = [sha(folder.parent / ("approved." + ext)) for ext in ("text", "lock")]
        images[name] = (folder / folder.parent.name).read_bytes().hex()
        require({k for k in active if k.endswith(("_body", "_face", "_code"))} <= uses,
                "unproved or unlinked helper " + name)
        require("combined_entry." not in (folder.parent / "approved.text").read_text(), "internal approval " + name)
        folded = "combined_entry_body" in active
        require(("theorem program_leaf_contract:" in program) == folded and
                ("combined_entry_body" in uses) == folded, "wrong entry proof for " + name)
        if folded:
            require("arm_std 0 pel_main_writes quiet (lift_z pel_main_spec) p" in program
                    and "pel_combined_entry_spec = pel_main_spec" in program
                    and "pel_combined_entry_writes = pel_main_writes" in program,
                    "missing zero-stack contract for " + name)
    if mode == "inlined":
        folder = roots["compose_blend"]
        for file, target, change in (("combined_entry_face.thy", "v_x + v_y", "v_x + v_x"),
                                     ("program.thy", "pel_combined_entry_spec = pel_main_spec",
                                      "pel_combined_entry_spec = pel_plus_spec")):
            path = folder / file
            original = path.read_text()
            require(target in original, "missing entry contract")
            try:
                path.write_text(original.replace(target, change, 1))
                s.run(sys.executable, "-I", "-B", s.share / "hol/roundtrip.py", "--quiet", folder.parent, folder,
                      reject="combined_entry: no such function in the source", name="wrong entry " + file)
            finally:
                path.write_text(original)
    return dict(locks=locks, images=images)


def composition(s):
    pair = library_pair(s, "compose", "loop", "inlined", stable={"compose_longest"}, inspect=composition_inspect, mismatch=1)
    require(pair["modes"]["loop"]["locks"] == pair["modes"]["inlined"]["locks"], "approval changed")
    lengths = composition_images(pair["modes"])
    return dict(pair, c_cases=15 ** 3, rust_cases=65536, edits=composition_loop(s), instructions=lengths)


def composition_loop(s):
    trial = s.measurements("compose")
    app = application(s, "composelib", "blend", "blend")
    helper, main = (app / n for n in ("pair_scale.pel", "main.pel"))
    source, entry = helper.read_text(), main.read_text()
    binary = app / "build" / app.name

    def run(label, **kwargs):
        return trial.build(label, app, shape="arm64", **kwargs)

    baseline = run("loop", PEL_OPT="loop")
    original = binary.stat().st_size
    packed = run("inlined")
    sizes = [original, binary.stat().st_size]
    require(sizes[0] > sizes[1] and "combined_entry_body" in packed["proof_sha256"], "missing combined proof")
    require(run("repeat", PEL_NO_SEARCH="1") == packed, "changed on repeat")
    require(run("undo", PEL_OPT="loop", PEL_NO_SEARCH="1") == baseline, "different baseline")
    require(run("redo", PEL_NO_SEARCH="1") == packed, "different inline proof")
    helper.write_text(source.replace("plus(a, b)", "plus(b, a)"))
    changed = run("implementation")
    same = {k for k, v in packed["proof_sha256"].items() if changed["proof_sha256"].get(k) == v}
    require({"main_body", "plus_body", "times_body", "pair_scale_face", "combined_entry_face"} <= same
            and not ({"pair_scale_body", "combined_entry_body", "program"} & same)
            and changed["code"] != packed["code"], "wrong implementation reuse")
    helper.write_text(source)
    require(run("revert", PEL_NO_SEARCH="1") == packed, "could not restore helper")
    cases = (("unused", main, entry.replace("let value =", "let ignored = plus(x, x);\n    let value ="),
              "what plus requires does not follow", "main"),
             ("invalid", helper, source.replace("return times(sum, scale);", "return times(b, scale);"),
              "postcondition does not follow", "pair_scale"))
    for label, file, change, reason, failed in cases:
        backup = file.read_text()
        file.write_text(change)
        run(label, reject=reason)
        failure = (trial.work / (label + ".log")).read_text()
        require("error: " + failed + ":" in failure and "combined_entry: no proof" not in failure
                and not (app / "build" / (failed + "_body.holproof")).exists()
                and sha(binary) == packed["code"]["arm64-function"], "invalid call replaced evidence")
        file.write_text(backup)
        require(run("restore_" + label, PEL_NO_SEARCH="1") == packed, "failed restoration of " + label)
    trial.replay("replay", app)
    return dict(loop=baseline["code"], inlined=packed["code"], bytes=sizes, changed=changed["code"],
                same=sorted(same), replay=trial.rows["replay"]["replay"])
