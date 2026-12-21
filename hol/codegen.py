import hashlib
import json
import re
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
    if after in ("ranges", "bulk"):
        target = name.removeprefix("ranges_")
        bits = "64" if target.endswith("64") else "8"
        generic = {"within": "copy_within", "from": "copy_from", "fill": "fill_range"}[target.removesuffix(bits)]
        leaf = generic + "__pel_u" + bits
        base = {"vocab_digits", "program", leaf + "_steps"}
        base.update(module + "_" + part for module in ("main", leaf)
                    for part in ("code", "body", "facts", "face", "shape"))
        fresh, change = set(), {"program"}
        if after == "bulk":
            change.update(leaf + "_" + part for part in ("code", "body", "facts", "steps"))
        same = base - change
    elif after == "inlined":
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


def library_pair(s, library, before, after, *, stable=(), inspect=None, same_size=False, mismatch=0, grows=(), phase=None):
    phase = phase or library
    app = s.example(library + "lib")
    policy = CLIENTS / (library + ".policy")
    names = set(json.loads(policy.read_bytes())["exports"])
    plans = {n: proof_plan(n, after, n in stable) for n in names}
    jobs = ("--jobs", "2", "--json")
    draft = s.work / "draft.policy"
    baseline = dict(PEL_OPT=before)
    modes = {"flow": "flow", "selected": "integer", "rotated": "loop", "inlined": "inline", "packed": "packed", "stores": "stores",
             "ranges": "ranges", "bulk": "bulk"}
    current = dict(PEL_OPT=modes[after]) if after in modes else {}
    record = json.loads(s.run(s.pel, "policy", "--lib", app, "-o", draft, *jobs, env=baseline, name="baseline policy"))
    require(record["policy_sha256"] == sha(policy) == sha(draft), library + " contract differs")

    require(record["staged_approvals"] == dict.fromkeys(names, "new"), "policy reused an approval")
    broken = {}
    if library == "branch":
        staged = {library + "_" + p.parent.name: p.parent for p in app.glob("build/library-1/*/*/main.pel")}
        require(staged.keys() == names, "missing staged export")
        for symbol, suffix, damage in zip(sorted(names), ("lock", "text", "lock", "text"), (True, True, False, False)):
            entry = staged[symbol] / ("approved." + suffix)
            broken[symbol] = (entry, entry.read_bytes())
            if damage:
                entry.write_bytes(b"unreadable")
            else:
                entry.unlink()

    def build(mode, settings):
        kit = s.work / (mode + ".kit")
        built = json.loads(s.run(s.pel, "build", "--lib", app, "--policy", policy, "-o", kit, *jobs,
                                 env=settings, name="build " + mode))
        if mode in (before, "repeat"):
            invalid = broken if mode == before else {}
            expected = {x: "new" if x in invalid else "retained" for x in names}
            require(built["staged_approvals"] == expected, "wrong staged approval reuse for " + mode)
            require(all(p.read_bytes() == old for p, old in invalid.values()), "damaged approval was not restored")
        if mode in (after, "undo") and after == "bulk":
            expected = {x: "retained" if x in stable else "new" for x in names}
            require(built["staged_approvals"] == expected, "stale step approval for " + mode)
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
                                       phase + "-" + mode, CLIENTS / (library + ".rs"))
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
            size_ok = x == y if same_size else x < y if name in grows else x > y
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
    return rule_inspect(s, mode, roots, {"choices", "integerops"}, "flow", "integer")


def rule_files(roots, names):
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
    return rules


def rule_inspect(s, mode, roots, names, baseline, library):
    rules = rule_files(roots, names)
    if mode == baseline:
        require(not rules, library + " rules imported by baseline")
        return dict(rules={})
    obj = s.work / "encoding.o"
    src = CLIENTS / (library + ".s")
    s.run("cc", "-arch", "arm64", "-c", src, "-o", obj, name="reference assembly")
    dump = s.run("otool", "-t", obj).decode().splitlines()[2:]
    expected = b"".join(int(x, 16).to_bytes(4, "little") for line in dump for x in line.split()[1:])
    images = [(folder / folder.parent.name).read_bytes() for _, folder in sorted(roots.items())]
    require(expected == b"".join(images) and names == rules.keys(), library + " encoding or shared rules differ")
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
                      reject="combined_entry: implementation contract differs from main", name="wrong entry " + file)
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


def packed_inspect(s, mode, roots):
    return rule_inspect(s, mode, roots, {"packed"}, "inline", "packed")


def packed(s):
    pair = library_pair(s, "packed", "inline", "packed", stable={"packed_gapped", "packed_split"},
                        inspect=packed_inspect, mismatch=1)
    return dict(pair, c_cases=514 * 16, rust_cases=32768, edits=packed_loop(s))


def stores_inspect(s, mode, roots):
    result = rule_inspect(s, mode, roots, {"packed", "stores"}, "packed", "stores")
    result["updates"] = rule_files(roots, {"written"})["written"]
    return result


def stores(s):
    pair = library_pair(s, "stores", "packed", "stores", stable={"stores_gap", "stores_two"},
                        inspect=stores_inspect, mismatch=1)
    return dict(pair, c_cases=514 * 16, rust_cases=32768, edits=stores_loop(s))


def stores_loop(s):
    return transfer_loop(s, "packed", "stores", "emit16", "send64", "out", "W",
                         "out[i] = value as u8;", "out[i] = (value / 256) as u8;")


def packed_loop(s):
    return transfer_loop(s, "inline", "packed", "little16", "network64", "data", "R",
                         "return (data[i] as usize) + (data[i + 1] as usize) * 256;",
                         "return (data[i] as usize) * 256 + (data[i + 1] as usize);")


def transfer_loop(s, baseline, mode, small, wide, buf, permission, good, bad):
    trial = s.measurements(mode)
    trial.env.pop("PEL_OLD", None)
    app = application(s, mode + "lib", small, "little")
    other = application(s, mode + "lib", wide, "network")
    file = app / "main.pel"
    original = file.read_text()
    binary = app / "build" / app.name
    before = trial.build(baseline, app, shape="arm64", PEL_OPT=baseline)
    sizes = [binary.stat().st_size]
    after = trial.build(mode, app, shape="arm64", PEL_OPT=mode)
    sizes.append(binary.stat().st_size)
    require(sizes[0] > sizes[1] and before["code"] != after["code"], "missing wide access")
    for label, expected, level in (("repeat", after, mode), ("undo", before, baseline), ("redo", after, mode)):
        require(trial.build(label, app, shape="arm64", PEL_NO_SEARCH="1", PEL_OPT=level) == expected,
                "different access on " + label)
    cache = Path(trial.env["PEL_CACHE"])
    proof, = cache.glob(f"extension-{mode}-*/{mode}.holproof")
    body = proof.read_bytes()
    record = proof.stat()
    second = trial.build("reuse", other, shape="arm64", PEL_OPT=mode)
    require(record.st_ino == proof.stat().st_ino and record.st_mtime_ns == proof.stat().st_mtime_ns
            and proof.read_bytes() == body, "shared byte rules rebuilt")
    for project in (app, other):
        deps = (project / "build/main_body.uses").read_text().splitlines()
        require(deps.count(str(proof.with_suffix(".lib").resolve())) == 1, "missing byte dependency")
    source = app / "build"
    deps = (source / "program.uses").read_text().splitlines()
    require(deps.count(str(proof.with_suffix(".lib").resolve())) == 1, "link lacks byte dependency")
    options = [x for dep in deps if Path(dep).stem != mode for x in ("--use", dep)]
    command = "link without store rules" if mode == "stores" else "link without byte rules"
    s.run(s.bin / "pel-prover", *options, source / "program.thy", name=command,
          reject="main_body.lib was proved against a library that is missing or different")
    rule = dict(sha256=sha(proof), bytes=len(body))
    proof.unlink()
    require(trial.build("recover", other, shape="arm64", PEL_OPT=mode) == second and proof.read_bytes() == body,
            "missing byte rules accepted")
    rule["recovered_sha256"] = sha(proof)
    damaged = bytearray(body)
    damaged[len(body) // 2] ^= 1
    proof.write_bytes(damaged)
    rule["damaged_sha256"] = sha(proof)
    require(trial.build("repair", app, shape="arm64", PEL_OPT=mode) == after and proof.read_bytes() == body,
            "damaged byte rules accepted")
    rule["restored_sha256"] = sha(proof)
    limit = f"i + 2 <= {buf}.len()"
    require(good in original and limit in original, "missing transfer edit")
    file.write_text(original.replace(good, bad))
    trial.build("invalid", app, shape="arm64", reject="the ensures of main at this return", PEL_OPT=mode)
    require(not (app / "build/main_body.holproof").exists() and sha(binary) == after["code"]["arm64-function"],
            "incorrect byte value replaced the result")
    file.write_text(original.replace(limit, f"i + 1 <= {buf}.len()"))
    trial.build("short", app, shape="arm64", reject="the next state needs", PEL_OPT=mode)
    require(f"!j. j < 2 ==> {permission} " in (trial.work / "short.log").read_text()
            and not (app / "build/main_body.holproof").exists() and sha(binary) == after["code"]["arm64-function"],
            "missing byte permission accepted")
    file.write_text(original)
    require(trial.build("restore", app, shape="arm64", PEL_NO_SEARCH="1", PEL_OPT=mode) == after,
            "byte order not restored")
    trial.replay("replay", app)
    return {baseline: before["code"], mode: after["code"], "bytes": sizes, "rule": rule,
            "reused": second["code"], "replay": trial.rows["replay"]["replay"]}


def ranges_inspect(s, mode, roots):
    approvals, entries, bounds, rejected_steps = {}, {}, {}, []
    for name, build in roots.items():
        approvals[name] = [sha(build.parent / ("approved." + suffix)) for suffix in ("lock", "text")]
        modules = {p.stem.removesuffix("_code") for p in build.glob("*_code.holproof")}
        leaf, = sorted(modules - {"main"})
        uses = {Path(file).stem for file in (build / "program.uses").read_text().splitlines()}
        program = (build / "program.thy").read_text()
        entry = mode == "ranges" and name != "ranges_fill8"
        require({m + "_" + f for m in modules for f in ("body", "code", "face")} <= uses,
                "missing checked call in " + name)
        require(("theorem program_leaf_contract:" in program) == entry, "unexpected entry contract " + name)
        if entry:
            require(all(f'"pel_{leaf}_{part} = pel_main_{part}"' in program for part in ("writes", "spec"))
                    and "arm_std 0 pel_main_writes quiet (lift_z pel_main_spec) p" in program
                    and "pel_main_machine" not in program, "missing shared implementation " + name)
        entries[name] = leaf if entry else "main"
        info = json.loads((build / (leaf + ".freedom.json")).read_bytes())["steps"]
        require(info.get("theorem") == "pel_" + leaf + "_steps" and info["bound"]
                and (build / (leaf + "_steps.holproof")).is_file(), "missing step bound for " + name)
        bounds[name] = info
        if mode == "ranges" and info["loops"] > 1:
            proof = build / (leaf + "_steps.thy")
            body = proof.read_text()
            limit = info["bound"]
            require(limit == "((3 + 9) + (9 * (r 4)))" and limit in body, "unexpected direction cost")
            wrong = s.work / (leaf + "_short.thy")
            wrong.write_text(body.replace(limit, "((3 + 9) + (8 * (r 4)))"))
            uses = (build / (leaf + "_steps.uses")).read_text().splitlines()
            args = [x for p in uses for x in ("--use", p)]
            artifact = wrong.with_suffix(".holproof")
            s.run(s.bin / "pel-prover", *args, "--save", wrong.with_suffix(".lib"), wrong, "--export", artifact,
                  env={"PEL_GIVEN_CHECK": "1"}, reject="arith cannot prove this", name="shorter step count " + name)
            require(not artifact.exists(), "incorrect step count was exported")
            rejected_steps.append(name)
    rejected = []
    if mode == "ranges":
        folder = roots["ranges_from64"]
        target = "copy_from__pel_u64"
        shape = target + "_shape.thy"
        bad = "slice layout differs from its concrete types"
        other = "forwarded entry does not preserve the contract"
        for label, file, part, change, why in (
                ("slot", shape, "Wmu (r 3)", "Wmu (r 0)", bad),
                ("ownership", shape, "Wmu (r 3)", "Wro (r 3)", bad),
                ("width", shape, "Wro (r 0)", "Ro (r 0)", bad),
                ("instance", "program.thy", target + "_machine", "copy_from__pel_u8_machine",
                 "linked type instances differ from calls"),
                ("writes", "program.thy", f"pel_{target}_writes = pel_main_writes", "pel_main_writes = pel_main_writes", other),
                ("spec", "program.thy", f"pel_{target}_spec = pel_main_spec", "pel_main_spec = pel_main_spec", other)):
            path = folder / file
            saved = path.read_text()
            require(part in saved, "missing " + label)
            try:
                path.write_text(saved.replace(part, change))
                s.run(sys.executable, "-I", "-B", s.share / "hol/roundtrip.py", "--quiet", folder.parent, folder,
                      reject=why, name="wrong range " + label)
                rejected.append(label)
            finally:
                path.write_text(saved)
    return dict(entries=entries, approvals=approvals, rejections=rejected, bounds=bounds, rejected_steps=sorted(rejected_steps))


def ranges(s):
    pair = library_pair(s, "ranges", "stores", "ranges", stable={"ranges_fill8"}, inspect=ranges_inspect, mismatch=1)
    require(pair["modes"]["stores"]["approvals"] == pair["modes"]["ranges"]["approvals"],
            "range approval changed")
    return dict(pair, c_cases=8871, rust_cases=32768, edits=ranges_loop(s), buffers=range_buffers(s))


def ranges_loop(s):
    trial = s.measurements("ranges")
    app = application(s, "rangeslib", "from64", "copy64")
    file, binary = app / "main.pel", app / "build" / app.name
    original = file.read_text()

    def run(label, **kwargs):
        return trial.build(label, app, shape="arm64", **kwargs)

    before = run("stores", PEL_OPT="stores")
    sizes = [binary.stat().st_size]
    after = run("ranges")
    sizes.append(binary.stat().st_size)
    initial = before["proof_sha256"]
    require(initial.keys() == after["proof_sha256"].keys()
            and {k for k in initial if initial[k] != after["proof_sha256"][k]} == {"program"}
            and sizes[0] > sizes[1], "expected a new link proof and a smaller implementation")
    require(run("repeat", PEL_NO_SEARCH="1") == after, "unstable range proof")
    require(run("undo", PEL_OPT="stores", PEL_NO_SEARCH="1") == before, "unstable call proof")
    require(run("redo", PEL_NO_SEARCH="1") == after, "could not restore entry")
    other = application(s, "rangeslib", "from8", "copy8")
    sibling = trial.build("sibling", other, shape="arm64")
    require("copy_from__pel_u8_body" in sibling["proof_sha256"]
            and "copy_from__pel_u64_body" not in sibling["proof_sha256"], "wrong copy specialization")
    file.write_text(original.replace("r == count,", "r == count, r <= dst.len(),"))
    extended = run("contract")
    unchanged = {k for k, value in after["proof_sha256"].items() if value == extended["proof_sha256"].get(k)}
    require({k for k in initial if k.startswith("copy_from__pel_u64_")} <= unchanged
            and not ({"main_face", "main_body", "program"} & unchanged)
            and extended["code"] == before["code"], "reused entry across a different contract")
    file.write_text(original)
    require(trial.build("sibling_repeat", other, shape="arm64", PEL_NO_SEARCH="1") == sibling,
            "changing one specialization invalidated the other")
    require(run("restore", PEL_NO_SEARCH="1") == after, "contract revert changed linked code")
    for name, source, reason in (
            ("short", original.replace("at + count <=", "at <="), "what copy_from__pel_u64 requires does not follow"),
            ("wrong", original.replace("return copied;", "return 0;"), "postcondition does not follow")):
        file.write_text(source)
        run(name, reject=reason)
        require(not (app / "build/main_body.holproof").exists() and sha(binary) == after["code"]["arm64-function"],
                "invalid range call replaced executable or retained proof")
        file.write_text(original)
        require(run("repair_" + name, PEL_NO_SEARCH="1") == after, "recovery changed range evidence")
    trial.replay("replay", app)
    return dict(stores=before["code"], ranges=after["code"], sibling=sibling["code"], bytes=sizes, changed=extended["code"],
                same=sorted(unchanged), replay=trial.rows["replay"]["replay"])


def range_buffers(s):
    policy = CLIENTS / "rangebuf.policy"
    app, kit, _, data = s.component("rangebuf", "rangebuf", policy=policy)
    hosts = s.link(CLIENTS / "rangebuf.c", kit, "rangebuf", "rangebuf-host", CLIENTS / "rangebuf.rs")
    checked = s.verify(kit, policy, hosts)
    require(checked["body_sha256"] == data["code"], "surface and checked buffer bytes differ")
    exports = {f"rangebuf_{operation}{width}" for operation in ("insert", "erase") for width in (8, 64)}
    roots = {"rangebuf_" + p.parent.name: p for p in app.glob("build/library-1/*/*/build")}
    require(roots.keys() == exports == checked["exports"].keys(), "incomplete buffer library")
    functions = {}
    for name, folder in roots.items():
        width = "64" if name.endswith("64") else "8"
        report = json.loads((folder / "report.json").read_bytes())
        body = folder / folder.parent.name
        require(report["exact"] and not any(report[k] for k in ("given", "free", "open", "assumptions"))
                and sha(body) == data["code"][name] and report["linked_bytes"] == body.stat().st_size,
                "uncertified buffer operation " + name)
        facts = (folder / "main_facts.thy").read_text()
        require("theorem pel_main_unique_s:" in facts and 'guarded_unique "' in facts,
                "missing conditional byte uniqueness " + name)
        members = {"main", "copy_within__pel_u" + width, "fill_range__pel_u" + width}
        proofs = {p.stem: sha(p) for p in folder.glob("*.holproof")}
        require({x[:-5] for x in proofs if x.endswith("_body")} == members
                and {x + "_facts" for x in members} <= proofs.keys(), "wrong buffer specializations")
        functions[name] = dict(bytes=body.stat().st_size, proofs=proofs)
    count = dual_translations(s, app, len(exports))
    replay = s.run(sys.executable, "-I", "-B", s.share / "hol/checkall.py", "--go", s.bin / "pel-check",
                   "--py", "all", "--jobs", "2", "--log", s.work / "independent-buffers", *sorted(roots.values()),
                   name="independent replay buffers").decode().strip().splitlines()[-1]
    check_replay("buffer operations", replay, "all")
    wrong = application(s, "rangebuf", "insert8", "invalid-buffer")
    file = wrong / "main.pel"
    original = file.read_text()
    call = "copy_within::<u8>(s, pos, pos + count, used - pos)"
    checks = [
        ("alias", call, "copy_from::<u8>(s, pos, s, pos + count, used - pos)", "the same slice is passed as both & and &mut"),
        ("overflow", call, call.replace("used - pos)", "used - pos + 1)"), "the requires of copy_within__pel_u8 at this call"),
        ("failure", "return 0;", "return 1;", "the ensures of main at this return"),
    ]
    for label, good, bad, message in checks:
        require(good in original, "missing negative buffer case")
        file.write_text(original.replace(good, bad))
        s.run(s.pel, "build", wrong, env={"PEL_FAST": "1", "PEL_NO_DIAGNOSE": "1"},
              reject=message, name="wrong buffer " + label)
        require(not any((wrong / "build" / file).exists() for file in ("main_body.holproof", "report.json")),
                "rejected edit retained evidence")
    file.write_text(original)
    return dict(policy_sha256=sha(policy), c_cases=5985, rust_cases=16384, exports=checked["exports"],
                functions=functions, translations=count, independent=replay, rejections=[case[0] for case in checks],
                linked=[dict(platform=x["platform"], sha256=x["sha256"]) for x in checked["linked"]])


def bulk_inspect(s, mode, roots):
    required = (("from8", "copy_from__pel_u8", {"bulk"}),
                ("fill8", "fill_range__pel_u8", {"bulk", "repeat_byte"}),
                ("within8", "copy_within__pel_u8", {"bulk", "bulk_suffix"}))
    result = dict(approvals={name: [sha(folder.parent / ("approved." + suffix)) for suffix in ("lock", "text")]
                             for name, folder in roots.items()})
    checks = runpy.run_path(str(s.share / "hol/bulkcheck.py"))
    for name, leaf, rules in required:
        build = roots["ranges_" + name]
        fill, within = name == "fill8", name == "within8"
        steps = json.loads((build / (leaf + ".freedom.json")).read_bytes())["steps"]
        linked = "theorem program_leaf_contract:" in (build / "program.thy").read_text()
        require(steps.get("theorem") == "pel_" + leaf + "_steps" and steps["loops"] == (2 if within else 1) and steps["bound"]
                and (build / (leaf + "_steps.holproof")).stat().st_size > 0
                and (build / (leaf + "_steps.lib")).is_file()
                and linked == (mode == "bulk" or not fill)
                and (build / "program.bin").read_bytes() == (build / name).read_bytes(), "missing loop proof " + name)
        uses = {Path(p).stem for p in (build / (leaf + "_body.uses")).read_text().splitlines()}
        expect = rules if mode == "bulk" else set()
        require(uses & {"bulk", "repeat_byte", "bulk_suffix"} == expect, "unexpected loop rules " + name)
        result["within_steps" if within else "fill_steps" if fill else "steps"] = steps
        if mode == "bulk":
            key = "within" if within else "fill" if fill else "image"
            result[key] = checks["evidence"](s, build, leaf, steps, fill=fill, within=within)
    return result


def bulk(s):
    stable = {"ranges_" + n for n in ("from64", "within64", "fill64")}
    pair = library_pair(s, "ranges", "ranges", "bulk", stable=stable, inspect=bulk_inspect, mismatch=1,
                        phase="bulk", grows={"ranges_from8", "ranges_within8"})
    before, after = (pair["modes"][k]["approvals"] for k in ("ranges", "bulk"))
    require({name for name in before if before[name] != after[name]} == {"ranges_from8", "ranges_fill8", "ranges_within8"},
            "wrong step approval invalidation")
    return dict(pair, c_cases=8871, rust_cases=32768, edits=bulk_loop(s))


def bulk_loop(s):
    trial = s.measurements("bulk")
    trial.env.pop("PEL_OLD", None)
    app = application(s, "rangeslib", "from8", "copy8")
    file, binary = app / "main.pel", app / "build" / app.name
    original = file.read_text()
    leaf = "copy_from__pel_u8"

    def run(label, mode="bulk", **kwargs):
        return trial.build(label, app, shape="arm64", PEL_OPT=mode, **kwargs)

    before = run("ranges", "ranges")
    sizes = [binary.stat().st_size]
    after = run("bulk")
    sizes.append(binary.stat().st_size)
    initial = before["proof_sha256"]
    changes = {k for k in initial if initial[k] != after["proof_sha256"].get(k)}
    target = {"program", *(leaf + "_" + x for x in ("body", "code", "facts", "steps"))}
    require(initial.keys() == after["proof_sha256"].keys() and changes == target and sizes[0] < sizes[1],
            "unexpected wide copy invalidation")
    require(run("repeat", PEL_NO_SEARCH="1") == after, "unstable wide copy proof")
    require(run("undo", "ranges", PEL_NO_SEARCH="1") == before, "unstable scalar copy proof")
    require(run("redo", PEL_NO_SEARCH="1") == after, "could not restore wide copy")
    direct = runpy.run_path(str(s.share / "hol/devloop.py"))["fixture"](s.work / "direct", "byteslib/copy")
    (direct / "pel.toml").write_text('target = "function"\nexact = true\n')
    proof, = Path(trial.env["PEL_CACHE"]).glob("extension-bulk-*/bulk.holproof")
    content = proof.read_bytes()
    record = proof.stat()
    second = trial.build("reuse", direct, shape="arm64", PEL_OPT="bulk")
    require(record.st_ino == proof.stat().st_ino and record.st_mtime_ns == proof.stat().st_mtime_ns
            and proof.read_bytes() == content, "copy proofs duplicated")
    for project, module in ((app, leaf), (direct, "main")):
        for unit in (module + "_body", "program"):
            deps = (project / "build" / (unit + ".uses")).read_text().splitlines()
            require(deps.count(str(proof.with_suffix(".lib").resolve())) == 1, "missing copy dependency")
    rule = dict(sha256=sha(proof), bytes=len(content), direct=second["code"])
    proof.unlink()
    require(trial.build("recover", direct, shape="arm64", PEL_OPT="bulk") == second and proof.read_bytes() == content,
            "missing copy rules accepted")
    rule["recovered_sha256"] = sha(proof)
    damaged = bytearray(content)
    damaged[len(content) // 2] ^= 1
    proof.write_bytes(damaged)
    rule["damaged_sha256"] = sha(proof)
    require(run("repair") == after and proof.read_bytes() == content, "damaged copy rules accepted")
    rule["restored_sha256"] = sha(proof)
    other = application(s, "rangeslib", "from64", "copy64")
    sibling = trial.build("sibling", other, shape="arm64", PEL_OPT="ranges")
    require(trial.build("sibling_bulk", other, shape="arm64", PEL_OPT="bulk", PEL_NO_SEARCH="1") == sibling,
            "unrelated copy invalidated")
    file.write_text(original.replace("r == count,", "r == count, r <= dst.len(),"))
    extended = run("contract")
    unchanged = {k for k, value in after["proof_sha256"].items() if value == extended["proof_sha256"].get(k)}
    require({k for k in initial if k.startswith(leaf + "_")} <= unchanged
            and not ({"main_face", "main_body", "program"} & unchanged)
            and extended["code"] != after["code"], "used wide copy with different entry contract")
    file.write_text(original)
    require(run("restore", PEL_NO_SEARCH="1") == after, "contract revert changed copy")
    for name, source, reason in (
            ("short", original.replace("at + count <=", "at <="), "the requires of copy_from__pel_u8 at this call"),
            ("wrong", original.replace("return copied;", "return 0;"), "the ensures of main at this return")):
        file.write_text(source)
        run(name, reject=reason)
        require(not (app / "build/main_body.holproof").exists() and sha(binary) == after["code"]["arm64-function"],
                "invalid copy replaced executable or retained proof")
        file.write_text(original)
        require(run("repair_" + name, PEL_NO_SEARCH="1") == after, "recovery changed copy evidence")
    trial.replay("replay", app)
    return dict(ranges=before["code"], bulk=after["code"], fill=fill_loop(s, trial), within=within_loop(s, trial),
                rule=rule, sibling=sibling["code"], bytes=sizes, changed=extended["code"],
                same=sorted(unchanged), replay=trial.rows["replay"]["replay"])


def fill_loop(s, trial):
    app = application(s, "rangeslib", "fill8", "fill8")
    file, folder = app / "main.pel", app / "build"
    original = file.read_text()
    leaf = "fill_range__pel_u8"

    def run(label, mode="bulk", **kwargs):
        return trial.build("fill_" + label, app, shape="arm64", PEL_OPT=mode, **kwargs)

    before = run("ranges", "ranges")
    after = run("bulk")
    target = {"program", *(leaf + "_" + suffix for suffix in ("code", "body", "facts", "steps"))}
    changed = {p for p, digest in before["proof_sha256"].items() if after["proof_sha256"].get(p) != digest}
    require(before["proof_sha256"].keys() == after["proof_sha256"].keys() and changed == target
            and before["code"] != after["code"], "incorrect fill proof invalidation")
    require(run("repeat", PEL_NO_SEARCH="1") == after and run("undo", "ranges", PEL_NO_SEARCH="1") == before
            and run("redo", PEL_NO_SEARCH="1") == after, "unstable fill build")
    rule, = Path(trial.env["PEL_CACHE"]).glob("extension-repeat_byte-*/repeat_byte.holproof")
    content = rule.read_bytes()
    require(len(content) > 0, "empty broadcast proof")
    digest = sha(rule)
    damage = bytearray(content)
    damage[len(damage) // 2] ^= 1
    rule.write_bytes(damage)
    bad = sha(rule)
    require(run("repair") == after and rule.read_bytes() == content and digest != bad, "bad broadcast proof reused")
    rule.unlink()
    require(run("missing") == after and rule.read_bytes() == content, "missing broadcast proof reused")
    record = rule.stat()
    for label, old, new in (("guard", "value < 256", "value < 257"),
                            ("argument", "value as u8", "(value + 1) as u8")):
        require(original.count(old) == 1, "missing fill input")
        file.write_text(original.replace(old, new))
        run(label, reject="the ensures of main at this return")
        require(not (folder / "main_body.holproof").exists()
                and sha(folder / "fill8") == after["code"]["arm64-function"], "invalid fill changed delivery")
        file.write_text(original)
        require(run("recover_" + label, PEL_NO_SEARCH="1") == after, "fill recovery failed")
    file.write_text(original.replace("r == count,", "r == count, r <= s.len(),"))
    strengthened = run("contract")
    require(strengthened["code"] not in (before["code"], after["code"])
            and "theorem program_leaf_contract:" not in (folder / "program.thy").read_text()
            and all(strengthened["proof_sha256"][k] == v for k, v in after["proof_sha256"].items()
                    if k.startswith(leaf + "_")), "wrong wrapper or reuse under changed contract")
    file.write_text(original)
    require(run("restore", PEL_NO_SEARCH="1") == after, "could not restore fill")
    fixture = runpy.run_path(str(s.share / "hol/devloop.py"))["fixture"]
    apps = [app]
    direct = {}
    for case in ("offset", "interval", "zero", "repeat"):
        project = fixture(s.work / ("fill-" + case), "bytefill/" + case)
        (project / "pel.toml").write_text('target = "function"\nexact = true\n')
        item = trial.build("literal_" + case, project, shape="arm64", PEL_OPT="bulk")
        direct[case] = item["code"]["arm64-function"]
        deps = (project / "build/main_body.uses").read_text().splitlines()
        require(deps.count(str(rule.with_suffix(".lib").resolve())) == int(case != "zero")
                and (project / "build/main_steps.holproof").stat().st_size > 0, "wrong fill rules " + case)
        apps.append(project)
    require(direct["offset"] == after["code"]["arm64-function"] and len(set(direct.values())) == len(direct)
            and record.st_ino == rule.stat().st_ino and record.st_mtime_ns == rule.stat().st_mtime_ns
            and rule.read_bytes() == content, "different generic fill or duplicate proof")
    images = [arg for p in apps for arg in ("--image", p / "build/program.holproof", "program_machine", p / "build/program.bin")]
    trial.replay("fill_replay", app, ("--py", "all", *images, *(p / "build" for p in apps[1:])))
    return dict(ranges=before["code"], bulk=after["code"], changed=strengthened["code"], direct=direct,
                shared=digest, damaged=bad, restored=sha(rule), replay=trial.rows["fill_replay"]["replay"])


def within_loop(s, trial):
    app = application(s, "rangeslib", "within8", "within8")
    leaf = "copy_within__pel_u8"

    def run(label, mode="bulk", **kwargs):
        return trial.build("within_" + label, app, shape="arm64", PEL_OPT=mode, **kwargs)

    before = run("ranges", "ranges")
    after = run("bulk")
    target = {"program", *(leaf + "_" + suffix for suffix in ("code", "body", "facts", "steps"))}
    changed = {p for p, digest in before["proof_sha256"].items() if after["proof_sha256"].get(p) != digest}
    require(before["proof_sha256"].keys() == after["proof_sha256"].keys() and changed == target
            and before["code"] != after["code"], "wrong two-way copy invalidation")
    require(run("repeat", PEL_NO_SEARCH="1") == after and run("undo", "ranges", PEL_NO_SEARCH="1") == before
            and run("redo", PEL_NO_SEARCH="1") == after, "unstable two-way copy")
    rule, = Path(trial.env["PEL_CACHE"]).glob("extension-bulk_suffix-*/bulk_suffix.holproof")
    record = rule.stat()
    digest = sha(rule)
    original = (s.share / "lib/copy_within.pel").read_text()
    direct = original.replace("copy_within<T>", "main").replace("[T]", "[u8]")
    signature = "s: &mut [u8], src: usize, dst: usize, count: usize"
    require(direct.count(signature) == 1 and direct.count("return count;") == 2, "changed two-way source")
    apps = [app]
    variants = {}
    for label, args, output in (("same", signature, "count"),
                                ("offset", "count: usize, dst: usize, s: &mut [u8], src: usize", "dst"),
                                ("rotated", "dst: usize, src: usize, count: usize, s: &mut [u8]", "src")):
        project = s.work / ("within-" + label)
        project.mkdir()
        body = direct.replace(signature, args).replace("r == count,", "r == " + output + ",")
        (project / "main.pel").write_text(body.replace("return count;", "return " + output + ";"))
        (project / "pel.toml").write_text('target = "function"\nexact = true\n')
        current = trial.build("within_" + label, project, shape="arm64", PEL_OPT="bulk")
        variants[label] = current["code"]["arm64-function"]
        deps = (project / "build/main_body.uses").read_text().splitlines()
        require(deps.count(str(rule.with_suffix(".lib").resolve())) == 1
                and (project / "build/main_steps.holproof").stat().st_size > 0, "missing two-way proof " + label)
        apps.append(project)
    require(variants["same"] == after["code"]["arm64-function"] and len(set(variants.values())) == len(variants)
            and record.st_ino == rule.stat().st_ino and record.st_mtime_ns == rule.stat().st_mtime_ns
            and sha(rule) == digest, "different two-way copy or duplicate proof")
    rule.unlink()
    require(run("missing") == after and sha(rule) == digest, "missing suffix proof reused")
    images = [arg for p in apps for arg in ("--image", p / "build/program.holproof", "program_machine", p / "build/program.bin")]
    trial.replay("within_replay", app, ("--py", "all", *images, *(p / "build" for p in apps[1:])))
    return dict(ranges=before["code"], bulk=after["code"], direct=variants, shared=digest, restored=sha(rule),
                replay=trial.rows["within_replay"]["replay"])


def resize_loop(s):
    trial = s.measurements("resize")
    app = application(s, "resizelib", "adjust8", "adjust")
    file, binary = app / "main.pel", app / "build" / app.name
    original = file.read_text()

    def run(label, **kwargs):
        return trial.build(label, app, shape="arm64", **kwargs)

    initial = run("move")
    require(run("repeat", PEL_NO_SEARCH="1") == initial, "unstable resize proof")
    expected = {"buffer_adjust__pel_u8", "copy_from__pel_u8", "main"}
    require({k[:-5] for k in initial["proof_sha256"] if k.endswith("_body")} == expected,
            "incorrect modules for resize")
    tail = application(s, "resizelib", "tail64", "tail")
    other = trial.build("tail", tail, shape="arm64")
    require({k[:-5] for k in other["proof_sha256"] if k.endswith("_body")} == {"buffer_tail__pel_u64", "main"},
            "unexpected copy in a tail resize")
    file.write_text(original.replace("k <= n ==> r == k", "k <= n ==> r <= n && r == k"))
    edit = run("contract")
    same = sorted(k for k, v in initial["proof_sha256"].items() if edit["proof_sha256"].get(k) == v)
    require(initial["code"] == edit["code"] and edit["proof_sha256"].keys() == initial["proof_sha256"].keys()
            and initial["proof_sha256"].keys() - set(same) == {"main_body", "main_face", "main_facts"}
            and "program" in trial.rows["contract"]["rebindings"]["kept"], "wrong reuse across changed postcondition")
    trial.replay("contract_replay", app, ("--py", "all"))
    file.write_text(original)
    require(run("restore", PEL_NO_SEARCH="1") == initial, "resize proof failed to restore")
    file.write_text(original.replace("return buffer_adjust::<u8>(s, n, k);", "return n;"))
    run("wrong", reject="postcondition does not follow")
    require(not (app / "build/main_body.holproof").exists() and sha(binary) == initial["code"]["arm64-function"],
            "stale proof or overwritten executable on invalid edit")
    file.write_text(original)
    require(run("recover", PEL_NO_SEARCH="1") == initial, "changed resize proof after repair")
    require(trial.build("tail_repeat", tail, shape="arm64", PEL_NO_SEARCH="1") == other, "changed tail proof")
    trial.replay("replay", app)
    trial.replay("separation_replay", tail)
    trial.env.pop("PEL_OLD")
    default = application(s, "resizelib", "tail64", "default")
    normal = trial.build("default", default, shape="arm64")
    require(trial.rows["default"]["sources"] == trial.rows["tail"]["sources"]
            and {k[:-5] for k in normal["proof_sha256"] if k.endswith("_body")} == {"buffer_tail__pel_u64", "main"}
            and all(normal["proof_sha256"][k] == other["proof_sha256"][k] for k in ("main_face", "buffer_tail__pel_u64_face")),
            "different contract or unexpected copy under default compilation")
    require(trial.build("default_repeat", default, shape="arm64", PEL_NO_SEARCH="1") == normal, "changed default proof")
    trial.replay("default_replay", default)
    return dict(move=initial["code"], tail=normal["code"], separation=other["code"], same=same,
                sizes={p.name: (p / "build" / p.name).stat().st_size for p in (tail, default)},
                **{k: row["replay"] for k, row in trial.rows.items() if "replay" in row})


def resize_rejections(s):
    app = application(s, "resizelib", "observe8", "invalid-resize")
    file = app / "main.pel"
    original = file.read_text()
    checks = [
        ("expired", "return q[0] as usize;", "return a[0] as usize;", "after owner a was resized"),
        ("moved", "with q = s.resize(a, n + 1)", "let prior = move a; with q = s.resize(a, n + 1)", "after owner a was moved"),
        ("retire", "return q[0] as usize;", "s.free(a); return q[0] as usize;", "after owner a was resized"),
        ("rebind", "return q[0] as usize;", "let a = n; return q[0] as usize;", "cannot rebind a"),
        ("pool", "s.resize(a, n + 1)", "a.resize(a, n + 1)", "owner a belongs to s"),
        ("loan", "with q = s.resize(a, n + 1) {\n                return q[0] as usize;", "let loan = &a[0..n]; with q = s.resize(a, n + 1) { return loan[0] as usize;", "after owner a was resized"),
        ("condition", "s.resize(a, n + 1)", "s.resize(a, n + 2)", "the ensures of main at a return"),
        ("failure", "return a[0] as usize;", "return 0;", "the ensures of main at a return"),
    ]
    refusals = {}

    def reject(label, message):
        s.run(s.pel, "build", app, env={"PEL_FAST": "1", "PEL_NO_DIAGNOSE": "1"},
              reject=message, name="wrong resize " + label)
        require(not any((app / "build" / name).exists() for name in ("main_body.holproof", "report.json", "program.bin")),
                "invalid resize left usable evidence")
        refusals[label] = message

    for label, good, bad, why in checks:
        require(original.count(good) == 1, "missing negative resize case")
        file.write_text(original.replace(good, bad))
        reject(label, why)
    file.write_text(original)
    copy_overrides(s, app, "resize", reject)
    return refusals


def copy_overrides(s, app, method, reject, template="copy_from"):
    module = (s.share / "lib" / (template + ".pel")).read_text()
    interface = module.split("{")[0].strip().replace("pub fn", "pub trust fn") + ";\n"
    for ext, data in (("pel", module.replace("return count;", "return 0;")), ("peli", interface), ("hints", ""), ("steps", "")):
        alternate = app / (template + "." + ext)
        require(not alternate.exists(), "unexpected local copy module")
        alternate.write_text(data)
        reject("local_" + ext, method + f" requires the standard {template} module")
        alternate.unlink()


def vector_loop(s):
    trial = s.measurements("vector")
    app = application(s, "vectorlib", "relocate8", "relocate")
    file, binary = app / "main.pel", app / "build" / app.name
    original = file.read_text()

    def run(label, **kwargs):
        return trial.build(label, app, shape="arm64", **kwargs)

    initial = run("move")
    require(run("repeat", PEL_NO_SEARCH="1") == initial, "unstable vector proof")
    expected = {"owned_relocate__pel_u8", "copy_from__pel_u8", "main"}
    require({k[:-5] for k in initial["proof_sha256"] if k.endswith("_body")} == expected,
            "incorrect modules for vector")
    tail = application(s, "vectorlib", "reserve64", "tail")
    other = trial.build("tail", tail, shape="arm64")
    require({k[:-5] for k in other["proof_sha256"] if k.endswith("_body")} == {"owned_reserve__pel_u64", "main"},
            "unexpected copy for an in-place capacity change")
    file.write_text(original.replace("==> r == k + 1,", "==> r > k && r == k + 1,"))
    edit = run("contract")
    same = sorted(k for k, v in initial["proof_sha256"].items() if edit["proof_sha256"].get(k) == v)
    require(initial["code"] == edit["code"] and edit["proof_sha256"].keys() == initial["proof_sha256"].keys()
            and initial["proof_sha256"].keys() - set(same) == {"main_body", "main_face", "main_facts"}
            and "program" in trial.rows["contract"]["rebindings"]["kept"], "wrong reuse across changed postcondition")
    trial.replay("contract_replay", app, ("--py", "all"))
    file.write_text(original)
    require(run("restore", PEL_NO_SEARCH="1") == initial, "vector proof failed to restore")
    file.write_text(original.replace("return owned_relocate::<u8>(s, n, k);", "return n;"))
    run("wrong", reject="postcondition does not follow")
    require(not (app / "build/main_body.holproof").exists() and sha(binary) == initial["code"]["arm64-function"],
            "stale proof or overwritten executable on invalid edit")
    file.write_text(original)
    require(run("recover", PEL_NO_SEARCH="1") == initial, "changed vector proof after repair")
    require(trial.build("tail_repeat", tail, shape="arm64", PEL_NO_SEARCH="1") == other, "changed tail proof")
    module = app / "owned_relocate.pel"
    body = module.read_text()
    require(body.count("s.buffer(n, k)") == 1, "missing buffer binding")
    for label, replacement, reason in [("spare", "s.buffer(k, k)", "postcondition does not follow"),
                                      ("empty", "s.buffer(0, k)", "postcondition does not follow")]:
        module.write_text(body.replace("s.buffer(n, k)", replacement))
        historical = label == "spare" and s.reference
        run(label, reject="no proof on the new path" if historical else reason)
        if label == "spare":
            message = (trial.work / "spare.log").read_text()
            witness = "ARM64 example: s = [1, 2, 3, 4], n = 0, k = 1 -> r = 2, s = [1, 2, 1, 4]"
            require(witness in message or (historical and ("this assert needs a proof of the bounds" in message
                                                           or reason in message)),
                    "expected a counterexample to the preservation of the spare range")
        require(not (app / "build/owned_relocate__pel_u8_body.holproof").exists()
                and sha(binary) == initial["code"]["arm64-function"], "stale proof or overwritten image for " + label)
        module.write_text(body)
        require(run("fixed_" + label, PEL_NO_SEARCH="1") == initial, "changed proof after restoring the live length")
    trial.replay("replay", app)
    trial.replay("separation_replay", tail)
    trial.env.pop("PEL_OLD")
    default = application(s, "vectorlib", "reserve64", "default")
    normal = trial.build("default", default, shape="arm64")
    require(trial.rows["default"]["sources"] == trial.rows["tail"]["sources"]
            and {k[:-5] for k in normal["proof_sha256"] if k.endswith("_body")} == {"owned_reserve__pel_u64", "main"}
            and all(normal["proof_sha256"][k] == other["proof_sha256"][k] for k in ("main_face", "owned_reserve__pel_u64_face")),
            "different contract or unexpected copy under default compilation")
    require(trial.build("default_repeat", default, shape="arm64", PEL_NO_SEARCH="1") == normal, "changed default proof")
    trial.replay("default_replay", default)
    return dict(move=initial["code"], tail=normal["code"], separation=other["code"], same=same,
                sizes={p.name: (p / "build" / p.name).stat().st_size for p in (tail, default)},
                **{k: row["replay"] for k, row in trial.rows.items() if "replay" in row})


def vector_rejections(s):
    app = s.work / "invalid-vector"
    app.mkdir()
    (app / "pel.toml").write_text('target = "function"\nexact = true\n')
    (app / "observe.pel").write_text("pub fn observe(p: &[u8], i: usize) -> (r: usize)\n    requires i < p.len()\n    ensures r == p[i]\n{\n    return p[i] as usize;\n}\n")
    template = """pub fn main(s: &mut [u8], n: usize, k: usize) -> (r: usize)
    requires 0 < n, n < k, k <= s.len()
    ensures
        r <= 18446744073709551615
{
    with b = s.buffer(n, k) {
        STATEMENT
    } else { return 0; }
}
"""
    refused = {}
    for label, statement, message in [
        ("past_read", "return b[n] as usize;", "this assert"),
        ("past_write", "b[n] = 5; return n;", "this assert"),
        ("past_slice", "let x = &mut b[0..k]; return x.len();", "this assert"),
        ("past_call", "return observe(b, n);", "the requires of observe"),
        ("pool_read", "let x = s[n]; return b.capacity() + x as usize;", "this assert"),
        ("pool_write", "s[n] = 5; return b.capacity();", "this assert"),
        ("pool_after_borrow", "let p = &b[0..n]; s[n] = 5; return p.len();", "this assert"),
        ("parent_read", "let p = &mut b[0..n]; let a = s[0]; return p.len() + a as usize;", "this assert"),
        ("truncated", "with q = b.truncate(0) { return q[0] as usize; } else { return b.len(); }", "this assert"),
        ("reshaped", "with q = s.resize(b, k) { return q[n] as usize; } else { return b.len(); }", "this assert"),
        ("expired", "with q = b.push(b[0]) { return b.len(); } else { return b.len(); }", "after owner b was consumed"),
        ("wrong_kind", "with q = b.push(n) { return q.len(); } else { return b.len(); }", "type annotation does not match"),
        ("consumed", "with q = b.truncate(n) { return b.capacity(); } else { return b.len(); }", "capacity needs a live buffer owner"),
        ("qoverflow", "with q = b.truncate(n) { return q[n] as usize; } else { return b.len(); }", "this assert"),
        ("child", "with p = b.alloc(n) { with q = b.push(0) { return q.len(); } else { return 0; } } else { return 0; }", "while it holds allocation p"),
        ("leak_capacity", "let p = &b[0..n]; return p.capacity();", "capacity needs a live buffer owner"),
    ]:
        (app / "main.pel").write_text(template.replace("STATEMENT", statement))
        s.run(s.pel, "build", app, env={"PEL_FAST": "1", "PEL_NO_DIAGNOSE": "1"},
              reject=message, name="wrong vector " + label)
        require(not any((app / "build" / name).exists() for name in ("main_body.holproof", "report.json", "program.bin")),
                "invalid vector left usable evidence")
        refused[label] = message
    return refused


def append_loop(s, library, routine, paired, export_name, contract_edit, body_edit,
                *, entry="append8", args="s, n, k, src", invalid=None):
    trial = s.measurements(library)
    app = application(s, library + "lib", entry, "append")
    other = application(s, library + "lib", export_name, paired)
    source = app / "main.pel"
    module = app / (routine + ".pel")
    body, original = module.read_text(), source.read_text()
    export = routine + "__pel_u8"
    binary = app / "build" / app.name

    def run(label, **kwargs):
        return trial.build(label, app, shape="arm64", **kwargs)

    def confirm(label, project, both=False):
        build = project / "build"
        options = ("--py", "all") if both else ()
        trial.replay(label, project, (*options, "--image", build / "program.holproof", "program_machine", build / project.name))

    initial = run("append")
    require(run("repeat", PEL_NO_SEARCH="1") == initial, "unstable append proof")
    reference = trial.build(paired, other, shape="arm64")
    require(original.count(contract_edit[0]) == 1 and body.count(body_edit[0]) == 1, "ambiguous append edit")
    source.write_text(original.replace(*contract_edit))
    contract = run("contract")
    require(contract["code"] == initial["code"] and "program" in trial.rows["contract"]["rebindings"]["kept"],
            "changed code after a postcondition edit")
    confirm("contract_replay", app, True)
    source.write_text(original)
    require(run("restore", PEL_NO_SEARCH="1") == initial, "append proof did not restore")
    module.write_text(body.replace(*body_edit))
    bounded = run("bounded")
    require(bounded["code"] != initial["code"], "unchanged capacity test")
    changes = {}
    for label, edited, expected in [
        ("contract", contract, {"main_body", "main_face", "main_facts"}),
        ("bounded", bounded, {export + "_body", export + "_code", "program"}),
    ]:
        base, changed = initial["proof_sha256"], edited["proof_sha256"]
        require(base.keys() == changed.keys() and {k for k in base if base[k] != changed[k]} == expected,
                "incorrect proof reuse after " + label)
        changes[label] = sorted(expected)
    confirm("bounded_replay", app, True)
    module.write_text(body)
    require(run("undo", PEL_NO_SEARCH="1") == initial, "changed append proof after undo")
    if invalid is None:
        invalid = [("element", "src[b.len() - n]", "src[0]", "loop invariant is not shown again"),
                   ("offset", "src[b.len() - n]", "src[b.len()]", "a condition is not provable")]
    cases = [("wrong", source, f"return {routine}::<u8>({args});", "return n;", "postcondition does not follow"),
             ("count", module, "return b.len();", "return n;", "postcondition does not follow")]
    cases.extend((label, module, old, new, reason) for label, old, new, reason in invalid)
    for label, file, old, new, reason in cases:
        text = file.read_text()
        require(text.count(old) == 1, "unexpected append source for " + label)
        file.write_text(text.replace(old, new))
        run(label, reject=reason)
        name = "main" if file == source else export
        require(not (app / "build" / (name + "_body.holproof")).exists()
                and sha(binary) == initial["code"]["arm64-function"], "stale proof or overwritten image for " + label)
        file.write_text(text)
        require(run("fixed_" + label, PEL_NO_SEARCH="1") == initial, "changed proof after repair of " + label)
    require(trial.build(paired + "_repeat", other, shape="arm64", PEL_NO_SEARCH="1") == reference, "changed companion proof")
    confirm("replay", app)
    confirm(paired + "_replay", other)
    return dict(append=initial["code"], bounded=bounded["code"], changes=changes, **{paired: reference["code"]},
                **{k: row["replay"] for k, row in trial.rows.items() if "replay" in row})


def sequence_loop(s):
    return append_loop(s, "sequence", "buffer_append", "strip", "strip64",
                       ("n <= r, r <= k,", "n <= r, r <= k, r <= s.len(),"),
                       ("while b.len() - n < src.len()", "while b.len() < b.capacity() && b.len() - n < src.len()"))


def reserve_loop(s):
    return append_loop(s, "reserve", "append_growing", "relocate", "reserve64",
                       ("n <= r, r <= s.len(),", "n <= r, r <= s.len(), n <= s.len(),"),
                       ("if b.len() == s.len()", "if b.len() >= s.len()"))


def buffer_rejections(s, library, cases, inputs=""):
    app = s.work / ("invalid-" + library)
    app.mkdir()
    (app / "pel.toml").write_text('target = "function"\npath = "new"\nexact = true\n')
    template = """pub fn main(s: &mut [u8], n: usize, k: usize) -> (r: usize)
    requires 0 < n, n < k, k <= s.len()
    ensures r <= 18446744073709551615
{
    with mut b = s.buffer(n, k) {
        STATEMENT
    } else { return 0; }
}
"""
    template = template.replace("k: usize)", "k: usize" + inputs + ")")
    refused = {}
    for label, statement, message in cases:
        (app / "main.pel").write_text(template.replace("STATEMENT", statement))
        s.run(s.pel, "build", app, env={"PEL_FAST": "1", "PEL_NO_DIAGNOSE": "1"},
              reject=message, name=f"wrong {library} {label}")
        require(not any((app / "build" / name).exists() for name in ("main_body.holproof", "report.json", "program.bin")),
                "invalid buffer left usable evidence")
        refused[label] = message
    return refused



def sequence_rejections(s):
    return buffer_rejections(s, "sequence", [
        ("past_read", "if b.try_truncate(0) { return b[0] as usize; } return n;", "this assert needs a proof of the bounds of b"),
        ("past_join", "if b.try_truncate(0) {} return b[0] as usize;", "this assert needs a proof of the bounds of b"),
        ("past_write", "if b.try_truncate(0) {} b[0] = 19; return n;", "this assert needs a proof of the bounds of b"),
        ("past_slice", "if b.try_truncate(0) {} let p = &b[0..n]; return p.len();", "this assert needs a proof of the bounds of b"),
        ("full_read", "if b.try_push(b[n]) {} return b.len();", "this assert needs a proof of the bounds of b"),
        ("spare", "s[n] = 5; if b.try_push(1) {} return b.len();", "non-overlap of s and the live borrow b"),
        ("borrow", "let p = &b[0..n]; if b.try_truncate(0) {} return p[0] as usize;", "cannot update b while part p is live"),
        ("nested_borrow", "let p = &b[0..n]; let t = &p[0..n]; if b.try_push(1) { return t[0] as usize; } return n;", "cannot update b while part t is live"),
        ("backedge", "let p = &b[0..n]; while b.len() > 0 invariant b.len() <= n decreases b.len() { let t = p[0]; if b.try_truncate(0) { continue; } else { break; } } return b.len();", "cannot update b while part p is live"),
        ("exclusive", "let p = &mut b[0..n]; if b.try_push(1) { p[0] = 2; } return b.len();", "cannot update b while part p is live"),
        ("child", "with c = b.alloc(1) { if b.try_push(1) {} return b.len(); } else { return 0; }", "while it holds allocation c"),
        ("moved", "let c = move b; if b.try_push(1) {} return c.len();", "cannot use b after owner b was moved"),
        ("released", "s.free(b); if b.try_truncate(0) {} return 0;", "cannot use b after owner b was freed"),
        ("expired", "with q = b.push(5) { if b.try_truncate(0) {} return q.len(); } else { return 0; }", "cannot use b after owner b was consumed"),
        ("join", "if b.try_push(0) { s.free(b); } return 0;", "inconsistent ownership of b across branches"),
        ("back_move", "while b.len() > 0 invariant b.len() <= n decreases b.len() { let c = move b; continue; } return 0;", "loop must preserve ownership of b"),
        ("back_free", "while b.len() > 0 invariant b.len() <= n decreases b.len() { s.free(b); break; } return 0;", "loop must preserve ownership of b"),
        ("element", "if b.try_push(n) { } return b.len();", "type annotation does not match the value"),
        ("loan", "let p = &mut b[0..n]; if p.try_push(0) {} return n;", "p needs a mutable buffer owner"),
        ("overflow", "if b.try_push(1) { return b[n + 1] as usize; } return 0;", "this assert needs a proof of the bounds of b"),
    ])


def reserve_rejections(s):
    refused = buffer_rejections(s, "reserve", [
        ("part", "let p = &b[0..n]; if b.try_reserve(k) { return p[0] as usize; } return n;", "cannot update b while part p is live"),
        ("nested", "let p = &b[0..n]; let t = &p[0..n]; if b.try_reserve(k) {} return t[0] as usize;", "cannot update b while part t is live"),
        ("mutable", "let p = &mut b[0..n]; if b.try_reserve(k) {} p[0] = 5; return n;", "cannot update b while part p is live"),
        ("child", "with c = b.alloc(0) { if b.try_reserve(k) {} return b.len(); } else { return n; }", "while it holds allocation c"),
        ("backedge", "let p = &b[0..n]; while b.len() > 0 invariant b.len() <= n decreases b.len() { let t = p[0]; if b.try_reserve(k) { continue; } break; } return n;", "cannot update b while part p is live"),
        ("moved", "let c = move b; if b.try_reserve(n) {} return c.len();", "cannot use b after owner b was moved"),
        ("released", "s.free(b); if b.try_reserve(n) {} return n;", "cannot use b after owner b was freed"),
        ("join", "if b.try_reserve(k) { s.free(b); } return 0;", "inconsistent ownership of b across branches"),
        ("loan", "let p = &mut b[0..n]; if p.try_reserve(n) {} return n;", "p needs a mutable buffer owner"),
        ("pool", "if s.try_reserve(n) {} return n;", "s needs a mutable buffer owner"),
        ("length", "if b.try_reserve(k) { return b[n] as usize; } return n;", "this assert needs a proof of the bounds of s and the bounds of b"),
        ("spare", "if b.try_reserve(k) {} b[n] = 1; return b.len();", "this assert needs a proof of the bounds of s and the bounds of b"),
        ("exclusive", "if b.try_reserve(k) { s[n] = 5; } return b.len();", "non-overlap of s and the live borrow b"),
    ])
    app = application(s, "reservelib", "reserve64", "invalid-reserve-copy")

    def reject(label, message):
        s.run(s.pel, "build", app, env={"PEL_FAST": "1", "PEL_NO_DIAGNOSE": "1"},
              reject=message, name="wrong reserve " + label)
        require(not any((app / "build" / name).exists() for name in ("main_body.holproof", "report.json", "program.bin")),
                "substituted copy left usable evidence")
        refused[label] = message

    copy_overrides(s, app, "try_reserve", reject)
    return refused


def proof_sets(checker, logs, roots, functions, images, constant="program_machine"):
    constants = constant if isinstance(constant, dict) else dict.fromkeys(roots, constant)
    require(constants.keys() == roots.keys(), "incomplete image bindings")
    labels = "|".join(map(re.escape, sorted(set(constants.values()) | {"xprogram_machine"})))
    pattern = runpy.run_path(str(checker))["FILE"]
    sources = {folder.resolve(): name for name, folder in roots.items()}
    expected = {name: dict(proofs=info["proofs"], image=[info["bytes"], images[name]]) for name, info in functions.items()}
    for name, info in functions.items():
        if "bodies" in info:
            expected[name]["bodies"] = info["bodies"]
        if "x86_image" in info:
            expected[name]["x86_image"] = info["x86_image"]
    require(len(sources) == len(expected) and set(sources.values()) == expected.keys() == images.keys(), "ambiguous proof roots")
    digests = {}
    for implementation in ("go", "py"):
        actual = {name: dict(proofs={}) for name in expected}
        for path in logs.glob(implementation + "[0-9]*.log"):
            pending = None
            with path.open() as lines:
                for line in lines:
                    if line.startswith("image "):
                        match = re.fullmatch("image (" + labels + r") (\d+) ([a-f0-9]{64})(?: binding \d+)?", line.rstrip("\n"))
                        require(pending is None and match, "ambiguous image from " + implementation)
                        pending = (match[1], [int(match[2]), match[3]])
                        continue
                    match = pattern.fullmatch(line.rstrip("\n"))
                    if not match:
                        require(not line.startswith("file "), "invalid proof line from " + implementation)
                        continue
                    file = Path(match[1])
                    name = sources.get(file.parent.resolve())
                    if pending is not None:
                        label, bound = pending
                        x86 = label == "xprogram_machine"
                        require(x86 or label == constants.get(name), "different image name from " + implementation)
                        key = "x86_image" if x86 else "image"
                        require(name is not None and key in expected[name]
                                and file.name == ("xprogram.holproof" if x86 else "program.holproof")
                                and actual[name].setdefault(key, bound) == bound,
                                "wrong image attribution from " + implementation)
                        pending = None
                    if name is not None:
                        proofs = actual[name]["proofs"]
                        require(file.suffix == ".holproof" and proofs.setdefault(file.stem, match[6]) == match[6],
                                "inconsistent proof digest from " + implementation)
                        if "bodies" in expected[name] and file.stem.endswith("_body"):
                            count = file.stat().st_size
                            sizes = actual[name].setdefault("bodies", {})
                            require(sizes.setdefault(file.stem, count) == count, "different body proof size")
            require(pending is None, "unbound image from " + implementation)
        require(actual == expected, "incomplete or changed local proofs or images in " + implementation + " replay")
        digests[implementation] = hashlib.sha256(json.dumps(actual, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
    return digests


def owned_library(s, library, operations, cases, denials=None, measurements=None):
    policy = CLIENTS / (library + ".policy")
    app, kit, _, data = s.component(library + "lib", library, policy=policy)
    hosts = s.link(CLIENTS / (library + ".c"), kit, library, library + "-host", CLIENTS / (library + ".rs"))
    checked = s.verify(kit, policy, hosts)
    require(checked["body_sha256"] == data["code"], "unchecked " + library + " image")
    roots = {library + "_" + p.parent.name: p for p in app.glob("build/library-1/*/*/build")}
    exports = {f"{library}_{op}{width}" for op in operations for width in (8, 64)}
    require(roots.keys() == exports == checked["exports"].keys(), "incomplete " + library + " library")
    functions = {}
    for name, folder in roots.items():
        body = folder / folder.parent.name
        report = json.loads((folder / "report.json").read_bytes())
        require(report["exact"] and not any(report[k] for k in ("given", "free", "open", "assumptions"))
                and sha(body) == data["code"][name] and report["linked_bytes"] == body.stat().st_size,
                "uncertified " + name)
        facts = (folder / "main_facts.thy").read_text()
        require("theorem pel_main_unique_s:" in facts, "output not unique for " + name)
        proofs = {p.stem: sha(p) for p in folder.glob("*.holproof")}
        functions[name] = dict(bytes=body.stat().st_size, proofs=proofs, guarded="guarded_unique " in facts)
    count = dual_translations(s, app, len(exports))
    targets = sorted(roots.values())
    bindings = [item for root in targets for item in
                ("--image", root / "program.holproof", "program_machine", root / root.parent.name)]
    replay = s.run(sys.executable, "-I", "-B", s.share / "hol/checkall.py", "--go", s.bin / "pel-check",
                   "--py", "all", "--jobs", "2", "--log", s.work / ("independent-" + library), *bindings, *targets,
                   name="independent replay " + library).decode().strip().splitlines()[-1]
    check_replay(library + " operations", replay, "all")
    digests = proof_sets(s.share / "hol/checkall.py", s.work / ("independent-" + library), roots, functions, data["code"])
    return dict(policy_sha256=sha(policy), c_cases=cases, rust_cases=16384, exports=checked["exports"], proof_sets=digests,
                functions=functions, translations=count, independent=replay, rejections=denials(s) if denials else {},
                linked=[dict(platform=x["platform"], sha256=x["sha256"]) for x in checked["linked"]],
                edits=measurements(s) if measurements else {})


def resize(s):
    return owned_library(s, "resize", ("adjust", "tail", "relocate", "append", "observe"), 6930,
                         resize_rejections, resize_loop)


def vector(s):
    return owned_library(s, "vector", ("push", "truncate", "reserve", "relocate", "extend"), 8855,
                         vector_rejections, vector_loop)


def altered_image(s, library, function, result):
    root, = s.work.glob(f"{library}lib/build/library-1/*/{function}/build")
    image = bytearray((root / function).read_bytes())
    image[len(image) // 2] ^= 1
    altered = s.work / "altered-image"
    altered.write_bytes(image)
    refused = "program_machine differs from "
    logs = s.work / ("altered-" + library)
    s.run(sys.executable, "-I", "-B", s.share / "hol/checkall.py", "--go", s.bin / "pel-check",
          "--py", "all", "--jobs", "1", "--log", logs, "--image", root / "program.holproof",
          "program_machine", altered, root, reject=refused, name=f"altered {library} image")
    require(all(refused + str(altered) in (logs / name).read_text() for name in ("go0.log", "py0.log")),
            "both checkers must reject the altered image")
    result["altered"] = sha(altered)
    return result


def sequence(s):
    operations = ("append", "fill", "replace", "strip")
    result = owned_library(s, "sequence", operations, 8855, sequence_rejections, sequence_loop)
    return altered_image(s, "sequence", "replace8", result)


def reserve(s):
    operations = ("append", "extend", "insert", "reserve")
    result = owned_library(s, "reserve", operations, 8855, reserve_rejections, reserve_loop)
    return altered_image(s, "reserve", "reserve64", result)


def batch_rejections(s):
    denied = buffer_rejections(s, "batch", [
        ("self", "if b.try_extend(b) {} return n;", "cannot extend b from itself"),
        ("self_range", "if b.try_extend_from(b, 0, 0) {} return n;", "cannot extend b from itself"),
        ("part", "let p = &b[0..n]; if b.try_extend(src) {} return p[0] as usize;", "cannot update b while part p is live"),
        ("mutable", "let p = &mut b[0..n]; if b.try_extend_from(src, 0, n) {} p[0] = 0; return n;", "cannot update b while part p is live"),
        ("alias", "let p = &b[0..n]; if b.try_extend(p) {} return n;", "cannot update b while part p is live"),
        ("backedge", "let p = &b[0..n]; while b.len() > 0 invariant b.len() <= n decreases b.len() { let t = p[0]; if b.try_extend(src) { continue; } break; } return n;", "cannot update b while part p is live"),
        ("start", "if b.try_extend_from(src, b, 1) {} return n;", "cannot copy owner"),
        ("count", "if b.try_extend_from(src, 0, b) {} return n;", "cannot copy owner"),
        ("moved", "let c = move b; if b.try_extend(src) {} return c.len();", "cannot use b after owner b was moved"),
        ("released", "s.free(b); if b.try_extend(src) {} return n;", "cannot use b after owner b was freed"),
        ("join", "if b.try_extend(src) { s.free(b); } return 0;", "inconsistent ownership of b across branches"),
        ("pool", "if s.try_extend(src) {} return n;", "s needs a mutable buffer owner"),
        ("unnamed", "if b.try_extend(0) {} return n;", "expected a named slice"),
        ("empty", "if b.try_extend_from(src, 0, 0) { return b[n] as usize; } return n;", "this assert needs a proof of the bounds of b"),
        ("overlap", "if b.try_extend(s) {} return n;", "the same slice is passed as both & and &mut"),
        ("width", "if b.try_extend(words) {} return n;", "a slice whose elements are a different size"),
    ], ", src: &[u8], words: &[u64]")
    for method, entry in (("try_extend", "join8"), ("try_extend_from", "gather64")):
        app = application(s, "batchlib", entry, "invalid-" + entry)

        def reject(label, message):
            key = entry + "_" + label
            s.run(s.pel, "build", app, env={"PEL_FAST": "1", "PEL_NO_DIAGNOSE": "1"},
                  reject=message, name="wrong batch " + key)
            require(not any((app / "build" / f).exists() for f in ("main_body.holproof", "report.json", "program.bin")),
                    "substituted copy left usable evidence")
            denied[key] = message

        copy_overrides(s, app, method, reject)
    return denied


def batch_loop(s):
    return append_loop(s, "batch", "buf_join", "gather", "gather64",
                       ("n <= r, r <= s.len(),", "n <= r, r <= s.len(), n <= s.len(),"),
                       ("if b.try_extend(src)", "if src.len() > s.len() - n { return n; }\n        if b.try_extend(src)"),
                       entry="join8", args="s, n, src",
                       invalid=[("element", "b.try_extend(src)", "b.try_extend_from(src, 1, src.len())", "postcondition does not follow"),
                                ("offset", "b.try_extend(src)", "b.try_extend_from(src, 0, 0)", "postcondition does not follow")])


def batch(s):
    operations = ("join", "push_all", "gather", "window", "grow_batch", "replace_tail")
    result = owned_library(s, "batch", operations, 16384, batch_rejections, batch_loop)
    result["sibling"] = owned_library(s, "sibling", ("prefix", "suffix", "on_failure"), 16384)
    return altered_image(s, "batch", "gather64", result)

def within_rejections(s):
    denied = buffer_rejections(s, "within", [
        ("part", "let p = &b[0..n]; if b.try_extend_within(0, n) { return p[0] as usize; } return n;", "cannot update b while part p is live"),
        ("mutable", "let p = &mut b[0..n]; if b.try_extend_within(0, 0) {} p[0] = 1; return n;", "cannot update b while part p is live"),
        ("backedge", "let p = &b[0..n]; while b.len() > 0 invariant b.len() <= n decreases b.len() { let t = p[0]; if b.try_extend_within(0, 1) { continue; } break; } return n;", "cannot update b while part p is live"),
        ("start", "if b.try_extend_within(b, 1) {} return n;", "cannot copy owner"),
        ("count", "if b.try_extend_within(0, b) {} return n;", "cannot copy owner"),
        ("moved", "let c = move b; if b.try_extend_within(0, n) {} return c.len();", "cannot use b after owner b was moved"),
        ("released", "s.free(b); if b.try_extend_within(0, n) {} return n;", "cannot use b after owner b was freed"),
        ("join", "if b.try_extend_within(0, n) { s.free(b); } return 0;", "inconsistent ownership of b across branches"),
        ("pool", "if s.try_extend_within(0, 0) {} return n;", "s needs a mutable buffer owner"),
        ("empty", "if b.try_extend_within(n, 0) { return b[n] as usize; } return n;", "this assert needs a proof of the bounds of b"),
        ("self", "if b.try_extend(b) {} return n;", "cannot extend b from itself"),
        ("self_range", "if b.try_extend_from(b, 0, n) {} return n;", "cannot extend b from itself"),
    ])
    for entry in ("extend_range8", "grow_range64"):
        app = application(s, "withinlib", entry, "invalid-" + entry)

        def reject(label, message):
            key = entry + "_" + label
            s.run(s.pel, "build", app, env={"PEL_FAST": "1", "PEL_NO_DIAGNOSE": "1"},
                  reject=message, name="wrong within " + key)
            require(not any((app / "build" / f).exists() for f in ("main_body.holproof", "report.json", "program.bin")),
                    "substituted within copy left usable evidence")
            denied[key] = message

        copy_overrides(s, app, "try_extend_within", reject, "copy_within")
    return denied


def within_edit_loop(s):
    method = "b.try_extend_within(start, count)"
    return append_loop(s, "within", "buf_extend_range", "grow", "grow_range64",
                       ("n <= r, r <= s.len(),", "n <= r, r <= s.len(), n <= s.len(),"),
                       ("if " + method, "if start > n { return n; }\n        if " + method),
                       entry="extend_range8", args="s, n, start, count",
                       invalid=[("element", method, "b.try_extend_within(0, count)", "postcondition does not follow"),
                                ("offset", method, "b.try_extend_within(start, 0)", "postcondition does not follow")])


def within(s):
    operations = ("extend_range", "copy_range", "grow_range", "replace_range", "repeat_prefix")
    result = owned_library(s, "within", operations, 16384, within_rejections, within_edit_loop)
    return altered_image(s, "within", "extend_range64", result)


def homes(s):
    library = "reserve"
    checks = runpy.run_path(str(s.share / "hol/homescheck.py"))
    modes = {"default": ({}, CLIENTS / "reserve.policy", ("append8",)),
             "registers": (dict(PEL_OPT="registers"), CLIENTS / "reserve-registers.policy", ("append8", "insert8"))}
    roots, results = {}, {}
    for mode, (settings, stored, exports) in modes.items():
        app = s.example("reservelib", "reservelib-" + mode)
        manifest = json.loads((app / "pel.lib.json").read_bytes())
        names = {library + "_" + e for e in exports}
        require(manifest["name"] == library and set(exports) < set(manifest["exports"]), "unexpected reserve library")
        (app / "pel.lib.json").write_text(json.dumps(dict(manifest, exports=list(exports)), indent=2) + "\n")
        policy = s.work / (mode + ".policy")
        kit = s.work / (mode + ".kit")
        draft = json.loads(s.run(s.pel, "policy", "--lib", app, "-o", policy, "--jobs", "2", "--json",
                                 env=settings, name="homes policy " + mode))
        reference, proposed = (json.loads(p.read_bytes()) for p in (stored, policy))
        require(draft["policy_sha256"] == sha(policy) and proposed["exports"].keys() == names
                and proposed["exports"] == {k: reference["exports"][k] for k in names}
                and {k: v for k, v in proposed.items() if k != "exports"} == {k: v for k, v in reference.items() if k != "exports"},
                "exports differ from the stored " + mode + " policy")
        built = json.loads(s.run(s.pel, "build", "--lib", app, "--policy", policy, "-o", kit, "--jobs", "2", "--json",
                                 env=settings, name="build homes " + mode))
        require(built["verified"] and built["name"] == library and built["policy_sha256"] == sha(policy)
                and built["body_sha256"].keys() == names, "incomplete " + mode + " build")
        checked = s.verify(kit, policy)
        require(checked["body_sha256"] == built["body_sha256"] and checked["exports"].keys() == names,
                "receipt differs from the " + mode + " build")
        folders = roots[mode] = {library + "_" + p.parent.name: p for p in sorted(app.glob("build/library-1/*/*/build"))}
        require(folders.keys() == names, "missing library projects in " + mode)
        functions = {}
        for name, folder in folders.items():
            report = json.loads((folder / "report.json").read_bytes())
            binary = folder / folder.parent.name
            require(report["exact"] and not any(report[k] for k in ("given", "free", "open", "assumptions"))
                    and sha(binary) == built["body_sha256"][name] and report["linked_bytes"] == binary.stat().st_size,
                    "uncertified " + name)
            functions[name] = dict(bytes=binary.stat().st_size, proofs={p.stem: sha(p) for p in folder.glob("*.holproof")})
        results[mode] = dict(policy_sha256=sha(stored), code=built["body_sha256"], functions=functions,
                             stack={k: v["stack_bytes"] for k, v in checked["exports"].items()})
    logs = s.work / "independent-homes"
    targets = sorted(roots["registers"].values())
    bindings = [item for root in targets for item in
                ("--image", root / "program.holproof", "program_machine", root / root.parent.name)]
    replay = s.run(sys.executable, "-I", "-B", s.share / "hol/checkall.py", "--go", s.bin / "pel-check",
                   "--py", "all", "--jobs", "2", "--log", logs, *bindings, *targets,
                   name="independent replay homes").decode().strip().splitlines()[-1]
    check_replay("register homes", replay, "all")
    after = results["registers"]
    digests = proof_sets(s.share / "hol/checkall.py", logs, roots["registers"], after["functions"], after["code"])
    found = checks["features"](*(checks["sources"](roots[mode]) for mode in modes))
    rejected, equivalent = checks["evidence"](s, roots["registers"], found)
    return dict(modes=results, independent=replay, proof_sets=digests, chosen=found["chosen"], homes=found["homes"],
                leaf=found["leaf"], instructions=found["counts"], rejections=rejected, equivalent=equivalent)


def handoff(s):
    library = "handoff"
    owners = {"push_all8", "push_all64", "append8", "append64", "start8", "start64"}
    checks = runpy.run_path(str(s.share / "hol/handoffcheck.py"))
    stored = CLIENTS / "handoff.policy"
    app = s.example("handoff", "handofflib")
    manifest = json.loads((app / "pel.lib.json").read_bytes())
    names = {library + "_" + e for e in manifest["exports"]}
    require(manifest["name"] == library and len(names) == 17 and {library + "_" + e for e in owners} < names,
            "unexpected handoff library")
    policy = s.work / "handoff.policy"
    kit = s.work / "handoff.kit"
    draft = json.loads(s.run(s.pel, "policy", "--lib", app, "-o", policy, "--jobs", "2", "--json", name="handoff policy"))
    require(draft["policy_sha256"] == sha(policy) == sha(stored), "handoff policy differs from the stored policy")
    reviewed = json.loads(policy.read_bytes())["exports"]
    for name, entry in reviewed.items():
        export = name.removeprefix(library + "_")
        output = "space" if export.startswith("start") else "pel__own_b"
        if export in owners:
            require(len(entry["owners"]) == 1 and entry["output"] == output
                    and "pel_main_unique_" + output + "_kept" in entry["theorem_sha256"], "missing owner record for " + name)
        else:
            require("owners" not in entry and "pel_main_unique_s" in entry["theorem_sha256"], "unexpected owner record for " + name)
    built = json.loads(s.run(s.pel, "build", "--lib", app, "--policy", policy, "-o", kit, "--jobs", "2", "--json",
                             name="build handoff"))
    require(built["verified"] and built["name"] == library and built["policy_sha256"] == sha(policy)
            and built["body_sha256"].keys() == names, "incomplete handoff build")
    header = (kit / (library + ".h")).read_text()
    require(header.count("size_t b_cap, size_t b_len") == 4 and header.count("size_t space_cap") == 2,
            "owner names missing from the C header")
    hosts = s.link(CLIENTS / "handoff.c", kit, library, "handoff-host", CLIENTS / "handoff.rs")
    checked = s.verify(kit, policy, hosts)
    require(checked["body_sha256"] == built["body_sha256"] and checked["exports"].keys() == names,
            "receipt differs from the handoff build")
    roots = {library + "_" + p.parent.name: p for p in sorted(app.glob("build/library-1/*/*/build"))}
    require(roots.keys() == names, "missing handoff projects")
    functions = {}
    for name, folder in roots.items():
        export = folder.parent.name
        body = folder / export
        report = json.loads((folder / "report.json").read_bytes())
        require(report["exact"] and not any(report[k] for k in ("given", "free", "open", "assumptions"))
                and sha(body) == built["body_sha256"][name] and report["linked_bytes"] == body.stat().st_size,
                "uncertified " + name)
        facts = (folder / "main_facts.thy").read_text()
        spare = [x for x in report.get("owner_spare", []) if x.startswith("main: ")]
        if export in owners:
            output = reviewed[name]["output"]
            require(not report["main_fixed"] and len(spare) == 1 and spare[0].startswith("main: free " + output + "[")
                    and f"theorem pel_main_unique_{output}_kept:" in facts, "owner spare not proved for " + name)
        else:
            require(report["main_fixed"] and not spare and "theorem pel_main_unique_s:" in facts, "output not unique for " + name)
        functions[name] = dict(bytes=body.stat().st_size, proofs={p.stem: sha(p) for p in folder.glob("*.holproof")},
                               bodies={p.stem: p.stat().st_size for p in folder.glob("*_body.holproof")},
                               owner=export in owners)
    count = dual_translations(s, app, len(names))
    targets = sorted(roots.values())
    bindings = [item for root in targets for item in
                ("--image", root / "program.holproof", "program_machine", root / root.parent.name)]
    logs = s.work / ("independent-" + library)
    replay = s.run(sys.executable, "-I", "-B", s.share / "hol/checkall.py", "--go", s.bin / "pel-check",
                   "--py", "all", "--jobs", "2", "--log", logs, *bindings, *targets,
                   name="independent replay handoff").decode().strip().splitlines()[-1]
    check_replay("handoff", replay, "all")
    digests = proof_sets(s.share / "hol/checkall.py", logs, roots, functions, built["body_sha256"])
    rejected = checks["evidence"](s, library, app, kit, policy)
    cases = (s.share / "examples/handoff_bad/expected.tsv").read_text().splitlines()
    bad = s.run("sh", s.share / "hol/handoff_bad.sh", s.bin, s.work / "handoff-bad", name="handoff rejections").decode()
    require(bad.splitlines() == ["rejected: " + line.split("\t")[0] for line in cases], "handoff rejections differ")
    result = dict(policy_sha256=sha(policy), c_cases=1523, rust_cases=65536, exports=checked["exports"],
                  code=built["body_sha256"], proof_sets=digests, functions=functions, translations=count,
                  independent=replay, rejections=rejected, refused=len(cases),
                  linked=[dict(platform=x["platform"], sha256=x["sha256"]) for x in checked["linked"]])
    result["images"] = checks["reject_images"](s, roots["handoff_push_all8"])
    result["edits"] = handoff_loop(s)
    return altered_image(s, library, "push_all8", result)


def handoff_loop(s):
    bench = runpy.run_path(str(s.share / "hol/devloop.py"))
    trial = bench["Trial"](s.work / "handoff-trial", s.bin, int(s.env["PEL_JOBS"]), {})
    trial.env.update(PEL_FAST="1", PEL_OLD="0", PEL_NO_DIAGNOSE="1")
    app = application(s, "handoff", "copy8", "lend")
    source = app / "main.pel"
    module = app / "push_all.pel"
    original, body = source.read_text(), module.read_text()
    binary = app / "build" / app.name

    def run(label, **kwargs):
        return trial.build(label, app, shape="arm64", **kwargs)

    def confirm(label):
        build = app / "build"
        trial.replay(label, app, ("--py", "all", "--image", build / "program.holproof", "program_machine", binary))

    initial = run("lend")
    callee = "push_all__pel_u8"
    require({callee + "_body", "push_all8_body", "main_body"} <= initial["proof_sha256"].keys(), "missing handoff bodies")
    require(run("repeat", PEL_NO_SEARCH="1") == initial, "unstable handoff proof")
    contract_edit = ("r == a.len(),", "r == a.len(), r <= s.len(),")
    body_edit = ("if src.len() > b.capacity() - b.len() { return; }",
                 "if src.len() > b.capacity() - b.len() { return; }\n    if src.len() == 0 { return; }")
    require(original.count(contract_edit[0]) == 1 and body.count(body_edit[0]) == 1, "ambiguous handoff edit")
    source.write_text(original.replace(*contract_edit))
    contract = run("contract")
    require(contract["code"] == initial["code"] and "program" in trial.rows["contract"]["rebindings"]["kept"],
            "changed code after a caller postcondition edit")
    confirm("contract_replay")
    source.write_text(original)
    require(run("restore", PEL_NO_SEARCH="1") == initial, "handoff proof did not restore")
    module.write_text(body.replace(*body_edit))
    callee_edit = run("callee")
    require(callee_edit["code"] != initial["code"], "unchanged callee code")
    module.write_text(body)
    require(run("undo", PEL_NO_SEARCH="1") == initial, "changed handoff proof after undo")
    changes = {}
    for label, edited, expected in [("contract", contract, {"main_body", "main_face", "main_facts"}),
                                    ("callee", callee_edit, HANDOFF_CALLEE)]:
        base, changed = initial["proof_sha256"], edited["proof_sha256"]
        found = {k for k in base if base[k] != changed[k]}
        require(base.keys() == changed.keys() and found == expected, f"incorrect proof reuse after {label}: {sorted(found)}")
        changes[label] = sorted(expected)
    cases = [("caller", source, "push_all8(&mut own b, &a[i..i + 1]);", "push_all8(&mut own b, &a[i..i]);", HANDOFF_REASONS["caller"]),
             ("result", source, "return b.len();", "return b.len() + 1;", "postcondition does not follow"),
             ("callee_element", module, "b.try_push(src[i])", "b.try_push(src[0])", HANDOFF_REASONS["callee_element"])]
    for label, file, old, new, reason in cases:
        text = file.read_text()
        require(text.count(old) == 1, "unexpected handoff source for " + label)
        file.write_text(text.replace(old, new))
        run(label, reject=reason)
        name = "main" if file == source else callee
        require(not (app / "build" / (name + "_body.holproof")).exists()
                and sha(binary) == initial["code"]["arm64-function"], "stale proof or overwritten image for " + label)
        file.write_text(text)
        require(run("fixed_" + label, PEL_NO_SEARCH="1") == initial, "changed proof after repair of " + label)
    confirm("replay")
    return dict(lend=initial["code"], callee=callee_edit["code"], changes=changes,
                rejected={label: reason for label, _, _, _, reason in cases},
                **{k: row["replay"] for k, row in trial.rows.items() if "replay" in row})


HANDOFF_CALLEE = {"push_all__pel_u8_body", "push_all__pel_u8_code", "program"}
HANDOFF_REASONS = {"caller": "loop invariant is not shown again", "callee_element": "loop invariant is not shown again"}
