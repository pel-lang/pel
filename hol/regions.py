import json
from pathlib import Path
import sys
import zipfile


NAMES = ("regiontouch", "regionfill", "regioncopy", "regionarena")
CLAIMS = {"program_machine_code", "program_sized", "vm_machine_code", "region_machine_code",
          "region_made", "region_sized", "region_requires", "region_result", "pel_main_unique", "pel_main_unique_data"}


def prepare(s, name, model):
    app = s.example(name)
    bundle, policy, obj = [app.with_suffix(t) for t in (".pack", ".policy", ".o")]
    s.run(s.pel, "build", app)
    s.run(s.pel, "pack", app, "-o", bundle, reject="pel approve")
    review = json.loads(s.run(s.pel, "review", app, "--json"))
    s.run(s.pel, "approve", app, "--expect", review["proposed_lock_sha256"])
    s.run(s.pel, "build", app, env={"PEL_APPROVED": "1"})
    s.run(s.pel, "policy", app, "-o", policy)
    if not model.exists():
        s.run(s.pel, "model", app, "-o", model)
    s.run(s.pel, "pack", app, "-o", bundle, "--model", model)
    verify = (s.verifier, bundle, "--policy", policy, "--model", model, "--symbol", "pel_" + name)
    receipt = json.loads(s.run(*verify, "--object", obj, "--json", name="verify object " + name, env={"PATH": "/no-tools"}))
    binary = app / "build" / name
    require(receipt["verified"] and receipt["target"] == "pel-linux-arm64-region-1"
            and receipt["policy_sha256"] == sha(policy) and receipt["function_sha256"] == sha(binary)
            and receipt["symbol"] == "pel_" + name and receipt.pop("object_sha256") == sha(obj)
            and receipt["inference_steps"] > 0 and receipt["stack_bytes"] > 0
            and set(receipt["checked_theorems"]) >= CLAIMS and binary.stat().st_mode & 0o111 == 0,
            "incomplete region verification " + name)
    return app, bundle, policy, obj, verify, receipt


def clients(s, objects, base="regions", expected=b"2048\n", profile=False):
    sysroot = Path(s.run(*s.rustc, "--print", "sysroot").decode().strip())
    linker = sysroot / "lib/rustlib/aarch64-apple-darwin/bin/rust-lld"
    env = {"DYLD_LIBRARY_PATH": str(sysroot / "lib")}
    c, rust, obj = [s.work / name for name in (base + "-c", base + "-rust", base + ".o")]
    src = s.share / "hol/clients"
    s.run("cc", "-target", "aarch64-linux-gnu", "-std=c17", "-Wall", "-Wextra", "-Werror", "-O2",
          "-I", s.share / "lib", "-DPEL_FREESTANDING", "-ffreestanding", "-fno-stack-protector",
          "-c", src / (base + ".c"), "-o", obj)
    s.run(linker, "-flavor", "gnu", "-m", "aarch64elf", "-static", "-o", c, obj, *objects, env=env)
    flags = [arg for path in objects for arg in ("-C", f"link-arg={path}")]
    s.run(*s.rustc, "--edition", "2021", "-D", "warnings", "-O", "--target", "aarch64-unknown-linux-musl",
          "-C", f"linker={linker}", *flags, src / (base + ".rs"), "-o", rust, env=env)
    mode = "profile" if profile else False
    s.guests.append((c.name, c, b"", b"", mode))
    s.guests.append((rust.name, rust, b"", expected, mode))
    return [c, rust]


def reported_links(links):
    return [dict(item, path=Path(item["path"]).name) for item in links]


def reported_receipt(receipt):
    return dict(receipt, linked=reported_links(receipt["linked"]))


def check_links(s, data, hosts, model):
    app, bundle, policy, _, verify, receipt = data
    args = [arg for exe in hosts for arg in ("--linked", exe)]
    got = json.loads(s.run(*verify, *args, "--json", env={"PATH": "/no-tools"}, name="verify links " + app.name))
    links = [dict(path=str(p), platform="linux-arm64", sha256=sha(p)) for p in hosts]
    require(got == dict(receipt, linked=links), "region link receipts disagree for " + app.name)
    if s.crosscheck:
        s.regions.append((bundle, policy, got, model))
    s.reproduce(app, False, policy, got, hosts[0].name)
    return reported_receipt(got)


def crosscheck(s, applications):
    log = s.run(sys.executable, "-I", "-B", s.share / "hol/checkall.py", "--go", s.bin / "pel-check",
                "--py", "all", "--jobs", "2", "--log", s.work / "crosscheck",
                *(app / "build" for app in applications), name="independent region replay")
    result = log.decode().strip().splitlines()[-1]
    check_replay("Linux regions", result, "all")
    return result


def shared_replay(s, projects, model):
    args = [token for _, bundle, policy, *_ in projects for token in ("--pair", bundle, policy)]
    results = json.loads(s.run(s.verifier, *args, "--model", model, "--json", env={"PATH": "/no-tools"},
                               name="reuse region model"))
    counts = [r["shared_model_proofs"] for r in results]
    require(len(results) == len(projects) and counts[0] == 0 and len(set(counts[1:])) == 1 and counts[1] > 0,
            "expected one replay of the shared region model")
    for result, (*_, receipt) in zip(results, projects):
        require(dict(result, shared_model_proofs=0, symbol=receipt["symbol"]) == receipt,
                "region model sharing changed the claims")
    return counts
def region_loop(s):
    trial = s.measurements("region")
    touch = s.example("regiontouch", "measure-touch")
    fill = s.example("regionfill", "measure-fill")
    copy = s.example("regioncopy", "measure-copy")
    source = touch / "main.pel"
    text = source.read_text()
    initial = trial.build("touch", touch, shape="region")

    def allocator(app):
        paths = (app / "build/regionentry.uses").read_text().splitlines()
        libs = [Path(p) for p in paths if p.endswith("/region.lib")]
        require(len(libs) == 1 and libs[0].resolve(strict=True).is_relative_to((trial.work / "cache").resolve(strict=True)), "expected one shared allocator")
        return sha(libs[0].with_suffix(".holproof"))

    shared = allocator(touch)
    require(trial.build("repeat", touch, shape="region", PEL_NO_SEARCH="1") == initial, "region changed on repeat")
    source.write_text(text.replace("old_byte", "saved"))
    require(trial.build("rename", touch, shape="region", PEL_NO_SEARCH="1") == initial, "local rename changed region")
    source.write_text(text.replace("r <= 255,", "r <= 255, r < 256,"))
    contract = trial.build("contract", touch, shape="region")
    require(contract["code"] == initial["code"] and trial.rows["contract"]["bodies"]["searched"] == ["main"]
            and all(contract["proof_sha256"][k] != initial["proof_sha256"][k] for k in ("main_body", "regionentry")),
            "region contract was not rechecked")
    linked = touch / "build" / touch.name
    previous = sha(linked)
    for label, body, why in [
        ("precondition", text.replace("0 < requested", "1 < requested"), "must accept all granted capacities"),
        ("sentinel", text.split("    requires")[0] + "    ensures r == value, "
         "forall i in 0..data.len(): data[i] == old(data)[i]\n{\n    return value;\n}\n", "must exclude 18446744073709551615")
    ]:
        source.write_text(body)
        trial.build(label, touch, shape="region", reject=why)
        require(not (touch / "build/regionentry.holproof").exists() and sha(linked) == previous,
                f"invalid {label} left a link proof or replaced the output")
    source.write_text(text.replace("] = 255;", "] = 254;"))
    trial.build("invalid", touch, shape="region", reject="postcondition does not follow")
    require(not (touch / "build/main_body.holproof").exists() and sha(linked) == previous,
            "bad region edit left a stale body or replaced the output")
    source.write_text(text)
    require(trial.build("restore", touch, shape="region", PEL_NO_SEARCH="1") == initial, "region restore changed output")
    source.write_text(text.replace("else { 255 }", "else { 127 }").replace("] = 255;", "] = 127;").replace("256", "128"))
    changed = trial.build("saturate", touch, shape="region")
    require(changed["code"] != initial["code"] and trial.rows["saturate"]["bodies"]["searched"] == ["main"]
            and allocator(touch) == shared, "byte limit edit did not reuse the allocator")
    for label, app in [("fill", fill), ("copy", copy)]:
        trial.build(label, app, shape="region")
        require(allocator(app) == shared and trial.rows[label]["bodies"]["searched"] == ["main"],
                f"{label} did not reuse the allocator")
    trial.replay("replay", copy)
    return dict(original=initial["code"], changed=changed["code"], allocator=shared, replay=trial.rows["replay"]["replay"])


def source_checks(s, app):
    config = (app / "pel.toml").read_text()
    source = (app / "main.pel").read_text()
    abi = "the region target needs main"
    mode = "the region target requires exact"
    cases = {
        "immutable": (source.replace("&mut ", "&"), "", abi),
        "wide": (source.replace("[u8]", "[u64]"), "", abi),
        "missing": (source.replace("previous: usize, ", ""), "", abi),
        "argument": (source.replace("previous: usize", "previous: u8"), "", abi),
        "result": (source.replace("r: usize", "r: u8"), "", abi),
        "portable": (source, "x86_64 = true", "x86_64 = true requires"),
        "timing": (source, "constant_time = true", mode),
        "relaxed": (source, "exact = false", mode),
        "counted": (source, "step_limit = [1000, 1]", "step_limit requires a single compiled main"),
    }
    for label, (body, extra, reason) in cases.items():
        bad = s.work / ("bad-" + label)
        bad.mkdir()
        (bad / "main.pel").write_text(body)
        (bad / "pel.toml").write_text(config + extra + "\n")
        build(s, bad, reject=reason)
    changed = s.work / "target-change"
    changed.mkdir()
    for name in ["main.pel", "approved.text", "approved.lock"]:
        (changed / name).write_bytes((app / name).read_bytes())
    (changed / "pel.toml").write_text(config.replace('"region"', '"function"'))
    build(s, changed, reject="main.target changed", env={"PEL_APPROVED": "1"})
    return [*cases, "target"]


def rejection_checks(s, projects, hosts, model):
    app, bundle, policy, _, verify, receipt = projects[0]
    checked = entry_checks(s, app, bundle, policy, model, region=True)
    image = (app / "build" / app.name).read_bytes()
    caller = hosts[0].read_bytes()
    require(caller.count(image) == 1, "cannot locate the called region function")
    pos = caller.index(image) + 156
    changed = s.work / "different-caller"
    changed.write_bytes(caller[:pos] + bytes([caller[pos] ^ 1]) + caller[pos + 1:])
    out = s.work / "region-rejected.o"
    for label, flags, reason in [
        ("caller", [*verify, "--linked", changed], "linked bytes differ"),
        ("symbol", [*verify[:-1], "missing", "--linked", hosts[0]], "missing or ambiguous linked symbol"),
        ("wrong-policy", [s.verifier, bundle, "--policy", projects[1][2], "--model", model,
                          "--symbol", receipt["symbol"]], "contract differs from policy"),
        ("no-model", [s.verifier, bundle, "--policy", policy, "--symbol", receipt["symbol"]], "needs --model FILE"),
        ("name", [*verify[:-1], "../invalid"], "expected --symbol NAME"),
        ("no-symbol", verify[:-2], "expected --symbol NAME"),
    ]:
        result = json.loads(s.run(*flags, "--object", out, "--json", env={"PATH": "/no-tools"},
                                  reject=reason, name="reject region " + label))
        require(not result["verified"] and not out.exists(), "invalid object produced at " + label)
        checked.append(label)
    s.run(*verify[:-2], "--elf", hosts[0], reject="region functions do not contain an ELF")
    checked.append("elf")
    raw = s.work / "region.raw"
    s.run(*verify[:-2], "--extract", raw)
    require(raw.read_bytes() == image and raw.stat().st_mode & 0o111 == 0, "invalid raw region extraction")
    source = app / "main.pel"
    original = source.read_text()
    try:
        source.write_text(original + "\n")
        s.run(s.pel, "pack", app, "-o", out, reject="stale build receipt")
        require(not out.exists(), "stale package was accepted")
        checked.append("stale")
    finally:
        source.write_text(original)
    return checked


def substitution(s, reference, model):
    app = s.example("regiontouch", "replacement")
    source = app / "main.pel"
    header, sep, _ = source.read_text().partition("    let old_byte")
    require(sep, "no callback body")
    source.write_text(header + """    let mut byte: u8 = 255;
    if value < 256 { byte = value as u8; }
    let result = put::<u8>(data, requested - 1, byte);
    return result;
}
""")
    for module in ("get.pel", "get.peli", "put.pel"):
        (app / module).write_bytes((s.share / "examples/elements" / module).read_bytes())
    getter = app / "get.pel"
    original = getter.read_text()
    edited = original.replace("    return s[i]", "    if i == 0 { return s[0] as usize; }\n    return s[i]")
    policy = app.with_suffix(".policy")
    s.run(s.pel, "build", app)
    s.run(s.pel, "approve", app)
    env = {"PEL_APPROVED": "1", "PEL_NO_DIAGNOSE": "1"}
    s.run(s.pel, "build", app, env=env)
    s.run(s.pel, "policy", app, "-o", policy)
    a, b = [json.loads(p.read_bytes()) for p in (reference, policy)]
    require(a["contract_sha256"] == b["contract_sha256"] and a["stack_bytes"] < b["stack_bytes"],
            "expected the same public contract and a deeper stack")

    def snapshot():
        out = app / "build"
        return {p.stem: sha(p) for p in out.glob("*.holproof")}

    def verified(tag):
        bundle = app.with_suffix("." + tag)
        s.run(s.pel, "pack", app, "-o", bundle, "--model", model)
        if tag == "first":
            s.run(s.verifier, bundle, "--model", model, "--policy", reference, reject="stack requirement differs")
        got = json.loads(s.run(s.verifier, bundle, "--model", model, "--policy", policy, "--json",
                               env={"PATH": "/no-tools"}, name="region replacement " + tag))
        require(got["verified"] and got["policy_sha256"] == sha(policy) and CLAIMS <= set(got["checked_theorems"])
                and got["function_sha256"] == sha(app / "build" / app.name), "region replacement mismatch")
        return got["function_sha256"]

    before = snapshot()
    first = verified("first")
    profile = s.work / "replacement.tsv"
    getter.write_text(edited)
    s.run(s.pel, "build", app, env=dict(env, PEL_PROFILE=str(profile), PEL_PROOF_CACHE_MB="0"))
    after = snapshot()
    records = [line.split("\t") for line in profile.read_text().splitlines() if line.startswith("run\t")]
    changes = [r[1] for r in records if r[1].endswith("_body") and r[4] == "proved"]
    require(changes == ["get__pel_u8_body"] and before.keys() == after.keys()
            and all(before[k] == after[k] for k in ("main_body", "put__pel_u8_body"))
            and all(before[k] != after[k] for k in ("get__pel_u8_body", "program", "regionentry")),
            "a changed generic implementation did not invalidate precisely the body and both links")
    second = verified("second")
    require(first != second, "the alternate region implementation was not exercised")
    getter.write_text(edited.replace("return s[0] as usize", "return 0"))
    build(s, app, reject="postcondition does not follow", env=env)
    require(not (app / "build/get__pel_u8_body.holproof").exists(), "bad generic body retained a proof")
    restored = []
    cached = dict(env, PEL_NO_SEARCH="1")
    for body, proofs, code, settings in [(original, before, first, cached), (edited, after, second, env),
                                         (original, before, first, cached), (edited, after, second, cached),
                                         (original, before, first, cached)]:
        getter.write_text(body)
        s.run(s.pel, "build", app, env=settings)
        restored.append(sha(app / "build" / app.name))
        require(snapshot() == proofs and restored[-1] == code, "generic restore changed evidence")
    return app, dict(first=first, second=second, bodies=changes, old_stack=a["stack_bytes"], new_stack=b["stack_bytes"],
                     restored=restored)


def regions(s):
    model = s.work / "region.model"
    projects = [prepare(s, name, model) for name in NAMES]
    hosts = clients(s, [item[3] for item in projects])
    linked = [check_links(s, item, hosts, model) for item in projects]
    public = [item[0] for item in projects]
    changes = sum(translations(s, app) for app in public)
    shared = shared_replay(s, projects, model)
    rejected = source_checks(s, public[0])
    delivery = rejection_checks(s, projects, hosts, model)
    generic, replacements = substitution(s, projects[0][2], model)
    result = crosscheck(s, [*public, generic])
    return dict(links=linked, shared=shared, translations=changes, independent=result, rust_operations=2048, arena_operations=1024,
                rejected=rejected, delivery=delivery, replacement=replacements, edits=region_loop(s))
