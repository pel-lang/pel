import json
from pathlib import Path
import shutil
import sys


def atomic_loop(s, pure=False):
    trial = s.measurements("transitions" if pure else "atomic")
    shape = "arm64" if pure else "atomic"
    target = "arm64-function" if pure else "arm64-lse-atomic"

    def project(name):
        path = s.example(name)
        if pure:
            (path / "pel.toml").write_text('path = "driver"\ntarget = "function"\n')
        return path

    def run(label, path, **kwargs):
        return trial.build(label, path, shape=shape, **kwargs)

    fifo = project("atomicfifo")
    body, interface = (fifo / ("enqueue." + ext) for ext in ("pel", "peli"))
    source, face = body.read_text(), interface.read_text()
    base = run("fifo", fifo)
    require(run("repeat", fifo, PEL_NO_SEARCH="1") == base, "changed on repeat")
    body.write_text(source.replace("return state * 256 + value;", "return value + state * 256;"))
    edit = run("implementation", fifo)
    require(edit["code"] != base["code"] and edit["proof_sha256"]["main_body"] == base["proof_sha256"]["main_body"],
            "changing one callee did not preserve its caller and update the image")
    if not pure:
        require(edit["proof_sha256"]["atomicentry"] != base["proof_sha256"]["atomicentry"],
                "atomic entry proof ignored a new implementation")
    body.write_text(source)
    require(run("undo", fifo, PEL_NO_SEARCH="1") == base, "undo changed the image")
    for path, text in ((body, source), (interface, face)):
        path.write_text(text.replace("ensures r ==", "ensures 0 < r, r =="))
    changed = run("contract", fifo)
    require(changed["code"] == base["code"]
            and changed["proof_sha256"]["main_body"] != base["proof_sha256"]["main_body"],
            "wrong invalidation for an edited contract")
    interface.write_text(face)
    body.write_text(source.replace("return state * 256 + value;", "return value;"))
    run("invalid", fifo, reject="postcondition does not follow")
    require(not (fifo / "build/enqueue_body.holproof").exists()
            and sha(fifo / "build" / fifo.name) == base["code"][target], "invalid body left stale results")
    body.write_text(source)
    require(run("restore", fifo, PEL_NO_SEARCH="1") == base, "restore changed the image")
    clone = s.work / "relocated"
    shutil.copytree(fifo, clone, ignore=shutil.ignore_patterns("build"))
    require(run("relocate", clone, PEL_NO_SEARCH="1") == base, "moved proofs differ")
    refs = project("atomicrefs")
    second = run("references", refs)
    require(second["code"] != base["code"], "distinct transitions shared a linked image")
    require(run("references_repeat", refs, PEL_NO_SEARCH="1") == second, "reference update changed on repeat")
    trial.replay("replay", clone)
    trial.replay("references_replay", refs)
    return dict(fifo=base["code"], references=second["code"], changed=edit["code"],
                replay=trial.rows["replay"]["replay"], references_replay=trial.rows["references_replay"]["replay"])


def transitions(s):
    return atomic_loop(s, pure=True)


CLAIMS = {"program_machine_code", "program_sized", "pel_main_unique", "lse_finite", "lse_linked",
          "atomic_machine_code", "atomic_made", "atomic_sized", "atomic_requires", "lse_ldar_decode", "lse_casal_decode"}
NAMES = ("atomicfifo", "atomicrefs")


def prepare(s, name, model):
    app = s.example(name, Path("components") / name)
    bundle, policy = (app.with_suffix(ext) for ext in (".pack", ".policy"))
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
    binary = app / "build" / name
    report = json.loads(s.run(s.pel, "report", app, "--json"))
    draft = json.loads(policy.read_text())
    objects = []
    receipt = None
    for option, platform in (("--mach-object", "macos"), ("--object", "linux")):
        path = app.with_suffix(f".{platform}.o")
        data = json.loads(s.run(*verify, option, path, "--json", env={"PATH": "/no-tools"}, name="verify " + name + " " + platform))
        require(data.pop("object_sha256") == sha(path) and (receipt is None or receipt == data),
                "different proofs for the two object formats")
        receipt = data
        objects.append(path)
    digest = sha(binary)
    require(receipt["verified"] and receipt["target"] == draft["format"] == "pel-arm64-lse-atomic-1"
            and receipt["symbol"] == "pel_" + name and receipt["policy_sha256"] == sha(policy)
            and receipt["function_sha256"] == digest and set(receipt["checked_theorems"]) == CLAIMS
            and receipt["inference_steps"] > 0 and receipt["shared_model_proofs"] == 0
            and draft["parameters"] == ["usize"] * 3 and report["exact"] and not report["assumptions"]
            and draft["stack_bytes"] == receipt["stack_bytes"] == report["stack_bytes"] > 0
            and binary.stat().st_mode & 0o111 == 0 and report["targets"] ==
            [dict(target="arm64-lse-atomic", file=name, sha256=digest, entry_theorem="atomic_machine_code")],
            "incomplete atomic evidence for " + name)
    return dict(app=app, bundle=bundle, policy=policy, objects=objects, verify=verify, receipt=receipt, image=binary)


def clients(s, projects):
    src = s.share / "hol/clients"
    mac, linux = zip(*(p["objects"] for p in projects))
    sysroot = Path(s.run(*s.rustc, "--print", "sysroot").decode().strip())
    linker = sysroot / "lib/rustlib/aarch64-apple-darwin/bin/rust-lld"
    libs = {"DYLD_LIBRARY_PATH": str(sysroot / "lib")}
    c, rust, guest, threaded = [s.work / n for n in ("atomic-host-c", "atomic-host-rust", "atomic-c", "atomic-rust")]
    flags = ["-std=c17", "-Wall", "-Wextra", "-Werror", "-O2", "-I", s.share / "lib"]
    s.run("cc", "-arch", "arm64", *flags, "-pthread", src / "atomics.c", *mac, "-o", c)
    s.run(c, name="C reference contention")
    obj = guest.with_suffix(".o")
    s.run("cc", "-target", "aarch64-linux-gnu", *flags, "-DPEL_FREESTANDING", "-ffreestanding",
          "-fno-stack-protector", "-c", src / "atomics.c", "-o", obj)
    s.run(linker, "-flavor", "gnu", "-m", "aarch64elf", "-static", "-o", guest, obj, *linux, env=libs)
    for target, out, objects, extra in (("aarch64-apple-darwin", rust, mac, ()),
                                        ("aarch64-unknown-linux-musl", threaded, linux, ("-C", f"linker={linker}"))):
        args = [arg for path in objects for arg in ("-C", f"link-arg={path}")]
        s.run(*s.rustc, "--edition", "2021", "-D", "warnings", "-O", "--target", target,
              *extra, *args, src / "atomics.rs", "-o", out, env=libs)
    expected = b"65536 32768 8\n"
    require(s.run(rust, name="Rust FIFO publication and leases") == expected, "unexpected Rust atomic result")
    s.guests.extend([(guest.name, guest, b"", b"", False), (threaded.name, threaded, b"", expected, False)])
    return [c, rust, guest, threaded]


def linked(s, item, hosts, model):
    args = [part for exe in hosts for part in ("--linked", exe)]
    app = item["app"]
    data = json.loads(s.run(*item["verify"], *args, "--json", env={"PATH": "/no-tools"}, name="atomic links " + app.name))
    links = [dict(path=str(p), platform=("macos" if i < 2 else "linux") + "-arm64", sha256=sha(p))
             for i, p in enumerate(hosts)]
    require(data == dict(item["receipt"], linked=links), "atomic links differ")
    if s.crosscheck:
        s.atomics.append((item["bundle"], item["policy"], data, model))
    s.reproduce(app, False, item["policy"], data, hosts[2].name)
    return data


def together(s, projects, model):
    args = [token for item in projects for token in ("--pair", item["bundle"], item["policy"])]
    results = json.loads(s.run(s.verifier, *args, "--model", model, "--json", env={"PATH": "/no-tools"},
                               name="reuse atomic model"))
    shared = [r["shared_model_proofs"] for r in results]
    require(len(results) == len(projects) and shared[0] == 0 and 0 < shared[1] < min(r["proofs"] for r in results),
            "expected one replay of the shared atomic model")
    for result, project in zip(results, projects):
        receipt = project["receipt"]
        require(dict(result, shared_model_proofs=0, symbol=receipt["symbol"]) == receipt,
                "atomic model sharing changed claims")
    return shared


LAW_NAMES = {"atomicfifo": ("fifo_machine", "fifo_history", "fifo_order"),
             "atomicrefs": ("refs_machine", "refs_retired", "refs_last")}


def libraries(module):
    return module.with_suffix(".uses").read_text().splitlines()


def prover(s, uses):
    return [s.bin / "pel-prover", *(a for dep in uses for a in ("--use", dep))]


def laws(s, projects):
    folder = s.work / "laws"
    folder.mkdir()
    theory = (s.share / "prover/theories/lsehistory.thy").read_text()
    roots = []
    for item in projects:
        root = item["app"] / "build"
        roots.append(root)
        name = item["app"].name
        laws = (s.share / "hol/clients" / (name + ".thy")).read_text()
        stack = item["receipt"]["stack_bytes"]
        source = folder / (name + ".thy")
        uses = [*libraries(root / "atomicentry"), str(root / "atomicentry.lib")]
        source.with_suffix(".uses").write_text("\n".join(uses) + "\n")
        required = [a for law in LAW_NAMES[name] for a in ("--require", law)]
        command = [*prover(s, uses), "--save", source.with_suffix(".lib"), source, *required,
                   "--export", source.with_suffix(".holproof")]
        source.write_text(theory + "\n" + laws.replace("@STACK@", str(stack - 16)))
        s.run(*command, reject=LAW_NAMES[name][0] + ":", name="insufficient stack for " + name)
        require(not source.with_suffix(".holproof").exists(), "exported an invalid preservation theorem")
        source.write_text(theory + "\n" + laws.replace("@STACK@", str(stack)))
        s.run(*command, name="invariants of " + name)
    log = s.run(sys.executable, "-I", "-B", s.share / "hol/checkall.py", "--go", s.bin / "pel-check",
                "--py", "all", "--jobs", s.env["PEL_JOBS"], "--log", s.work / "crosscheck",
                *roots, folder, name="independent atomic replay")
    result = log.decode().strip().splitlines()[-1]
    check_replay("atomic histories", result, "all")
    return result


def assembly(s, projects):
    obj = s.work / "lse.o"
    s.run("cc", "-arch", "arm64", "-march=armv8.1-a+lse", "-c", s.share / "hol/clients/atomics.s", "-o", obj)
    dump = s.run("otool", "-t", obj).decode().splitlines()[2:]
    code = b"".join(int(x, 16).to_bytes(4, "little") for line in dump for x in line.split()[1:])
    require(len(code) == 92 and all(item["image"].read_bytes().startswith(code) for item in projects),
            "independent LSE assembly differs from proved bytes")
    return len(code)


def mutations():
    cas = 0xc8eafc09
    yield "plain-load", "3370122248", str(0xf9400008)
    for bit, label in [(22, "no-acquire"), (15, "no-release"), (16, "expected"), (0, "desired"),
                       (5, "address"), (30, "width")]:
        yield label, str(cas), str(cas ^ (1 << bit))
    yield "return-address", "Ldrx 30 24", "Ldrx 30 16"
    yield "stack", "Subsp 48", "Subsp 32"
    yield "branch", "Bne 18446744073709551536", "Bne 18446744073709551540"
    yield "callback", "Adr 9 60", "Adr 9 64"


def extension(app):
    paths = [Path(p) for p in libraries(app / "build/atomicentry") if Path(p).name == "lse.lib"]
    require(len(paths) == 1, "expected one LSE model")
    return paths[0].parent


def reject_instruction(s, app):
    source = extension(app) / "lse.thy"
    content = source.read_text()
    command = prover(s, libraries(source))
    rejected = []
    for label, old, new in mutations():
        want = {"plain-load": "lse_ldar_decode", "return-address": "lse_pop", "stack": "lse_enter",
                "branch": "lse_restart", "callback": "lse_enter"}.get(label, "lse_casal_decode")
        path = s.work / (label + ".thy")
        require(content.count(old) == 1, "invalid alteration " + label)
        path.write_text(content.replace(old, new))
        proof = path.with_suffix(".holproof")
        s.run(*command, "--save", path.with_suffix(".lib"), path, "--require", "lse_linked", "--export", proof,
              reject=want + ":", name="reject instruction " + label)
        require(not proof.exists(), "exported a proof for " + label)
        rejected.append(label)
    return rejected


def source_checks(s, app):
    config = (app / "pel.toml").read_text()
    source = (app / "main.pel").read_text()
    abi = "the atomic target needs compiled main"
    mode = "the atomic target requires exact"
    cases = {
        "slice": (source.replace("state: usize", "state: &mut [u8]"), "", abi),
        "missing": (source.replace("action: usize, ", ""), "", abi),
        "narrow": (source.replace("action: usize", "action: u8"), "", abi),
        "result": (source.replace("r: usize", "r: u8"), "", abi),
        "trust": (source.replace("pub fn main", "pub trust fn main"), "", abi),
        "partial": (source.replace("    ensures", "    requires state != 0\n    ensures"), "",
                    "atomic transition must accept all three"),
        "portable": (source, "x86_64 = true", "x86_64 = true requires"),
        "timing": (source, "constant_time = true", mode),
        "relaxed": (source, "exact = false", mode),
        "free": (source.replace("\n{\n", "\n    free r\n{\n"), "", mode),
        "counted": (source, "step_limit = [1000, 1]", "step_limit requires a single compiled main"),
    }
    for label, (body, extra, reason) in cases.items():
        bad = s.work / ("bad-" + label)
        bad.mkdir()
        (bad / "main.pel").write_text(body)
        (bad / "pel.toml").write_text(config + extra + "\n")
        build(s, bad, reject=reason)
        require(not (bad / "build/atomicentry.holproof").exists(), "invalid source produced a link proof")
    changed = s.work / "target-change"
    changed.mkdir()
    for name in ["main.pel", "approved.text", "approved.lock"]:
        (changed / name).write_bytes((app / name).read_bytes())
    (changed / "pel.toml").write_text(config.replace('"atomic"', '"function"'))
    build(s, changed, reject="main.target changed", env={"PEL_APPROVED": "1"})
    return [*cases, "target"]


def reject_delivery(s, projects, hosts, model):
    fifo, refs = projects
    app, bundle, policy, verify = (fifo[key] for key in ("app", "bundle", "policy", "verify"))
    checked = entry_checks(s, app, bundle, policy, model, atomic=True)
    image = fifo["image"].read_bytes()
    out = s.work / "rejected.o"
    bound = fifo["receipt"]["stack_bytes"]
    alternate = s.work / "wrong-stack.policy"
    alternate.write_text(policy.read_text().replace(f'"stack_bytes": {bound}', f'"stack_bytes": {bound - 16}'))
    checks = [
        ("symbol", [*verify[:-1], "missing", "--linked", hosts[0]], "missing or ambiguous linked symbol"),
        ("wrong-policy", [*verify[:3], refs["policy"], *verify[4:]], "contract differs from policy"),
        ("wrong-stack", [*verify[:3], alternate, *verify[4:]], "stack requirement differs from policy"),
        ("no-model", [*verify[:4], *verify[-2:]], "needs --model FILE"),
        ("name", [*verify[:-1], "../invalid"], "expected --symbol NAME"),
        ("no-symbol", verify[:-2], "expected --symbol NAME"),
        ("both", [*verify, "--mach-object", out], "choose either --object or --mach-object"),
    ]
    for platform, host in zip(("macos", "linux"), hosts[::2]):
        data = host.read_bytes()
        require(data.count(image) == 1, "expected one called atomic update")
        pos = data.index(image) + 73
        path = s.work / ("altered-" + platform)
        path.write_bytes(data[:pos] + bytes([data[pos] ^ 128]) + data[pos + 1:])
        checks.append((platform, [*verify, "--linked", path], "linked bytes differ"))
    for label, flags, reason in checks:
        result = json.loads(s.run(*flags, "--object", out, "--json", env={"PATH": "/no-tools"},
                                  reject=reason, name="reject atomic " + label))
        require(not result["verified"] and not out.exists(), "invalid atomic object produced at " + label)
        checked.append(label)
    s.run(*verify[:-2], "--elf", hosts[0], reject="atomic functions do not contain an ELF")
    checked.append("elf")
    raw = s.work / "atomic.raw"
    s.run(*verify[:-2], "--extract", raw)
    require(raw.read_bytes() == image and raw.stat().st_mode & 0o111 == 0, "invalid atomic extraction")
    source = app / "main.pel"
    original = source.read_text()
    try:
        source.write_text(original + "\n")
        s.run(s.pel, "pack", app, "-o", out, reject="stale build receipt")
        require(not out.exists(), "stale atomic package was accepted")
        checked.append("stale")
    finally:
        source.write_text(original)
    return checked


def cache_checks(s, reference):
    app = s.work / "atomicfifo"
    directory = extension(app)
    cache = (s.work / "atomic-measurements/cache").resolve()
    require(directory.parent == cache and cache.is_relative_to(s.work.resolve()), "expected an isolated test cache")
    env = {"PEL_CACHE": str(cache), "PEL_NO_SEARCH": "1"}
    artifacts = {p.name: sha(p) for p in (app / "build").glob("*.holproof")}
    repaired = []
    for name in ("lse.lib", "lse.holproof", "lse.uses", "lse.thy", ".extension.seal", "atomic.bin"):
        root = app / "build" if name == "atomic.bin" else directory
        path = root / name
        original = path.read_bytes()
        offset = 0 if name == ".extension.seal" else len(original) // 2
        path.write_bytes(original[:offset] + bytes([original[offset] ^ 1]) + original[offset + 1:])
        if name in ("lse.lib", "lse.holproof"):
            build(s, app, env=env, reject="PEL_NO_SEARCH")
            require(not (app / "build/report.json").exists(), "corrupt cache produced a receipt")
            build(s, app, env={"PEL_CACHE": str(cache)})
        else:
            build(s, app, env=env)
        require(path.read_bytes() == original and sha(app / "build" / app.name) == reference
                and {p.name: sha(p) for p in (app / "build").glob("*.holproof")} == artifacts,
                "failed to restore " + name)
        repaired.append(name)
    build(s, app, env=env)
    return repaired


def atomics(s):
    model = s.work / "machine"
    projects = [prepare(s, name, model) for name in NAMES]
    source = source_checks(s, projects[1]["app"])
    prefix = assembly(s, projects)
    instructions = reject_instruction(s, projects[0]["app"])
    hosts = clients(s, projects)
    links = [linked(s, project, hosts, model) for project in projects]
    shared = together(s, projects, model)
    rejected = reject_delivery(s, projects, hosts, model)
    changes = sum(translations(s, item["app"]) for item in projects)
    independent = laws(s, projects)
    measured = atomic_loop(s)
    repaired = cache_checks(s, links[0]["function_sha256"])
    return dict(links=links, shared=shared, translations=changes, independent=independent, laws=LAW_NAMES,
                source=source, rejected=rejected, instructions=instructions, wrapper_bytes=prefix,
                messages=65536, leases=32768, generations=8, repaired=repaired, histories=histories(), development=measured)


def word_update(kind, old, action, argument):
    if kind == "fifo":
        if action == 0:
            return old & 255 if old > 255 else 0
        if action == 1 and old < 256 and 0 < argument < 256:
            return (old << 8) | argument
    elif old >> 16 == argument and old & 65535:
        if action == 0:
            return old - 1
        if action == 1 and old & 65535 != 65535:
            return old + 1
    return old


def serial_step(kind, state, action, argument):
    if kind == "fifo":
        queue = list(state.to_bytes(2, "big").lstrip(b"\x00"))
        if action == 0 and queue:
            queue.pop(0)
        elif action == 1 and argument in range(1, 256) and len(queue) < 2:
            queue.append(argument)
        return int.from_bytes(queue, "big")
    tag, count = divmod(state, 65536)
    if argument == tag and count > 0:
        count = min(65535, count + {0: -1, 1: 1}.get(action, 0))
    return tag * 65536 + count


def valid_history(kind, state, programs, events):
    cursor = [0] * len(programs)
    seen = [None] * len(programs)
    for thread, action, arg, read, written, result in events:
        step = cursor[thread]
        if step >= len(programs[thread]) or programs[thread][step] != (action, arg) or read != state:
            return False
        if seen[thread] is None:
            if written is not None or result is not None:
                return False
            seen[thread] = read
            continue
        expected = seen[thread]
        seen[thread] = None
        if expected != state:
            if written != state or result is not None:
                return False
            continue
        if result != expected or written != serial_step(kind, state, action, arg):
            return False
        state = written
        cursor[thread] += 1
    return cursor == list(map(len, programs))


def explore(kind, initial, *programs):
    events = []
    cursor = [0] * len(programs)
    pending = [None] * len(programs)
    counts = dict(schedules=0, retries=0, aba=0, max_retries=0)
    outcomes = set()

    def visit(state, failures, aba):
        complete = True
        for thread, program in enumerate(programs):
            if cursor[thread] == len(program):
                continue
            complete = False
            action, arg = program[cursor[thread]]
            old = pending[thread]
            if old is None:
                pending[thread] = (state, len(events))
                events.append((thread, action, arg, state, None, None))
                visit(state, failures, aba)
            else:
                expected, index = old
                pending[thread] = None
                success = expected == state
                value = word_update(kind, expected, action, arg) if success else state
                bounced = success and any(e[4] not in (None, state) for e in events[index + 1:])
                events.append((thread, action, arg, state, value, expected if success else None))
                cursor[thread] += success
                visit(value, failures + (not success), aba or bounced)
                cursor[thread] -= success
            pending[thread] = old
            events.pop()
        if complete:
            require(valid_history(kind, initial, programs, events), "invalid history " + repr(events))
            outcomes.add(state)
            counts["schedules"] += 1
            counts["retries"] += failures
            counts["aba"] += int(aba)
            counts["max_retries"] = max(counts["max_retries"], failures)

    visit(initial, 0, False)
    return dict(counts, outcomes=sorted(outcomes))


def histories():
    start = 7 * 65536
    cases = {
        "queue": explore("fifo", 0, [(1, 1), (1, 2)], [(0, 0)] * 2),
        "replacement": explore("fifo", 0, [(1, 4), (0, 0)], [(1, 7), (0, 0)]),
        "retirement": explore("refs", start + 1, [(0, 7)], [(1, 7), (0, 7)], [(1, 6)]),
        "saturation": explore("refs", start + 65534, [(1, 7), (1, 7)], [(1, 7), (0, 7)]),
    }
    require(cases["retirement"]["outcomes"] == [start] and all(c["retries"] > 0 for c in cases.values())
            and cases["replacement"]["aba"] > 0, "expected retry, ABA and retirement coverage")
    rejected = []

    def refuse(label, kind, initial, programs, events):
        require(not valid_history(kind, initial, programs, events), "accepted " + label)
        rejected.append(label)

    queue = [[(1, 1)], [(1, 2)]]
    interleaved = [(0, 1, 1, 0, None, None), (1, 1, 2, 0, None, None), (0, 1, 1, 0, 1, 0)]
    retry = [(1, 1, 2, 1, 1, None), (1, 1, 2, 1, None, None), (1, 1, 2, 1, 258, 1)]
    require(valid_history("fifo", 0, queue, interleaved + retry), "valid retry rejected")
    refuse("stale-success", "fifo", 0, queue, interleaved + [(1, 1, 2, 1, 2, 0)])
    refuse("failure-write", "fifo", 0, queue, interleaved + [(1, 1, 2, 1, 2, None)] + retry[1:])
    refuse("lost-retry", "fifo", 0, queue, interleaved + retry[:1])
    refuse("inverted", "fifo", 0, queue, interleaved + retry[:-1] + [(1, 1, 2, 1, 513, 1)])
    refuse("wrong-return", "fifo", 0, queue, interleaved + retry[:-1] + [(1, 1, 2, 1, 258, 258)])
    refuse("unobserved", "fifo", 0, queue, interleaved[1:] + retry)
    refuse("program-order", "fifo", 0, [[(1, 1), (0, 0)]],
           [(0, 0, 0, 0, None, None), (0, 0, 0, 0, 0, 0), (0, 1, 1, 0, None, None), (0, 1, 1, 0, 1, 0)])
    for name, value, tag in (("wrong-generation", start + 1, 6), ("resurrect", start, 7),
                             ("overflow", start + 65535, 7)):
        refuse(name, "refs", value, [[(1, tag)]],
               [(0, 1, tag, value, None, None), (0, 1, tag, value, value + 1, value)])
    return dict(cases=cases, rejected=rejected)
