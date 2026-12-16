import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import sys

ROOT = Path(__file__).resolve().parents[1]
bench = runpy.run_path(str(ROOT / "hol/devloop.py"))
require, sha, fixture = (bench[name] for name in ("require", "sha", "fixture"))
PY = (sys.executable, "-I", "-B")


def flip(path):
    stat = path.stat()
    data = bytearray(path.read_bytes())
    data[len(data) // 2] ^= 1
    path.write_bytes(data)
    os.utime(path, ns=(stat.st_atime_ns, stat.st_mtime_ns))
    current = path.stat()
    require((stat.st_size, stat.st_mtime_ns) == (current.st_size, current.st_mtime_ns), f"timestamps changed at {path}")


def location(project, cache):
    build = project / "build"
    for uses in build.glob("*.uses"):
        for path in uses.read_text().splitlines():
            p = Path(path)
            require((p.parent == build or cache in p.parents) and p.is_file() and p.with_suffix(".holproof").is_file(),
                    f"wrong dependency {p} in {uses}")
    for link in build.glob("*.link.json"):
        data = json.loads(link.read_text())
        require(Path(data["file"]).parent == project
                and all(Path(r["source"]["file"]).parent == project for r in data["labels"]),
                f"stale source location in {link}")


def check(trial, result):
    work = trial.work
    cache = work / "cache"
    pel = trial.tools / "pel"

    def index(name):
        return fixture(work / name, "searchlib/head_sum", ("get.pel", "get.peli", "first.pel"))

    def miss(name, project, reason="PEL_NO_SEARCH", **settings):
        log = work / f"{name}.tsv"
        trial.run(name, pel, "build", project, PEL_NO_SEARCH="1", reject=reason, PEL_PROFILE=str(log), **settings)
        if log.exists():
            require(not any(row.startswith("prover\t") for row in log.read_text().splitlines()),
                    f"{name} used the prover to diagnose a cache miss")
        require(not any((project / "build" / f).exists() for f in ("report.json", "report.txt", "report.sha256")),
                f"{name} left a successful receipt")

    def cached(name, project, original):
        current = trial.build(name, project, PEL_NO_SEARCH="1")
        row = trial.rows[name]
        require(current == original and row["prover_processes"] == 0 and row["bodies"]["rate"] == 1
                and row["auxiliary"]["rate"] == 1, f"{name} did not recover exact proofs without search")
        location(project, cache)

    trial.env["PEL_PREVIEW"] = "compare"
    project = index("original")
    miss("empty_model", project)
    with ThreadPoolExecutor(max_workers=2) as pool:
        first = pool.submit(trial.build, "seed", project, PEL_JOBS="1", PEL_CHECK_READS="1")
        second = pool.submit(trial.build, "model_race", index("model race"), PEL_JOBS="1", PEL_CHECK_READS="1")
        original = first.result()
        require(second.result() == original, "concurrent model creation produced different proofs")
    log = "".join((work / f"{step}.log").read_text() for step in ("seed", "model_race"))
    require(log.count("proving the base logic") == 1 and log.count("proving the x86-64 machine model") == 1,
            "concurrent requests did not share the model construction")
    result["model_writers"] = 2
    def used_library(unit, library):
        graph = project / "build" / f"{unit}.uses"
        matches = [p for p in map(Path, graph.read_text().splitlines()) if p.name == library + ".lib"]
        require(len(matches) == 1 and cache in matches[0].parents and matches[0].is_file(),
                f"expected one active {library} dependency in {graph}")
        return matches[0]

    model = used_library("main_body", "arm").parent
    extension = used_library("xprogram", "x86").parent
    rebind(trial, result, model / "base.lib")
    image_reads(trial, result, model / "base.lib")
    clone = index("another location")
    cached("moved", clone, original)
    trial.env.pop("PEL_PREVIEW")
    cached("native", index("native"), original)
    trial.env["PEL_PREVIEW"] = "compare"
    def proposals(tag):
        rows = (work / (tag + ".tsv")).read_text().splitlines()
        return {p[1]: (p[2], int(p[3])) for r in rows if (p := r.split("\t"))[0] == "proposal"}
    native, matched = proposals("native"), proposals("moved")
    require(native and all(k == "native" and n > 0 for k, n in native.values())
            and matched == {f: ("matched", n) for f, (_, n) in native.items()}, "instruction proposals differ")
    result["instruction_proposals"] = {f: n for f, (_, n) in native.items()}
    miss("unique", clone, PEL_UNIQUE="1")
    miss("obligations", clone, PEL_LOGIC=str(work / "source.tsv"))
    result["diagnostics"] = ["PEL_ADMIT", "PEL_SKIP_FAILED", "PEL_GIVEN", "PEL_GIVEN_CHECK",
                             "PEL_GOALS", "PEL_LABEL_GIVEN"]
    for option in result["diagnostics"]:
        miss("isolate_" + option, clone, **{option: "1"})
    miss("fresh_forced", clone, PEL_FRESH="1")
    result["proof_options"] = {"PEL_COMPUTE": "0", "PEL_COUNT": "41", "PEL_ARITH_MEMO": "75", "PEL_MEMO_MB": "256"}
    for option, value in result["proof_options"].items():
        miss(option[4:].lower() + "_changed", clone, **{option: value})
    miss("include_tactics", clone, PEL_KEY_PROOFS="1")
    cached("normal", clone, original)
    build = clone / "build"
    links = {p: (p.stat().st_mtime_ns, sha(p)) for p in build.glob("*.link.json")}
    require(len(links) == 5, "missing source links")
    inputs = {build / (name + ".thy") for name in ("main_face", "main_shape", "main_draft", "main_code",
                                                  "main_body", "program", "xprogram")}
    generated = {p: (p.stat().st_mtime_ns, sha(p)) for p in inputs}
    cached("same_labels", clone, original)
    require(all(before == (p.stat().st_mtime_ns, sha(p)) for p, before in links.items()),
            "unchanged label metadata was rewritten")
    require(all(before == (p.stat().st_mtime_ns, sha(p)) for p, before in generated.items()),
            "unchanged generated theory was rewritten")
    for p in inputs:
        flip(p)
    cached("repair_generated", clone, original)
    require(all(sha(p) == before[1] for p, before in generated.items()),
            "stale generated theories survived a build")
    result["generated"] = sorted(p.name for p in inputs)
    require(trial.build("new_id", clone, PEL_BUILD_ID="another-build", PEL_NO_SEARCH="1") == original,
            "a different build ID changed a proof")
    require(all(json.loads(p.read_text())["build_id"] == "another-build" for p in links),
            "missing the current build ID")
    cached("clear_id", clone, original)
    require(all(before[1] == sha(p) for p, before in links.items()), "old build ID survived restoration")
    goal = sorted((build / "main_body.goals").glob("*.script"))[0]
    trial.run("goal", pel, "goal", clone, "main", goal.stem)
    require((clone / f"main.{goal.stem}.goal.thy").read_bytes().endswith(
        goal.with_suffix(".thy").read_bytes() + goal.read_bytes() + b"qed\n"), "cannot extract a restored goal")

    damaged = ["lead_body.lib", "lead_body.holproof", "lead_code.out", "main_body.labels.tsv",
               "program.bin", "xprogram.bin", "main_facts.holproof", "main_facts.memo",
               "get__pel_u8_body.seal", "main_body.key", "main.link.json", "lead.link.seal",
               str(goal.with_suffix(".thy").relative_to(build))]
    result["local"] = damaged
    for i, file in enumerate(damaged):
        target = build / file
        wanted = sha(target)
        flip(target)
        cached(f"local_{i}", clone, original)
        if target.suffix != ".seal":
            require(sha(target) == wanted, f"{file} was not repaired")

    (build / "lead_body.holproof").unlink()
    cached("missing_local", clone, original)
    goals = build / "main_body.goals"
    moved = work / "detached"
    goals.rename(moved)
    snapshot = {p.name: sha(p) for p in moved.iterdir()}
    goals.symlink_to(moved, target_is_directory=True)
    cached("goal_link", clone, original)
    require(not goals.is_symlink() and {p.name: sha(p) for p in moved.iterdir()} == snapshot,
            "a restored goal escaped into the previous directory")
    miss("disabled", index("disabled"), PEL_PROOF_CACHE_MB="0")
    forced = index("fresh")
    for name in ("fresh", "fresh_repeat"):
        fresh = trial.build(name, forced, PEL_FRESH="1")
        require(fresh == original and trial.rows[name]["proofs"]["hits"] == trial.rows[name]["auxiliary"]["hits"] == 0,
                "forced search reused an old proof or produced a different result")
        require(trial.rows[name]["labels_searched"] > 0 and trial.rows[name]["labels_replayed"] == 0
                and any(p.stat().st_size for p in (forced / "build").glob("*.cert")),
                "forced search replayed previous tactics or failed to produce tactic records")

    def shared(stem):
        key = (build / f"{stem}.key").read_text()
        return cache / "proofs-v1" / key[0] / key

    bad = shared("lead_body")
    intact = bad / "lead_body.holproof"
    require(not os.path.samefile(intact, build / intact.name), "the project can modify the shared copy")
    flip(intact)
    broken = index("damaged entry")
    miss("bad_shared", broken)
    repaired = trial.build("repair", broken)
    require(repaired == original and trial.rows["repair"]["bodies"]["searched"] == ["lead"],
            "corrupt shared body did not cause a selective rebuild")
    cached("after_repair", index("repaired"), original)

    swapped = shared("lead_code")
    other = shared("main_code")
    for path in (swapped, other):
        require(path.is_dir(), f"missing cache entry {path}")
    shutil.rmtree(swapped)
    shutil.copytree(other, swapped)
    miss("wrong_entry", index("wrong entry"))
    pending = swapped.parent / ".pending"
    pending.mkdir(exist_ok=True)
    (pending / "unfinished").write_bytes(b"x")
    require(trial.build("replace_entry", index("replace")) == original, "did not replace a mismatched entry")
    require(not pending.exists(), "interrupted cache write survived replacement")
    damaged_shard = swapped.parent
    ledger = damaged_shard / ".bytes"
    flip(ledger)
    flip(swapped / "lead_code.seal")
    miss("bad_manifest", index("bad manifest"))
    require(trial.build("repair_manifest", index("new manifest")) == original, "failed to repair a cache manifest")
    result["shared"] = ["modified trace", "wrong entry", "interrupted write", "damaged manifest", "corrupt ledger"]
    check_quota(cache / "proofs-v1", 4096)

    require(not (model / "reflect.lib").is_file(), "reflection was built for a project that did not request it")
    for i, artifact in enumerate([model / "arm.holproof", extension / "x86.lib"]):
        wanted = sha(artifact)
        flip(artifact)
        miss(f"model_miss_{i}", project)
        fixed = trial.build(f"model_repair_{i}", project)
        require(sha(artifact) == wanted and fixed == original, f"failed to repair {artifact}")
        row = trial.rows[f"model_repair_{i}"]
        require(row["proofs"]["searched"] == [artifact.stem], f"unrelated search after repairing {artifact}")
    result["models"] = ["arm.holproof", "x86.lib"]
    relocated = work / "moved cache"
    cache.rename(relocated)
    try:
        moved_project = index("moved cache user")
        require(trial.build("cache_moved", moved_project, PEL_NO_SEARCH="1", PEL_CACHE=str(relocated)) == original,
                "relocating the cache changed the proofs")
        location(moved_project, relocated)
        for uses in relocated.glob("*-*/*.uses"):
            for dep in uses.read_text().splitlines():
                require(relocated in Path(dep).parents and Path(dep).is_file(), f"stale {dep} in {uses}")
        trial.replay("moved_replay", moved_project)
    finally:
        relocated.rename(cache)
    cached("cache_back", project, original)

    linked = index("link groups")
    packed = trial.build("split", linked, PEL_LINK_GROUP="1")
    groups = {n for n in packed["proof_sha256"] if n.startswith("program_pack")}
    require(len(groups) == trial.rows["split"]["bodies"]["count"] and packed["code"] == original["code"]
            and trial.rows["split"]["bodies"]["rate"] == 1, "partitioning changed the code or repeated a body proof")
    trial.run("split_roundtrip", *PY, ROOT / "hol/roundtrip.py", linked, linked / "build")
    binding = ("--image", linked / "build/program.holproof", "program_machine", linked / "build/program.bin")
    trial.replay("split_replay", linked, binding)
    regrouped = trial.build("regroup", linked, PEL_LINK_GROUP="2")
    require(regrouped["code"] == original["code"], "regrouping changed the code")
    require(0 < len(list((linked / "build").glob("program_pack*.holproof"))) < len(groups),
            "obsolete groups were left behind")
    main = linked / "main.pel"
    entry = main.read_text()
    binary = linked / "build/program.bin"
    before = binary.stat().st_size
    main.write_text(bench["replaced"](entry, "return x + y;", "return x % 256 + y;"))
    miss("shift_pending", linked, PEL_LINK_GROUP="2")
    shifted = trial.build("shift", linked, PEL_LINK_GROUP="2")
    delta = binary.stat().st_size - before
    packed_names = sorted(k for k in regrouped["proof_sha256"] if k.startswith("program_pack"))
    changed = [k for k in packed_names if regrouped["proof_sha256"][k] != shifted["proof_sha256"][k]]
    stable = [k for k in packed_names if k not in changed]
    searched = trial.rows["shift"]["proofs"]["searched"]
    require(delta != 0 and changed == ["program_pack0"] and stable
            and all(k not in searched for k in stable) and "program_pack0" in searched
            and trial.rows["shift"]["bodies"]["searched"] == ["main"]
            and all(shifted["code"][k] != v for k, v in original["code"].items()),
            "an entry size change should move and reuse all later link groups")
    trial.replay("shift_replay", linked, binding)
    main.write_text(entry)
    require(trial.build("unshift", linked, PEL_LINK_GROUP="2", PEL_NO_SEARCH="1") == regrouped
            and trial.rows["unshift"]["prover_processes"] == 0, "could not restore the original placement")
    result["relocated_groups"] = dict(delta=delta, changed=changed, stable=stable)
    require(trial.build("unsplit", linked, PEL_LINK_GROUP="0", PEL_NO_SEARCH="1") == original,
            "changing back to a single proof did not recover the original outputs")
    require(not list((linked / "build").glob("program_pack*.lib"))
            and not (linked / "build/program_support.lib").exists(), "dangling link libraries")
    require(trial.build("resplit", linked, PEL_LINK_GROUP="1", PEL_NO_SEARCH="1") == packed
            and trial.rows["resplit"]["prover_processes"] == 0, "link groups were not reusable")
    result["link_groups"] = sorted(groups)

    provided = index("supplied")
    cached("before_given", provided, original)
    label = next((provided / "build/lead_body.goals").glob("*.call*.script"))
    trial.run("provided_goal", pel, "goal", provided, "lead", label.stem)
    proof = provided / "lead.proof"
    proof.write_bytes(label.read_bytes())
    labels = provided / "lead.labels"
    labels.write_text(f'{label.stem} = "lead.proof"\n')
    miss("given_new", provided)
    given = trial.build("given", provided)
    require(given["code"] == original["code"] and trial.rows["given"]["bodies"]["searched"] == ["lead"],
            "supplying a proof did not invalidate just the affected body")
    require(trial.build("given_again", provided, PEL_NO_SEARCH="1") == given, "could not keep a supplied proof")
    proof.write_text("bad_tactic\n")
    miss("given_changed", provided)
    trial.build("given_bad", provided, reject=f"the proof of label {label.stem} of lead does not pass",
                PEL_FAST="1", PEL_NO_DIAGNOSE="1")
    require("lead.proof line 1: bad_tactic" in (work / "given_bad.log").read_text(),
            "the bad supplied tactic was not located")
    labels.unlink()
    cached("given_removed", provided, original)
    result["supplied"] = label.stem

    race = [index(f"writer{i}") for i in range(3)]
    for target in race:
        source = target / "lead.pel"
        source.write_text(bench["replaced"](source.read_text(), "return v;", "return v % 256;"))

    def build_parallel(p):
        return trial.build(p.name, p, PEL_JOBS="1")

    with ThreadPoolExecutor(max_workers=len(race)) as pool:
        outputs = list(pool.map(build_parallel, race))
    require(all(x == outputs[0] for x in outputs) and outputs[0]["code"] != original["code"],
            "concurrent writers produced different results")
    other = index("reader")
    (other / "lead.pel").write_bytes((race[0] / "lead.pel").read_bytes())
    cached("reader", other, outputs[0])
    result["writers"] = len(race)
    trial.replay("replay", other)

    invalid = index("invalid")
    source = invalid / "lead.pel"
    source.write_text(bench["replaced"](source.read_text(), "return v;", "return 0;"))
    trial.build("reject", invalid, reject="postcondition does not follow", PEL_FAST="1", PEL_NO_DIAGNOSE="1")
    miss("no_failure_entry", index_copy(invalid, work / "rejected again"))
    (invalid / "lead.pel").write_bytes((project / "lead.pel").read_bytes())
    cached("recover", invalid, original)

    def part(name, end):
        path = work / name
        path.mkdir()
        (path / "pel.toml").write_text((project / "pel.toml").read_text())
        (path / "main.pel").write_text(
            "pub fn main(s: &[u8]) -> (r: usize)\n    requires s.len() >= 8\n    ensures r == s[4]\n{\n"
            f"    let p = &s[2..{end}];\n    let x = p[2];\n    return x as usize;\n}}\n")
        return path

    before = part("wide", 5)
    after = part("narrow", 4)
    trial.build("wide", before)
    trial.run("narrow", pel, "build", after, PEL_NO_DIAGNOSE="1", PEL_FAST="1", reject="bounds of p")
    require(not (after / "build/report.json").exists(), "used a proof with a different source obligation")
    result["obligations"] = ["invalid body", "narrow borrow"]
    trial.replay("restored_replay", clone)
    reflection(trial, result)
    proofs = cache / "proofs-v1"
    result["unbounded"] = check_quota(proofs, 4096)
    result["quota_mib"] = 2
    settings = dict(PEL_PROOF_CACHE_MB=str(result["quota_mib"]))
    require(trial.build("no_sharing", clone, PEL_PROOF_CACHE_MB="0", PEL_NO_SEARCH="1") == original
            and check_quota(proofs, 4096) == result["unbounded"], "disabling sharing changed existing entries")
    require(trial.build("lower_quota", clone, PEL_NO_SEARCH="1", **settings) == original
            and not trial.rows["lower_quota"]["prover_processes"], "lowering the quota required new proofs")
    result["trimmed"] = check_quota(proofs, result["quota_mib"])
    require(result["trimmed"]["bytes"] < result["unbounded"]["bytes"], "unchanged build did not trim existing entries")
    proofs.rename(work / "trimmed proofs")
    require(trial.build("small_cache", index("small capacity"), **settings) == original, "capacity changed a proof")
    result["bounded"] = check_quota(proofs, result["quota_mib"])
    require(0 < result["bounded"]["entries"] < trial.rows["small_cache"]["proofs"]["count"],
            "small cache did not exercise eviction")
    miss("capacity_miss", index("evicted"), **settings)
    require(trial.build("small_cache_again", index("refilled"), **settings) == original, "recovery changed a proof")
    check_quota(proofs, result["quota_mib"])


def image_reads(trial, result, base):
    root = trial.work / "image reads"
    root.mkdir()
    prover = trial.tools / "pel-prover"
    types = "datatype bytes = End | Byte num bytes;\n"
    equations = r"""primrec join:
  (!y. join End y = y) /\
  (!b x y. join (Byte b x) y = Byte b (join x y));
"""
    chunks = "define chunk = Byte 7 (Byte 0 End);\ndefine tail = Byte 255 End;\n"

    def library(name, text, dependency=None, extract=False):
        path = root / (name + ".thy")
        path.write_text(text)
        lib, trace = path.with_suffix(".lib"), path.with_suffix(".holproof")
        uses = ("--use", dependency) if dependency else ()
        emit = ("--bytes", "image", path.with_suffix(".bin")) if extract else ()
        claims = ("image_fact",) if dependency else ()
        trial.run("image_" + name, prover, "--use", base, *uses, "--save", lib, path, *emit, "--export", trace,
                  *claims, PEL_CHECK_READS="1")
        return lib

    def replay(name, provider, body, expected=None, reject=None):
        script = "define image = " + body + ";\ntheorem image_fact: image = image\nproof simp qed\n"
        lib = library(name, script, provider, expected is not None)
        files = [p.with_suffix(".holproof") for p in (base, provider, lib)]
        if expected is not None:
            require(lib.with_suffix(".bin").read_bytes() == expected, "prover extracted the wrong bytes")
        for kernel, command in (("go", (trial.tools / "pel-check",)), ("py", (*PY, trial.checkers / "check.py"))):
            binary = root / f"{name}-{kernel}.bin"
            trial.run(f"image_{name}_{kernel}", *command, *files, "image", binary, reject=reject)
            if reject:
                require(not binary.exists(), f"{kernel} wrote bytes without a checked concatenation")
            else:
                require(binary.read_bytes() == expected, f"{kernel} extracted the wrong bytes")
        return lib

    original = library("chunks", types + equations + chunks)
    revised = library("revised", types + equations + chunks.replace("Byte 7 ", "Byte 8 "))
    other = library("other", types + equations + chunks + "define untouched = T;\n")
    fake = library("wrong", types + "define join (x:bytes) (y:bytes) = x;\n" + chunks)
    expression = "Byte 1 (join (join (join chunk End) tail) (join chunk End))"
    joined = replay("joined", original, expression, bytes([1, 7, 0, 255, 7, 0]))
    require(all("read d " + n + " " in joined.read_text() for n in ("chunk", "tail")),
            "byte extraction did not record all definitions")
    trial.run("image_still", prover, "--use", base, "--use", other, "--still", joined)
    previous = sha(joined)
    trial.run("image_changed", prover, "--use", base, "--use", revised, "--still", joined,
              reject="the definition of chunk changed")
    require(sha(joined) == previous, "failed image rebind modified the saved library")
    different = replay("different", revised, expression, bytes([1, 8, 0, 255, 8, 0]))
    replay("wrong_join", fake, expression, reject="missing checked byte concatenation equations")
    replay("large_byte", original, "join chunk (Byte 256 End)", reject="expected a byte")
    replay("nested", original, "join (join (join (join chunk End) tail) End) tail",
           reject="expected a list of blocks of byte fragments")
    graph = root / "images.list"
    b, p, c = [str(x.with_suffix(".holproof")) for x in (base, original, joined)]
    graph.write_text("".join(json.dumps(v) + "\n" for v in ([b], [p, b], [c, b, p])))
    for kernel, command in (("go", (trial.tools / "pel-check",)), ("py", (*PY, trial.checkers / "check.py"))):
        args = (*command, "--graph", graph, "--image", c, "image")
        good = trial.run("bound_" + kernel, *args, joined.with_suffix(".bin"))
        require(f"image image 6 {sha(joined.with_suffix('.bin'))}\n" in good, "missing image receipt")
        trial.run("stale_" + kernel, *args, root / "different.bin", reject="image differs from")
        trial.run("foreign_" + kernel, *command, "--graph", graph, "--image", c, "chunk",
                  joined.with_suffix(".bin"), reject="chunk is not defined in")
    multi = root / "bundle.list"
    r, d = [str(x.with_suffix(".holproof")) for x in (revised, different)]
    multi.write_text("".join(json.dumps(row) + "\n" for row in ([b], [p, b], [c, b, p], [r, b], [d, b, r])))
    binary, latest = joined.with_suffix(".bin"), different.with_suffix(".bin")
    for kernel, command in (("go", (trial.tools / "pel-check",)), ("py", (*PY, trial.checkers / "check.py"))):
        args = (*command, "--graph", multi, "--image", d, "image", latest)
        pair = (*args, "--image", c, "image")
        text = trial.run("images_" + kernel, *pair, binary)
        got = [s for s in text.splitlines() if s.startswith("image ")]
        require(got == [f"image image 6 {sha(binary)} binding 1", f"image image 6 {sha(latest)} binding 0"],
                "coincident names did not bind to separate definitions")
        trial.run("images_stale_" + kernel, *pair, latest, reject="image differs from")
        trial.run("images_repeated_" + kernel, *args, "--image", d, "image", latest,
                  reject="duplicate image binding")
        trial.run("images_foreign_" + kernel, *args, "--image", c, "chunk", binary,
                  reject="chunk is not defined in")
        trial.run("images_unlisted_" + kernel, *args, "--image", "missing.holproof", "image", binary,
                  reject="the image proof is not listed")
    result["image_reads"] = dict(changed=["chunk"], stable=["tail"], rejected=["wrong_join", "large_byte", "nested"])


def rebind(trial, result, base):
    root = trial.work / "library reads"
    root.mkdir()
    prover = trial.tools / "pel-prover"

    def prove(name, script, dependency=None):
        path = root / (name + ".thy")
        path.write_text(script)
        lib, trace = path.with_suffix(".lib"), path.with_suffix(".holproof")
        uses = ("--use", dependency) if dependency else ()
        trial.run("provider_" + name, prover, "--use", base, *uses, "--save", lib, path, "--export", trace,
                  PEL_CHECK_READS="1")
        return lib

    first = prove("first", "define outside = T;\n")
    second = prove("unrelated", "define outside = T;\ndefine unrelated = F;\n")
    replacement = prove("replacement", "define outside = F;\n")
    removed = prove("removed", "define another = T;\n")
    changed = prove("changed", "define outside (a:bool) = a;\n")
    duplicate = prove("duplicate", "define outside = T;\ndefine inside = F;\n")
    consumer = prove("consumer", "define inside = outside;\n", first)
    concrete = prove("concrete", "theorem expanded: outside\nproof unfold [outside_def]; simp qed\n", first)
    witness = ("define PELPresent (x:bool) = x;\ntheorem good_witness: PELPresent T\n"
               "proof unfold [PELPresent_def]; simp qed\n"
               "typedef exposed wrap_exposed unwrap_exposed good_witness;\n")
    original = prove("type", witness)
    revised = prove("revised", witness.replace("wrap_exposed", "lift_exposed"))
    typed = prove("typed", "define same (x:exposed) = x;\n", original)
    require("read c outside " in consumer.read_text() and "read t exposed " in typed.read_text()
            and "read f outside_def " in concrete.read_text(),
            "missing direct constant or type dependency")

    def bind(name, client, provider, message=None, legacy=False):
        output = root / (name + ".lib")
        text = client.read_text()
        if legacy:
            text = text.replace("reads v3 1\n", "reads v2 1\n").replace("read c outside ", "read d outside ")
            require("reads v2 1\n" in text, "the legacy probe does not exercise the previous format")
        output.write_text(text)
        trial.run(name, prover, "--use", base, "--use", provider, "--still", output, reject=message)
        if message:
            require(output.read_text() == text, f"rejected rebinding changed {client.name}")
        else:
            require(output.read_text() != text and output.read_text().split("reads v3 ", 1)[1] ==
                    text.split("reads v3 ", 1)[1], "rebinding should change only import identities")

    bind("compatible", consumer, second)
    bind("compatible_declaration", consumer, replacement)
    bind("changed_definition", concrete, replacement, "the fact outside_def changed")
    bind("missing_declaration", consumer, removed, "the declaration of outside is not there")
    bind("changed_declaration", consumer, changed, "the declaration of outside changed")
    bind("name_collision", consumer, duplicate, "is declared in two libraries")
    bind("changed_type", typed, revised, "the type exposed changed")
    bind("missing_type", typed, removed, "the type exposed is not there")
    bind("legacy_summary", consumer, second, "no record of what it reads", True)
    for provider in (second, replacement, removed, changed):
        graph = root / (provider.stem + ".list")
        b, p, c = [str(x.with_suffix(".holproof")) for x in (base, provider, consumer)]
        graph.write_text("".join(json.dumps(v) + "\n" for v in ([b], [p, b], [c, b, p])))
        text = trial.run("check_" + provider.stem, trial.tools / "pel-check", "--graph", graph,
                         reject=None if provider in (second, replacement) else "bad constant outside")
        if provider in (second, replacement):
            require("ok: 3 files" in text, "incomplete rebinding replay")
    result["declarations"] = ["unrelated", "removed", "changed", "collision", "type", "missing", "legacy",
                              "compatible_declaration", "changed_definition"]


def reflection(trial, result):
    project = trial.work / "fuel"
    project.mkdir()
    shutil.copyfile(ROOT / "examples/count/main.pel", project / "main.pel")
    build = project / "build"
    answers = {}
    for fuel, action in ((3, "prove"), (0, "miss"), (0, "prove"), (3, "recover"), (0, "recover")):
        step = f"reflect_{fuel}_{action}"
        profile = trial.work / f"{step}.tsv"
        settings = dict(PEL_LOGIC="sep", PEL_REFLECT="1", PEL_REFLECT_MIN="0",
                        PEL_REFLECT_FUEL=str(fuel), PEL_PROFILE=str(profile))
        if action != "prove":
            settings["PEL_NO_SEARCH"] = "1"
        log = trial.run(step, trial.tools / "pel", "build", project, **settings,
                        reject="PEL_NO_SEARCH" if action == "miss" else None)
        if action == "miss":
            require(not (build / "report.json").exists(), "fuel miss left a successful receipt")
            require(not any(s.startswith("prover\t") for s in profile.read_text().splitlines()),
                    "fuel miss started a diagnostic proof")
            continue
        row = bench["profile"](profile, log)
        require("reflect [pel_main]" in (build / "main_body.thy").read_text(), "reflection was not exercised")
        require(("falls back to symex" in log) == (fuel == 0), "wrong reflection diagnostics")
        files = {p: sha(build / p) for p in ("main_body.holproof", "main_body.out", "main_body.key", project.name)}
        if action == "prove":
            require(row["bodies"]["searched"] == ["main"], "fuel change did not cause proof search")
            answers[fuel] = files
        else:
            require(row["prover_processes"] == 0 and answers[fuel] == files, "inexact reflection recovery")
    require(answers[0][project.name] == answers[3][project.name] and
            all(answers[0][p] != answers[3][p] for p in ("main_body.holproof", "main_body.out", "main_body.key")),
            "reflection must have distinct proofs of the same code")
    result["reflection"] = answers
    trial.replay("reflect_replay", project)


def check_quota(root, mib):
    def read(path):
        amount, fingerprint = path.read_text().split("\n")
        require(hashlib.sha256(amount.encode()).hexdigest() == fingerprint, f"damaged ledger at {path}")
        return int(amount)

    total = count = 0
    for shard in root.iterdir():
        measured = 0
        for entry in shard.iterdir():
            if entry.name in (".bytes", ".lock"):
                continue
            require(entry.is_dir() and len(entry.name) == 64 and entry.name.startswith(shard.name),
                    f"incomplete entry at {entry}")
            files = {}
            for path in entry.rglob("*"):
                if path.is_file() and path.name != ".size":
                    info = path.stat()
                    files[info.st_dev, info.st_ino] = info.st_size
            actual = sum(files.values())
            require(read(entry / ".size") == actual, f"incorrect size at {entry}")
            measured += actual
            count += 1
        require(measured <= mib * 65536, f"over capacity at {shard}")
        if measured or (shard / ".bytes").exists():
            require(read(shard / ".bytes") == measured, f"incorrect total at {shard}")
        total += measured
    return dict(entries=count, bytes=total)


def index_copy(src, dest):
    dest.mkdir()
    for p in src.iterdir():
        if p.is_file():
            shutil.copyfile(p, dest / p.name)
    return dest


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("--bin", type=Path, default=bench["DEFAULT_BIN"])
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--compact", action="store_true", help="retain results, log files and measurements only")
    args = parser.parse_args()
    work, tools = args.output.resolve(), args.bin.resolve()
    if args.jobs < 1 or work.exists():
        parser.error("choose a new output directory and positive jobs")
    work.parent.mkdir(exist_ok=True, parents=True)
    identity = bench["identity"](tools)
    result = dict(schema="pel-cachecheck-1", passed=False, rows={}, tools=identity["tools"],
                  replay_tools=identity["replay_tools"])
    workspace = runpy.run_path(str(ROOT / "hol/benchwork.py"))["workspace"]
    if args.compact:
        work.mkdir()
    try:
        with workspace(work, result, args.compact) as temp:
            directory = temp / "checks" if args.compact else temp
            trial = bench["Trial"](directory, tools, args.jobs, result["rows"])
            check(trial, result)
            require(bench["identity"](tools) == identity, "the tools changed during the cache checks")
            result["passed"] = True
    except (OSError, ValueError) as error:
        result["error"] = str(error)
        sys.exit(str(error))
    finally:
        (work / "result.json").write_text(json.dumps(result, indent=2) + "\n")
    print(f"Passed cache checks in {work}")


if __name__ == "__main__":
    main()
