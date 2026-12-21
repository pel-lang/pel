import json
from pathlib import Path
import runpy
import shutil


ROOT = Path(__file__).resolve().parents[1]
FW = runpy.run_path(str(ROOT / "hol/forwardcheck.py"))
require = FW["require"]
PACKAGES = "freearea firstfit blocks".split()
VOCAB = "runs scan tokens advance ledger".split()
READ = "&[u64]"
WRITE = "&mut [u64]"
SPECS = {
    "heap_allocate": ([WRITE, "usize"], "tags", 288),
    "heap_check": ([READ] + ["usize"] * 3, "", 96),
    "heap_locate": ([READ, "usize"], "", 192),
    "heap_release": ([WRITE] + ["usize"] * 3, "tags", 192),
    "heap_resize": ([WRITE] + ["usize"] * 4, "tags", 320),
}
RELOCATE = {"inspect", "find_run", "renew", "fill_range__pel_u64"}
CALLS = {
    "heap_allocate": {"claim", "find_run", "fill_range__pel_u64"},
    "heap_check": {"inspect"},
    "heap_locate": {"find_run"},
    "heap_release": {"retire", "inspect", "fill_range__pel_u64"},
    "heap_resize": RELOCATE,
}
for width in ("8", "64"):
    suffix = "__pel_u" + width
    SPECS["heap_read" + width] = ([READ, f"&[u{width}]"] + ["usize"] * 3, "", 96)
    SPECS["heap_write" + width] = ([READ, f"&mut [u{width}]"] + ["usize"] * 3, "data", 96)
    SPECS["heap_resize" + width] = ([WRITE, f"&mut [u{width}]"] + ["usize"] * 4, "tags,data", 464)
    CALLS["heap_read" + width] = {"read_block" + suffix}
    CALLS["heap_write" + width] = {"write_block" + suffix}
    CALLS["heap_resize" + width] = RELOCATE | {"relocate" + suffix, "copy_within" + suffix}
EDITS = {
    "hole": ("locate", "find_run.pel", "first = i + 1;", "first = i;", "find_run"),
    "epoch": ("allocate", "claim.pel", "tags[0] = id;", "tags[0] = id - 1;", "claim"),
    "stale": ("check", "inspect.pel", "if tags[i] != id {", "if tags[i] == id {", "inspect"),
    "partial": ("release", "retire.pel", "if valid == 0 {", "if valid == 1 {", "retire"),
    "lost": ("resize", "renew.pel", "p, size, 0);", "p, size, 1);", "renew"),
    "move": ("resize64", "relocate.pel", "p, q, count);", "p, p, count);", "relocate__pel_u64"),
    "write": ("write8", "write_block.pel", "if tags[index] != id {", "if tags[index] == id {", "write_block__pel_u8"),
    "read": ("read64", "read_block.pel", "if tags[index] != id {", "if tags[index] == id {", "read_block__pel_u64"),
    "lemma": ("locate", "scan.peli", "    ensures p == q\n{\n    if p != 0", "    ensures p < q\n{\n    if p != 0", "unique_search"),
}


def denial(key, name, diagnostics=None):
    if isinstance(name, tuple):
        return name[1]
    if isinstance(diagnostics, dict) and key in diagnostics:
        return diagnostics[key]
    return "the proof fn " + name + " could not be proved" if key == "lemma" else name + ": no proof on the new path"


def package(folder):
    return {p.name: FW["sha"](p) for p in sorted(folder.iterdir())
            if p.name == "pel.pkg.json" or p.suffix in (".pel", ".peli", ".steps")}


def reject_source(s, roots, edits, env, prefix, build_errors=("lemma", "stale")):
    failures = {}
    for key, (symbol, name, old, new, helper) in edits.items():
        original = roots[prefix + "_" + symbol].parent
        mutant = s.work / (prefix + "-invalid-" + key)
        mutant.mkdir()
        for path in original.iterdir():
            if path.suffix in (".pel", ".peli", ".toml", ".steps"):
                shutil.copyfile(path, mutant / path.name)
        text = (mutant / name).read_text()
        require(text.count(old) == 1, "ambiguous " + prefix + " change " + key)
        (mutant / name).write_text(text.replace(old, new))
        out = s.run(s.pel, "build", mutant, "--json", reject=denial(key, helper, build_errors), env=env, name=prefix + " reject " + key)
        result = json.loads(out)
        kind = helper[0] if isinstance(helper, tuple) else ("build" if key in build_errors else "proof")
        require(result["ok"] is False and result["error"]["kind"] == kind,
                "wrong rejection " + key)
        if isinstance(helper, tuple) and len(helper) == 3:
            goal = result["failed_goals"][0]
            require(goal["status"] == "failed", "inconclusive rejection " + key)
            label = goal["label"].split(".")
            label = label[1:] if label[0].isdigit() else label
            failures[key] = [goal["function"], ".".join(label[:2] if label[0] == "call" else label[:1])]
            require(failures[key] == helper[2], "unexpected failed obligation " + key)
    return failures


def heap(s):
    packages = {k: package(s.example(k)) for k in PACKAGES}
    env = dict(FW["SETTINGS"], PEL_FACTS="auto", PEL_CACHE=str(s.work / "heap-cache"), PEL_JOBS="1")
    policy = s.share / "hol/clients/heap.policy"
    app, kit, _, built = s.component("blockheap", "heap", policy=policy, tag="heap", env=env)
    info, roots, _, _ = record_project(s, app, kit, policy, built, "heap", "heap",
                                      whole=True, slices=True, approval="heap")
    for symbol, folder in roots.items():
        image = s.work / (symbol + ".arm64")
        code = (folder / "program.bin").read_bytes()
        image.write_bytes(code[:-4] + bytes(4))
        FW["reject_image"](s, folder, image, symbol, "heap")
    reject_source(s, roots, EDITS, env, "heap")
    return dict(verified=info, packages=packages)


def release_heap(root, system, logs):
    data = system["heap"]
    require(data["packages"] == {k: package(root / "examples" / k) for k in PACKAGES}, "different heap package")
    lib = data["verified"]
    units, evidence = FW["clients"](root, system, logs, "heap", "heap", lib, "heap", "blockheap", "heap", SPECS)
    for symbol, unit in units.items():
        require(set(unit["bodies"]) == {"main_body", *(f + "_body" for f in CALLS[symbol])},
                "incomplete allocation helpers for " + symbol)
    for theorem, expected in [*(("vocab_" + k, 11) for k in VOCAB), ("inspect_body", 5), ("find_run_body", 5), ("renew_body", 3)]:
        proofs = [unit["proofs"][theorem] for unit in units.values() if theorem in unit["proofs"]]
        require(len(proofs) == expected and len(set(proofs)) == 1, "inconsistent shared proof " + theorem)
    commands = [c for c in system["commands"] if c["phase"] == "heap"]
    ok = ["build heap", "replay heap functions"]
    denied = [("heap reject " + key, FW["STALE"]) for key in SPECS]
    denied.extend(("heap reject " + key, denial(key, edit[-1])) for key, edit in EDITS.items())
    require(data["elapsed_seconds"] > 0 and all(c["status"] == int("rejection" in c) for c in commands)
            and all(sum(c["name"] == k and c["status"] == 0 for c in commands) == 1 for k in ok)
            and sorted((c["name"], c["rejection"]) for c in commands if "rejection" in c) == sorted(denied),
            "missing allocation checks")
    return dict(exports=len(units), rejections=len(denied), evidence=evidence, independent=lib["independent"],
                bytes={name: v["image"][0] for name, v in units.items()})


def exercise(s, record, name, folder, sources, edits, build_errors, reject_settings=None, tails=None, pairs=None):
    packages = {k: package(s.example(k)) for k in sources}
    env = dict(FW["SETTINGS"], PEL_FACTS="auto", PEL_CACHE=str(s.work / (name + "-cache")), PEL_JOBS="1")
    policy = s.share / "hol/clients" / (name + ".policy")
    app, kit, _, built = s.component(folder, name, policy=policy, tag=name, env=env)
    info, roots, _, _ = record(s, app, kit, policy, built, name, name, whole=True, slices=True, approval=name, tails=tails, pairs=pairs)
    for symbol, directory in roots.items():
        image = s.work / (symbol + ".arm64")
        code = (directory / "program.bin").read_bytes()
        if pairs and symbol in pairs:
            image.write_bytes(code[:24] + bytes(4) + code[28:])
            FW["reject_image"](s, directory, image, symbol, name, "duo_machine")
        elif tails and symbol in tails:
            image.write_bytes(code[:28] + bytes(4) + code[32:])
            FW["reject_image"](s, directory, image, symbol, name, "stackgate_machine")
        else:
            image.write_bytes(code[:-4] + bytes(4))
            FW["reject_image"](s, directory, image, symbol, name)
    failures = reject_source(s, roots, edits, dict(env, **(reject_settings or {})), name, build_errors)
    result = dict(verified=info, packages=packages)
    if failures:
        result["failed_obligations"] = failures
    return result


def validate(root, system, logs, name, folder, packages, specs, calls, edits, vocab, diagnostics=None, tails=None, extra=(), pairs=None):
    data = system[name]
    obligations = {k: d[2] for k, (*_, d) in edits.items() if isinstance(d, tuple) and len(d) == 3}
    require(data.get("failed_obligations", {}) == obligations, "different rejected obligations for " + name)
    require(data["packages"] == {k: package(root / "examples" / k) for k in packages},
            "different packages for " + name)
    lib = data["verified"]
    units, evidence = FW["clients"](root, system, logs, name, name, lib, name, folder, name, specs, tails=tails, pairs=pairs)
    shared = {}
    for symbol, unit in units.items():
        bodies = {f + "_body" for f in calls[symbol]}
        require(set(unit["bodies"]) == {"main_body", *bodies}, "incomplete helpers for " + symbol)
        for proof in [*("vocab_" + v for v in vocab), *sorted(bodies)]:
            digest = unit["proofs"][proof]
            require(digest == shared.setdefault(proof, digest), "different shared proof " + proof)
    commands = [c for c in system["commands"] if c["phase"] == name]
    ok = ["build " + name, "replay " + name + " functions"]
    denied = [(name + " reject " + key, FW["image_error"]("duo_machine") if pairs and key in pairs
               else FW["image_error"]("stackgate_machine") if tails and key in tails else FW["STALE"])
              for key in specs]
    denied.extend((name + " reject " + key, denial(key, edit[-1], diagnostics)) for key, edit in edits.items())
    denied.extend(extra)
    require(data["elapsed_seconds"] > 0 and all(c["status"] == int("rejection" in c) for c in commands)
            and all(sum(c["name"] == k and c["status"] == 0 for c in commands) == 1 for k in ok)
            and sorted((c["name"], c["rejection"]) for c in commands if "rejection" in c) == sorted(denied),
            "missing checks for " + name)
    return dict(exports=len(units), rejections=len(denied), evidence=evidence, independent=lib["independent"],
                bytes={name: v["image"][0] for name, v in units.items()})
