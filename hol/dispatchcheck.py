from pathlib import Path
import runpy


ROOT = Path(__file__).resolve().parents[1]
FW = runpy.run_path(str(ROOT / "hol/forwardcheck.py"))
require = FW["require"]
SPECS = {
    "dispatch_classify": (["usize"] * 8, "", 96),
    "dispatch_save8": (["&mut [u8]"] + ["usize"] * 4, "data", 576),
}
CALLS = {
    "dispatch_classify": {"earlier", "later", "same"},
    "dispatch_save8": {name + "__pel_u8" for name in ("append", "insert_at", "replace_at", "update")},
}
TARGETS = {"dispatch_classify": 3, "dispatch_save8": 2}
EDITS = {
    "eighth": ("earlier", "return tag;", "return g;", "postcondition"),
    "route": ("classify", "return same(", "return earlier(", "could not prove that main"),
    "status": ("insert_at", "Err(f, code);", "Err(f, 0);", "could not prove that insert_at__pel_u8"),
    "reuse": ("insert_at", "move d, x", "move b, x", "moved"),
}


def routes(code, count):
    require(len(code) % 4 == 0, "unaligned dispatch image")
    words = [int.from_bytes(code[i:i + 4], "little") for i in range(0, len(code), 4)]
    calls = [i for i, word in enumerate(words[:-1])
             if word & 0xffe0001f == 0xd2800008 and words[i + 1] == 0xd63f03a0]
    steps = [i for i, word in enumerate(words[:-2])
             if word == 0xb4000068 and words[i + 1] == 0xd1000508 and words[i + 2] >> 26 == 5]
    require(sorted((words[i] >> 5) & 65535 for i in calls) == list(range(count))
            and len(steps) == count - 1, "wrong dispatch sequence")
    return {"argument": (calls[0], 7), "selector": (steps[0], 7), "decrement": (steps[-1] + 1, 7)}


def mutations(code, count):
    for name, (index, reg) in routes(code, count).items():
        at = index * 4
        value = code[at] & 224 | reg
        yield name, code[:at] + bytes([value]) + code[at + 1:]


def package(folder):
    return {p.name: FW["sha"](p) for p in sorted(folder.iterdir())
            if p.name == "pel.pkg.json" or p.suffix == ".pel"}


def dispatch(s):
    library = s.example("fallible")
    env = dict(FW["SETTINGS"], PEL_FACTS="auto", PEL_CACHE=str(s.work / "dispatch-cache"), PEL_JOBS="1")
    policy = s.share / "hol/clients/dispatch.policy"
    app, kit, _, built = s.component("dispatch", "dispatch", policy=policy, tag="dispatch", env=env)
    info, roots, _, _ = record_project(s, app, kit, policy, built, "dispatch", "dispatch",
                                      whole=True, slices=True, approval="dispatch")
    for symbol, folder in roots.items():
        code = (folder / "program.bin").read_bytes()
        for operation, changed in mutations(code, TARGETS[symbol]):
            key = symbol + "-" + operation
            image = s.work / (key + ".arm64")
            image.write_bytes(changed)
            FW["reject_image"](s, folder, image, key, "dispatch")
    for label, (name, old, new, reason) in EDITS.items():
        target = app / (name + ".pel")
        if not target.is_file():
            target = library / (name + ".pel")
        source = target.read_text()
        require(source.count(old) == 1, "ambiguous dispatch edit " + label)
        output = s.work / ("dispatch-invalid-" + label)
        try:
            target.write_text(source.replace(old, new))
            s.run(s.pel, "build", "--lib", app, "--policy", policy, "-o", output, "--jobs", "1", "--json",
                  env=env, reject=reason, name="dispatch reject " + label)
            require(not output.exists(), "failed dispatch emitted a kit")
        finally:
            target.write_text(source)
    return dict(verified=info, package=package(library))


def release_dispatch(root, system, logs):
    data = system["dispatch"]
    require(data["package"] == package(root / "examples/fallible"), "different dispatch package")
    lib = data["verified"]
    units, evidence = FW["clients"](root, system, logs, "dispatch", "dispatch", lib, "dispatch", "dispatch", "dispatch", SPECS)
    for symbol, unit in units.items():
        require(set(unit["bodies"]) == {"main_body", *(f + "_body" for f in CALLS[symbol])},
                "incomplete dispatch helpers for " + symbol)
    commands = [c for c in system["commands"] if c["phase"] == "dispatch"]
    required = ["build dispatch", "replay dispatch functions"]
    denied = [("dispatch reject " + k + "-" + edit, FW["STALE"]) for k in SPECS
              for edit in ("argument", "selector", "decrement")]
    denied.extend(("dispatch reject " + key, edit[-1]) for key, edit in EDITS.items())
    require(data["elapsed_seconds"] > 0 and all(c["status"] == int("rejection" in c) for c in commands)
            and all(sum(c["name"] == k and c["status"] == 0 for c in commands) == 1 for k in required)
            and sorted((c["name"], c["rejection"]) for c in commands if "rejection" in c) == sorted(denied),
            "missing dispatch check")
    return dict(exports=len(units), rejections=len(denied), evidence=evidence, independent=lib["independent"],
                bytes={name: v["image"][0] for name, v in units.items()})
