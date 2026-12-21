from pathlib import Path
import runpy


ROOT = Path(__file__).resolve().parents[1]
FW = runpy.run_path(str(ROOT / "hol/forwardcheck.py"))
require = FW["require"]
SPECS = {
    "outcomes_change8": (["&mut [u8]", "usize", "usize"], "data", 144),
    "outcomes_offer64": (["&mut [u64]", "usize", "usize", "usize"], "data", 144),
    "outcomes_save8": (["&mut [u8]", "usize", "usize", "usize"], "data", 352),
}
CALLS = {
    "outcomes_change8": {"update__pel_u8"},
    "outcomes_offer64": {"append__pel_u64"},
    "outcomes_save8": {"put_or_append__pel_u8", "append__pel_u8", "update__pel_u8"},
}
EDITS = {
    "missing": ("change8", "Err(d, code) => { return code; }", "", "both Ok and Err"),
    "discard": ("change8", "Err(d, code)", "Err(_, code)", "bind the returned owner"),
    "duplicate": ("change8", "Err(d, code)", "Ok(d)", "match Ok(owner)"),
    "moved": ("change8", "return c.len();", "return b.len();", "moved"),
    "twice": ("put_or_append", "move d, x", "move b, x", "moved"),
    "binding": ("put_or_append", "Err(d, why)", "Err(d, d)", "match Ok(owner)"),
    "invented": ("update", "return Ok(b);", "return Ok(at);", "not an owner"),
    "mismatch": ("update", "Result<own b,", "Result<own item,", "needs the owner item by value"),
    "naked": ("update", "return Ok(b);", "return b;", "return Ok(owner)"),
    "width": ("update", "Err(b, at)", "Err(b, at as u8)", "type annotation does not match"),
    "forged": ("update", "return Ok(b);", "pel__outcome_status[0] = 0; return Ok(b);", "reserved"),
    "skipped": ("offer64", "match append::<u64>(move b, value as u64, reason) {\n        Ok(c) => { return c.len(); }\n        Err(d, code) => { return code; }\n    }",
                "let c = append::<u64>(move b, value as u64, reason); return c.len();", "match the returned owner"),
    "tag": ("update", "return Ok(b);", "return Err(b, 0);", "postcondition"),
    "code": ("append", "Err(b, reason)", "Err(b, 0)", "postcondition"),
    "propagate": ("put_or_append", "return Err(f, code);", "return Err(f, 0);", "could not prove that put_or_append__pel_u8"),
    "capacity": ("append", "if b.try_push(x)", "if b.len() == b.capacity() { return Ok(b); } if b.try_push(x)", "postcondition"),
}


def package(folder):
    return {p.name: FW["sha"](p) for p in sorted(folder.iterdir())
            if p.name == "pel.pkg.json" or p.suffix == ".pel"}


def outcomes(s):
    library = s.example("fallible")
    env = dict(FW["SETTINGS"], PEL_FACTS="auto", PEL_CACHE=str(s.work / "outcomes-cache"), PEL_JOBS="1")
    policy = s.share / "hol/clients/outcomes.policy"
    app, kit, _, built = s.component("outcomes", "outcomes", policy=policy, tag="outcome", env=env)
    info, roots, _, _ = record_project(s, app, kit, policy, built, "outcomes", "outcome",
                                      whole=True, slices=True, approval="outcomes")
    for symbol, folder in roots.items():
        image = s.work / (symbol + ".arm64")
        code = (folder / "program.bin").read_bytes()
        image.write_bytes(code[:-4] + bytes(4))
        FW["reject_image"](s, folder, image, symbol, "outcome")
    for label, (name, old, new, reason) in EDITS.items():
        target = app / (name + ".pel")
        if not target.is_file():
            target = library / (name + ".pel")
        source = target.read_text()
        require(source.count(old) == 1, "ambiguous outcome edit " + label)
        output = s.work / ("outcome-invalid-" + label)
        try:
            target.write_text(source.replace(old, new))
            s.run(s.pel, "build", "--lib", app, "--policy", policy, "-o", output, "--jobs", "1", "--json",
                  env=env, reject=reason, name="outcome reject " + label)
            require(not output.exists(), "failed outcome emitted a kit")
        finally:
            target.write_text(source)
    return dict(verified=info, package=package(library))


def release_outcomes(root, system, logs):
    data = system["outcomes"]
    require(data["package"] == package(root / "examples/fallible"), "different outcome package")
    lib = data["verified"]
    units, evidence = FW["clients"](root, system, logs, "outcomes", "outcome", lib, "outcomes", "outcomes", "outcomes", SPECS)
    for symbol, unit in units.items():
        require(set(unit["bodies"]) == {"main_body", *(f + "_body" for f in CALLS[symbol])},
                "incomplete outcome helpers for " + symbol)
    common = "update__pel_u8_body"
    require(units["outcomes_change8"]["proofs"][common] == units["outcomes_save8"]["proofs"][common],
            "the generic update proof differs between callers")
    commands = [c for c in system["commands"] if c["phase"] == "outcomes"]
    required = ["build outcome", "replay outcome functions"]
    denied = [("outcome reject " + k, FW["STALE"]) for k in SPECS]
    denied.extend(("outcome reject " + key, edit[-1]) for key, edit in EDITS.items())
    require(data["elapsed_seconds"] > 0 and all(c["status"] == int("rejection" in c) for c in commands)
            and all(sum(c["name"] == k and c["status"] == 0 for c in commands) == 1 for k in required)
            and sorted((c["name"], c["rejection"]) for c in commands if "rejection" in c) == sorted(denied),
            "missing outcome check")
    return dict(exports=len(units), rejections=len(denied), evidence=evidence, independent=lib["independent"],
                bytes={name: v["image"][0] for name, v in units.items()})
