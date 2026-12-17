import json
from pathlib import Path
import re
import runpy
import shutil

ROOT = Path(__file__).resolve().parents[1]
RECORDS = runpy.run_path(str(ROOT / "hol/fieldcheck.py"))
guide = runpy.run_path(str(ROOT / "hol/guidancecheck.py"))
require, digest, sha, folders, uses = (guide[k] for k in ("require", "digest", "sha", "folders", "uses"))
OPS = {"upper": "byteslib", "scale": "remap", "mark": "remap", "clip": "remap"}
OPTIONS = dict(PEL_OPT="guided", PEL_FACTS="select")
MODEL = 'arm_model = "neon-map-1"'


def sources(root, legacy=False):
    base = root / "examples/remap"
    config = json.loads((base / "pel.lib.json").read_bytes())
    config["exports"] = list(OPS)
    files = {op + ".pel": (root / "examples" / project / (op + ".pel")).read_bytes() for op, project in OPS.items()}
    files["pel.lib.json"] = (json.dumps(config, indent=2) + "\n").encode()
    text = (base / "pel.toml").read_text()
    require(text.count(MODEL) == 1, "missing vector map model")
    files["pel.toml"] = (text.replace(MODEL + "\n", "") if legacy else text).encode()
    return files

SWITCHES = ("select", "select", "scalar", "select")
BUFFERS = {"remap_" + op: (["&[u8]", "&mut [u8]"] + ["usize"] * (op == "clip"),
                           "out" if op in ("upper", "scale") else "dst", 0) for op in OPS}
INVARIANT = "is not shown again when the code comes back to it"
ADDRESS = "symex: no piece at"
BOUNDS = "a condition is not provable"
CHANGES = {
    "guard": ("upper", "Movz 12 32", "Movz 12 31", INVARIANT),
    "limit": ("upper", "Subi 12 1 32", "Subi 12 1 31", INVARIANT),
    "source": ("upper", "Vldr 16 0 0 5", "Vldr 16 0 1 5", ADDRESS),
    "start": ("upper", "Vimm8 1 31 4", "Vimm8 1 30 4", INVARIANT),
    "width": ("upper", "Vimm8 2 25 0", "Vimm8 2 26 0", INVARIANT),
    "negative": ("upper", "Vimm8 3 0 7", "Vimm8 3 1 7", INVARIANT),
    "compare": ("upper", "Vge8 4 2 4", "Vge8 4 4 2", INVARIANT),
    "mask": ("upper", "Vmin 4 3 4", "Vmin 4 4 4", INVARIANT),
    "result": ("scale", "Vadd8 4 0 4", "Vadd8 4 1 4", INVARIANT),
    "biased": ("scale", "Vimm8 3 8 1", "Vimm8 3 9 1", INVARIANT),
    "shared": ("mark", "Vstore 16 4 2 5", "Vstore 16 4 0 5", ADDRESS),
    "value": ("mark", "Vstore 16 4 2 5", "Vstore 16 0 2 5", INVARIANT),
    "stride": ("upper", "Addi 5 5 32", "Addi 5 5 33", INVARIANT),
    "tail": ("upper", "Subi 10 6 32", "Subi 10 6 33", INVARIANT),
    "choice": ("clip", "Csel 1 0 0 10 7 4 2", "Csel 1 0 0 10 4 7 2", INVARIANT),
    "broadcast": ("clip", "Vdup8 1 4", "Vdup8 1 3", INVARIANT),
    "ceiling": ("clip", "Vmin 4 0 1", "Vmin 4 0 0", INVARIANT),
    "encode": ("clip", "Vstore 16 4 2 6", "Vstore 16 4 2 7", BOUNDS),
    "address": ("upper", "Addi 13 5 16", "Addi 13 5 17", BOUNDS),
    "repeat": ("clip", "Addi 12 6 16", "Addi 12 6 0", INVARIANT),
    "second_read": ("scale", "Vldr 16 0 0 13", "Vldr 16 0 0 5", INVARIANT),
    "second_store": ("mark", "Vstore 16 4 2 13", "Vstore 16 4 2 5", INVARIANT),
    "second_alias": ("clip", "Vstore 16 4 2 12", "Vstore 16 4 0 12", ADDRESS),
    "second_result": ("scale", "Vstore 16 4 2 13", "Vstore 16 0 2 13", INVARIANT),
    "single_value": ("mark", "Vimm8 1 0 0", "Vimm8 1 1 0", INVARIANT),
    "equality": ("mark", "Vceq 4 0 1", "Vceq 4 0 0", INVARIANT),
    "half_start": ("scale", "Movz 12 8", "Movz 12 7", INVARIANT),
    "half_width": ("scale", "Vldr 8 0 0 5", "Vldr 16 0 0 5", BOUNDS),
    "half_store": ("mark", "Vstore 8 4 2 5", "Vstore 16 4 2 5", BOUNDS),
    "half_value": ("mark", "Vstore 8 4 2 5", "Vstore 8 0 2 5", INVARIANT),
    "half_step": ("mark", "Addi 5 5 8", "Addi 5 5 9", INVARIANT),
    "half_limit": ("clip", "Subi 11 1 8", "Subi 11 1 7", INVARIANT),
    "overlap": ("upper", "Mov 5 12", "Mov 5 5", INVARIANT),
    "drop_tail": ("upper", "Bhs 136", "Bhs 13600", BOUNDS),
    "alias": ("upper", "Vstore 8 4 2 5", "Vstore 8 4 0 5", ADDRESS),
    "cut": ("clip", "Bhs 48", "Bhs 36", INVARIANT),
}


def capture(app):
    return {"remap_" + op: (folder / "program.bin").read_bytes().hex() for op, folder in folders(app).items()}


def challenges(s, roots):
    records = {}
    for tag, (op, old, new, why) in CHANGES.items():
        folder = roots["remap_" + op]
        path = s.work / ("remap-" + tag)
        path.mkdir()
        lib = path / "main_code.lib"
        text = (folder / "main_code.thy").read_text()
        count = 3 if tag in ("compare", "mask", "result", "ceiling", "equality") else 2 if tag == "overlap" else 1
        require(text.count(old) == count, "wrong mutation site " + tag)
        (path / "main_code.thy").write_text(text.replace(old, new, 1))
        for key in ("main_code", "main_body"):
            deps = (folder / (key + ".uses")).read_text().splitlines()
            args = [a for p in deps for a in ("--use", lib if Path(p).name == "main_code.lib" else p)]
            if key == "main_code":
                s.run(s.bin / "pel-prover", *args, "--save", lib, path / "main_code.thy",
                      "--export", path / "main_code.holproof", name="remap code " + tag)
            else:
                require(sum(Path(p).name == "main_code.lib" for p in deps) == 1, "missing code import")
                s.run(s.bin / "pel-prover", *args, folder / "main_body.thy", "--export", path / "main_body.holproof",
                      name="remap reject " + tag, reject=why)
        records[tag] = dict(code=sha(path / "main_code.holproof"), why=why)
    return records


REJECTIONS = {
    "legacy kit": "machine model differs from policy",
    "extended kit": "machine model differs from policy",
    "legacy lock": "main.arm_model is new, not in approved.lock",
    "extended lock": "main.arm_model is in approved.lock but not in the program",
    "repeated": "expected a single arm_model",
    "unknown": "expected a single arm_model",
    "external": "requires a compiled driver ARM64 function",
    "stale bound": "the contracts differ from",
}


def policies(root):
    return [root / "hol/clients" / ("remap" + suffix + ".policy") for suffix in ("", "_base")]


def check_lock(s, folder, legacy, settings):
    project = folder.parent
    config = project / "pel.toml"
    original = config.read_text()
    lock = project / "approved.lock"
    selected = MODEL + "\n"
    require(original.count(selected) == int(not legacy)
            and lock.read_text().count("main.arm_model ") == int(not legacy), "wrong approved model")
    tag = "legacy lock" if legacy else "extended lock"
    changed = original + "\n" + selected if legacy else original.replace(selected, "")
    config.write_text(changed)
    try:
        s.run(s.pel, "build", project, env=settings, name=tag, reject=REJECTIONS[tag])
    finally:
        config.write_text(original)
    return sha(lock)


def cap_change(s, clip, settings):
    app = s.work / "unbounded"
    shutil.copytree(clip.parent, app, ignore=shutil.ignore_patterns("build", "approved.*"))
    config = app / "pel.toml"
    original = config.read_text()
    for name, text in (("repeated", original + "\n" + MODEL + "\n"),
                       ("unknown", original.replace("neon-map-1", "neon-map-2"))):
        config.write_text(text)
        s.run(s.pel, "build", app, env=settings, reject=REJECTIONS[name], name=name)
    config.write_text(original)
    s.run(s.pel, "build", app, env=dict(settings, PEL_MODEL=str(app)), reject=REJECTIONS["external"], name="external")
    source = app / "main.pel"
    program = source.read_text()
    clause = ", cap < 256"
    require(program.count(clause) == 1, "missing cap constraint")
    source.write_text(program.replace(clause, ""))
    s.run(s.pel, "build", app, env=settings, name="remap weaken")
    s.run(s.pel, "approve", app, "--main", env=settings, name="remap approve")
    root = app / "build"
    require(not (root / "main_ranges.holproof").exists() and "mapsteps" not in uses(root, "main_body"),
            "unproved cap assumption")
    image = (root / "program.bin").read_bytes().hex()
    source.write_text(program)
    s.run(s.pel, "build", app, env=settings, reject=REJECTIONS["stale bound"], name="stale bound")
    return image


def remap(s):
    tag = "remap-test"
    source = s.work / "remap-input"
    source.mkdir()
    files = sources(s.share)
    for path, blob in files.items():
        (source / path).write_bytes(blob)
    policy, base = policies(ROOT)
    settings = dict(OPTIONS, PEL_CACHE=str(s.work / "remap-cache"))
    app, _, _, initial = s.component("remap", "remap", policy=policy, tag=tag, source=source,
                                     env=dict(settings, PEL_FACTS="scalar"))
    before = capture(app)
    builds = []
    for i, mode in enumerate(SWITCHES):
        kit = s.work / f"remap-kit-{i}"
        report = json.loads(s.run(s.pel, "build", "--lib", app, "--policy", policy, "-o", kit, "--jobs", "2",
                                  "--json", name=f"remap switch {i}", env=dict(settings, PEL_FACTS=mode)))
        require(report["verified"] and report["policy_sha256"] == sha(policy), "unapproved map build")
        for op, folder in folders(app).items():
            for key in ("main_body", "main_code"):
                deps = uses(folder, key)
                require(deps.count("lanesteps") == deps.count("mapsteps") == int(key == "main_body" and mode == "select")
                        and deps.count("main_ranges") == int(op == "clip"), "wrong map proof imports " + op)
        builds.append(dict(mode=mode, code=report["body_sha256"], work=report["proof_work"]))
    data, roots, _, _ = record_project(s, app, kit, policy, dict(code=report["body_sha256"]), "remap", tag,
                                       whole=True, slices=True)
    after = capture(app)
    changes = challenges(s, roots)
    clip = roots["remap_clip"]
    lock = check_lock(s, clip, False, settings)
    contract = (clip / "main_ranges.thy").read_text()
    unbounded = cap_change(s, clip, settings)
    s.run(s.verifier, "--library", kit, "--policy", base, "--json", name="extended kit",
          reject=REJECTIONS["extended kit"], env={"PATH": "/no-tools"})
    (app / "pel.toml").write_bytes(sources(s.share, True)["pel.toml"])
    old = s.work / "remap-legacy"
    old_report = json.loads(s.run(s.pel, "build", "--lib", app, "--policy", base, "-o", old, "--jobs", "2",
                                  "--json", name="remap legacy", env=settings))
    old_lock = check_lock(s, folders(app)["clip"], True, settings)
    s.run(s.verifier, "--library", old, "--policy", policy, "--json", name="legacy kit",
          reject=REJECTIONS["legacy kit"], env={"PATH": "/no-tools"})
    require(old_report["verified"] and old_report["policy_sha256"] == sha(base), "legacy policy mismatch")
    return dict(data, before=before, after=after, baseline=initial["code"], builds=builds, unbounded=unbounded,
                legacy=old_report["body_sha256"], previous=capture(app), old_policy=sha(base), locks=[lock, old_lock],
                bound=contract, changes=changes, sources={p: digest(blob) for p, blob in files.items()})


def operations(image):
    require(image and len(image) % 4 == 0, "bad instruction length")
    filters = (
        ("imm", 0x4f00e400, 0x703ff),
        ("dup", 0x4e010c00, 0x3ff),
        ("load16", 0x3ce06800, 0x1f03ff),
        ("load8", 0xfc606800, 0x1f03ff),
        ("add", 0x4e208400, 0x1f03ff),
        ("compare", 0x6e203c00, 0x1f03ff),
        ("equal", 0x6e208c00, 0x1f03ff),
        ("min", 0x6e206c00, 0x1f03ff),
        ("store16", 0x3ca06800, 0x1f03ff),
        ("store8", 0xfc206800, 0x1f03ff),
    )
    return [name for i in range(0, len(image), 4) for name, code, fields in filters
            if int.from_bytes(image[i:i + 4], "little") & ~fields == code]


def check_app(root, data):
    _, entries, units, _, evidence = RECORDS["checked_record_proofs"](
        root, data, "remap", "remap", len(OPS), whole=True, slices=True, buffers=BUFFERS)
    _, base = policies(root)
    legacy = json.loads(base.read_bytes())["exports"]
    require(data["sources"] == {k: digest(blob) for k, blob in sources(root).items()} and data["translations"] > 0
            and data["old_policy"] == sha(base)
            and all(data[k].keys() == entries.keys() for k in ("baseline", "legacy", "before", "previous", "after"))
            and legacy.keys() == entries.keys(), "wrong map inputs")
    require(len(data["locks"]) == len(set(data["locks"])) == 2
            and all(re.fullmatch("[0-9a-f]{64}", h) for h in data["locks"]), "stale model approval")
    require(re.search(r"theorem pel_main_bound_4_[0-9a-f]{64}: .*pel_main_requires s_src s_dst v_cap ==> v_cap <= 255\n",
                      data["bound"]) and data["previous"]["remap_clip"] == data["unbounded"], "wrong byte range")
    sizes = [0, 0, 0]
    for symbol, unit in units.items():
        entry = entries[symbol]
        changed = {k for k in entry if entry[k] != legacy[symbol].get(k)}
        require(entry.keys() == legacy[symbol].keys() and changed == {"model_sha256", "definitions_sha256"},
                "changed contract for map " + symbol)
        cap = symbol == "remap_clip"
        require(("main_ranges" in unit["proofs"]) == cap, "wrong range proof inventory")
        old, scalar, vector = [bytes.fromhex(data[k][symbol]) for k in ("before", "previous", "after")]
        if cap:
            expect, inner = ["dup"], ["min"]
        elif symbol == "remap_mark":
            expect, inner = ["imm"], ["equal", "add"]
        else:
            expect, inner = ["imm"] * 3, ["add", "compare", "min", "add"]
        for span in (16, 16, 8):
            expect.extend([f"load{span}", *inner, f"store{span}"])
        require(not operations(old) and not operations(scalar) and operations(vector) == expect
                and len(scalar) < len(old) and digest(old) == data["baseline"][symbol]
                and digest(scalar) == data["legacy"][symbol] and [len(vector), digest(vector)] == unit["image"],
                "wrong map operations " + symbol)
        for i, image in enumerate((old, scalar, vector)):
            sizes[i] += len(image)
    previous = "scalar"
    hits = []
    for mode, record in zip(SWITCHES, data["builds"], strict=True):
        require(mode == record["mode"] and record["work"].keys() == entries.keys()
                and data["code" if mode == "select" else "baseline"] == record["code"], "stale map code")
        count = 0
        for symbol, cost in record["work"].items():
            changes = {"main_body", "main_code", "main_facts", "program"} if previous != mode else set()
            inventory = set(units[symbol]["proofs"])
            require(cost["reused"] == sorted(inventory - changes) and cost["regenerated"] == sorted(changes)
                    and type(cost["bytes"]) is int and cost["bytes"] > 0, "wrong map proof reuse")
            count += len(cost["reused"])
        hits.append(count)
        previous = mode
    require(data["changes"].keys() == CHANGES.keys(), "missing map mutation")
    proofs = set()
    for tag, (op, _, _, why) in CHANGES.items():
        trial = data["changes"][tag]
        proof = trial["code"]
        require(trial["why"] == why and re.fullmatch("[a-f0-9]{64}", proof) and proof not in proofs
                and units["remap_" + op]["proofs"]["main_code"] != proof, "bad map mutation " + tag)
        proofs.add(proof)
    return dict(sizes=sizes, hits=hits, exports=len(entries), proofs=evidence, policy=data["policy_sha256"],
                independent=data["independent"], rejections=len(proofs) + len(REJECTIONS))


def release_remap(root, system, logs):
    data = system["remap"]
    result = check_app(root, data)
    commands = [c for c in system["commands"] if c["phase"] == "remap"]
    expected = sorted(("remap reject " + tag, why) for tag, (_, _, _, why) in CHANGES.items())
    expected = sorted(expected + list(REJECTIONS.items()))
    require(all(c["status"] == int("rejection" in c) for c in commands)
            and sorted((c["name"], c["rejection"]) for c in commands if "rejection" in c) == expected,
            "wrong map rejections")
    positive = ["remap weaken", "remap approve", "remap legacy", "build remap-test", "replay remap-test functions", *("remap code " + tag for tag in CHANGES),
                *(f"remap switch {i}" for i in range(len(SWITCHES)))]
    require(all(sum(c["name"] == key and c["status"] == 0 for c in commands) == 1 for key in positive),
            "missing map proof step")
    guests = [(i, r) for i, r in enumerate(system["linux_receivers"]) if r["name"] == "remap" and r["phase"] == "remap"]
    linked = [item["sha256"] for item in data["linked"]]
    require(len(guests) == 1 and {"remap-test-host", "remap-test-host-rust"} <= set(system["linux"])
            and len(set(linked)) == 4 and all(re.fullmatch("[a-f0-9]{64}", h) and h != "0"*64 for h in linked)
            and sorted(x["platform"] for x in data["linked"]) == ["linux-arm64"]*2 + ["macos-arm64"]*2
            and all(r["policy_sha256"] == result["policy"] and r["images"] == linked and r["linked"] == 4
                    and r["exports"] == result["exports"] and f"PEL LINUX CHECKED /libraries-{i} 4" in logs.splitlines()
                    for i, r in guests), "incomplete map replay")
    return result
