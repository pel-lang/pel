import hashlib
import json
from pathlib import Path
import re
import runpy
import shutil

ROOT = Path(__file__).resolve().parents[1]
LIB = runpy.run_path(str(ROOT / "hol/library.py"))
ROUND = runpy.run_path(str(ROOT / "hol/roundtrip.py"))
CHECKS = runpy.run_path(str(ROOT / "hol/fieldcheck.py"))
require, digest, sha = (CHECKS[k] for k in ("require", "digest", "sha"))
TYPES = {"rows": {"16": "u16", "32": "u32"}, "entries": {"item": "Item_Row", "wire": "Wire"}}
WIDTH = {"u16": (2, 2), "u32": (4, 4), "Item_Row": (16, 8), "Wire": (5, 1)}
STORE = ["&mut [u8]", "usize", "&[u8]"]
OPERATIONS = {
    "push": (STORE, "s", 256),
    "get": (["&[u8]", "usize", "&mut [u8]"], "out", 192),
    "set": (STORE, "s", 192),
    "key": (["&[u8]", "usize"], "", 96),
}
EDIT = ("key: u32,", "key: u32be,")


def exports(name):
    return {name + "_" + op + suffix: (op, ty)
            for op in OPERATIONS for suffix, ty in TYPES[name].items() if op != "key" or name == "entries"}


def instance(op, ty):
    code = ty if ty in ("u16", "u32") else "l" + ty.encode().hex()
    return "slot_" + op + "__pel_" + code


def invalid(root):
    def changed(library, export, old, new):
        files = {}
        for folder in ("slots", library):
            for p in (root / "examples" / folder).glob("*.pel*"):
                if p.suffix in (".pel", ".peli"):
                    files[p.name] = p.read_bytes()
        files["pel.toml"] = (root / "examples" / library / "pel.toml").read_bytes()
        files = LIB["project_files"](files, export)
        text = files["main.pel"].decode()
        require(text.count(old) == 1, "missing replacement in " + export)
        files["main.pel"] = text.replace(old, new).encode()
        return files

    def read(old, new):
        return changed("entries", "keyitem", old, new)

    def insert(old, new):
        return changed("rows", "push16", old, new)

    return {
        "unknown": read("::<Item_Row>", "::<Missing>"),
        "arity": read("::<Item_Row>", "::<Item_Row, Wire>"),
        "scalar_field": read("::<Item_Row>", "::<u32>"),
        "generated": read("slot_key::<Item_Row>", instance("key", "Item_Row")),
        "unaligned": read("at % Item_Row::align() == 0, ", ""),
        "partial": read("at + Item_Row::size()", "at + 15"),
        "mismatch": read("::<Item_Row>", "::<Wire>"),
        "overlap": insert("(s, n, value)", "(s, n, s)"),
        "short": insert("value.len() == u16::size()", "value.len() == 1"),
        "overflow": insert("n * u16::size() <= s.len()", "n <= s.len()"),
        "wrong_size": insert("::<u16>", "::<u32>"),
    }


ENV = {"PEL_OPT": "guided", "PEL_FACTS": "exports"}


def spec(root):
    record = (root / "examples/entries/storage.peli").read_text()
    layouts = ROUND["layout_manifest"](record)["layouts"]
    require([(v["name"], v["size"], v["align"], v["fields"][1]["offset"], v["fields"][1]["order"])
             for v in layouts] == [("Item_Row", 16, 8, 4, "little"), ("Wire", 5, 1, 1, "big")],
            "unexpected storage layouts")
    functions, files = {}, {}
    for name in TYPES:
        app = root / "examples" / name
        for symbol, (op, ty) in exports(name).items():
            export = symbol.removeprefix(name + "_")
            source = app / (export + ".pel")
            project = [*sorted(app.glob("*.peli")), *sorted((root / "examples/slots").glob("*.pel")), root / "lib/copy_from.pel"]
            for path in [source, *project, app / "pel.lib.json", root / "examples/slots/pel.pkg.json"]:
                files[path.relative_to(root).as_posix()] = sha(path)
            texts = [source.read_text().replace("fn " + export + "(", "fn main("), *(p.read_text() for p in project)]
            bodies = {}
            fns, structs, _ = ROUND["read_source"](texts, bodies)
            materialized = ROUND["instances"](bodies, fns, structs)
            key = instance(op, ty)
            require(materialized == ({key} if op == "key" else {key, "copy_from__pel_u8"})
                    and not any("error" in fn for fn in fns.values())
                    and all(fns[key][k] == fns["main"][k] for k in ("params", "requires", "ensures")),
                    "specialized interface differs for " + symbol)
            functions[symbol] = dict(instance=key, size=WIDTH[ty][0], align=WIDTH[ty][1], bodies=sorted(materialized))
    return dict(layouts=layouts, functions=functions, sources=files)


def inventory(app):
    return {app.name + "_" + folder.parent.name: {
        "image": sha(folder / folder.parent.name), "proofs": {p.stem: sha(p) for p in folder.glob("*.holproof")}}
        for folder in sorted(app.glob("build/library-1/*/*/build"))}


def reduce_build(data, app):
    require(data["verified"], "slot build failed")
    return dict(code=data["body_sha256"], work=data["proof_work"], inventory=inventory(app))


def edit(s, app, policy):
    storage = app / "storage.peli"
    original = storage.read_text()
    require(original.count(EDIT[0]) == 1, "missing slot edit")
    storage.write_text(original.replace(*EDIT))
    cmd = [s.pel, "build", "--lib", app, "--jobs", "2"]
    try:
        stale = s.work / "stale.kit"
        s.run(*cmd, "--policy", policy, "-o", stale, env=ENV, reject=STALE, name="reject stale slots")
        require(not stale.exists(), "stale policy produced a kit")
        changed = s.work / "changed.policy"
        s.run(s.pel, "policy", "--lib", app, "--jobs", "2", "-o", changed, env=ENV, name="redraft slots")
        after = json.loads(s.run(*cmd, "--policy", changed, "-o", s.work / "new.kit", "--json",
                                 env=ENV, name="rebuild slots"))
        new = reduce_build(after, app)
    finally:
        storage.write_text(original)
    before = json.loads(s.run(*cmd, "--policy", policy, "-o", s.work / "restore.kit", "--json",
                              env=ENV, name="restore slots"))
    return dict(policy=json.loads(changed.read_bytes()), changed=new, restored=reduce_build(before, app))


def slots(s):
    s.example("slots")
    data = dict(spec=spec(s.share), libraries={}, rejected={})
    for name in TYPES:
        app, kit, policy, built = s.component(name, name, policy=s.share / "hol/clients" / (name + ".policy"), env=ENV)
        info, _, _, _ = record_project(s, app, kit, policy, built, name, name, whole=True, slices=True)
        data["libraries"][name] = info
        if name == "entries":
            data["edit"] = edit(s, app, policy)
    for name, sources in invalid(s.share).items():
        app = s.work / ("bad-slot-" + name)
        app.mkdir()
        for file, raw in sources.items():
            (app / file).write_bytes(raw)
        s.run(s.pel, "build", app, reject=ERRORS[name], name="reject slot " + name,
              env=dict(ENV, PEL_FAST="1", PEL_NO_DIAGNOSE="1"))
        require(not (app / "build/report.json").exists(), "invalid specialization produced a receipt")
        data["rejected"][name] = ERRORS[name]
    return data


def check_edit(data, entries, units):
    changed, restored = data["changed"], data["restored"]
    key = "entries_keyitem"
    other = data["policy"]["exports"]
    require(other.keys() == entries.keys() and {k for k in entries if entries[k] != other[k]} == {key}
            and other[key]["stack_bytes"] == entries[key]["stack_bytes"], "wrong policy invalidation")
    base = {k: dict(proofs=v["proofs"], image=v["image"][1]) for k, v in units.items()}
    require(restored["inventory"] == base and changed["code"][key] != restored["code"][key],
            "layout edit did not restore the original images and proofs")
    hits = []
    for stage in (changed, restored):
        require(stage["code"].keys() == stage["inventory"].keys() == stage["work"].keys() == entries.keys(),
                "incomplete slot edit")
        kept, total = 0, 0
        for symbol, old in base.items():
            item, work = stage["inventory"][symbol], stage["work"][symbol]
            require(item["image"] == stage["code"][symbol] and re.fullmatch("[0-9a-f]{64}", item["image"])
                    and item["proofs"].keys() == old["proofs"].keys()
                    and all(re.fullmatch("[0-9a-f]{64}", x) for x in item["proofs"].values()),
                    "unverified slot edit")
            reused, fresh = map(set, (work["reused"], work["regenerated"]))
            require(reused | fresh == old["proofs"].keys() and not reused & fresh
                    and sorted(reused) == work["reused"] and sorted(fresh) == work["regenerated"]
                    and type(work["bytes"]) is int and work["bytes"] > 0, "wrong slot reuse inventory")
            delta = {k for k in item["proofs"] if item["proofs"][k] != changed["inventory"][symbol]["proofs"][k]}
            if symbol == key:
                if stage is restored:
                    require({instance("key", "Item_Row") + "_code", "program"} <= delta
                            and delta <= fresh, "reused a changed field access")
            else:
                require(item["image"] == old["image"], "layout edited an independent routine")
            kept += len(reused)
            total += len(old["proofs"])
        hits.append([kept, total])
    return hits


def release_slots(root, system, logs):
    info = system["slots"]
    recorded = info["spec"]
    require(recorded == spec(root) and info["libraries"].keys() == TYPES.keys()
            and info["rejected"] == ERRORS and invalid(root).keys() == ERRORS.keys(), "incomplete slot inputs")
    commands = [c for c in system["commands"] if c["phase"] == "slots"]
    expected = [("reject stale slots", STALE), *(("reject slot " + k, v) for k, v in ERRORS.items())]
    require(all(c["status"] == int("rejection" in c) for c in commands)
            and [(c["name"], c["rejection"]) for c in commands if "rejection" in c] == expected,
            "missing slot rejection")
    required = ["redraft slots", "rebuild slots", "restore slots"]
    summaries = {}
    for name in TYPES:
        required.extend(("build " + name, "replay " + name + " functions"))
        lib = info["libraries"][name]
        symbols = exports(name)
        sig = {k: OPERATIONS[op] for k, (op, _) in symbols.items()}
        raw, entries, units, _, evidence = CHECKS["checked_record_proofs"](
            root, lib, name, name, len(symbols), whole=True, slices=True, buffers=sig)
        require(units.keys() == symbols.keys() and lib["translations"] > 0, "missing slot functions")
        for symbol, unit in units.items():
            desc = recorded["functions"][symbol]
            bodies = {"main_body"} | {k + "_body" for k in desc["bodies"]}
            require(unit["bodies"].keys() == bodies and all(
                {k + "_" + part for part in ("body", "face", "code", "shape", "facts")} <= unit["proofs"].keys()
                for k in desc["bodies"]), "incorrect instance dependencies")
        hosts = [p["sha256"] for p in lib["linked"]]
        guests = [(i, g) for i, g in enumerate(system["linux_receivers"]) if g["name"] == name and g.get("phase") == "slots"]
        require({name + "-host", name + "-host-rust"} <= set(system["linux"])
                and sorted(p["platform"] for p in lib["linked"]) == ["linux-arm64"] * 2 + ["macos-arm64"] * 2
                and len(set(hosts)) == 4 and all(re.fullmatch("[0-9a-f]{64}", x) for x in hosts) and len(guests) == 1
                and all(g["phase"] == "slots" and g["images"] == hosts and g["exports"] == len(entries)
                        and g["linked"] == 4 and g["policy_sha256"] == digest(raw)
                        and f"PEL LINUX CHECKED /libraries-{i} 4" in logs.splitlines() for i, g in guests),
                "missing independent slot clients")
        summaries[name] = dict(images=len(entries), links=len(hosts), invocations=len(hosts) * 8192 * len(entries),
                               evidence=evidence, independent=lib["independent"])
        if name == "entries":
            summaries[name]["hits"] = check_edit(info["edit"], entries, units)
    require(all(sum(c["name"] == label and c["status"] == 0 for c in commands) == 1 for label in required),
            "missing slot commands")
    return dict(libraries=summaries, rejections=len(expected))


STALE = "contract differs from policy"
ERRORS = {
    "unknown": "unsupported executable type argument Missing for slot_key",
    "arity": "slot_key expects 1 type argument, got 2",
    "scalar_field": "scalar u32 has no layout member read",
    "generated": "names a generated instance of slot_key",
    "unaligned": "could not show: MOD (at) 8 = 0",
    "partial": "could not show: at + 16 <= sq_len s_s",
    "mismatch": "the postcondition does not follow at the return",
    "overlap": "the same slice is passed as both & and &mut",
    "short": "could not show: sq_len s_value = 2",
    "overflow": "could not show: n * 2 <= sq_len s_s",
    "wrong_size": "could not show: n * 4 <= sq_len s_s",
}
