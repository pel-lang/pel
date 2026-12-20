import hashlib
import json
from pathlib import Path
import re
import runpy
import shutil

ROOT = Path(__file__).resolve().parents[1]
library = runpy.run_path(str(ROOT / "hol/library.py"))
reader = runpy.run_path(str(ROOT / "hol/roundtrip.py"))
layout_manifest = reader["layout_manifest"]
No = reader["No"]
require = runpy.run_path(str(ROOT / "hol/loopbudget.py"))["require"]
INVALID = {
    "recursive": ("layout R { xs: [R; 4] }", "recursive layout R"),
    "cycle": ("layout R { x: T } layout T { xs: [R; 4] }", "unsupported field type T"),
    "alignment": ("layout R align(32) { b: u8 } layout T align(16) { v: R }", "at least 32-byte alignment"),
    "overflow": ("layout R { b: u64, c: u8 } layout T { xs: [R; 1152921504606846976] }", "exceeds the address space"),
}


def invalid_programs(folder):
    sources = library["inputs"](folder)[2]
    windows = json.loads((folder / "pel.lib.json").read_bytes())["read_windows"]
    cases = [
        ("outer", "main.pel", "row < Series::count(points), ", ""),
        ("inner", "main.pel", ", col < Series::count(points.values)", ""),
        ("alignment", "main.pel", "at % Series::align() == 0, ", ""),
        ("extent", "main.pel", "at + Series::size()", "at + Point::size()"),
        ("aggregate", "main.pel", "points.values, row, col", "points, row"),
        ("missing", "main.pel", "points.values, row, col", "points.values, row"),
        ("scalar", "main.pel", "points.values, row, col", "points.kind, row, col"),
        ("path", "main.pel", "points.values", "points.values.missing"),
        ("arity", "pel.toml", "points.values,row,col", "points.values,row"),
        ("swapped", "pel.toml", "points.values,row,col", "points.values,col,row"),
        ("wrong", "pel.toml", "points.values,row,col", "points.kind,row"),
        ("overflow", "pel.toml", "points.values,row,col", "points.values,18446744073709551615,col"),
        ("padding", "main.pel", "Series::read(data, at, points.values, row, col)", "data[at + 5] as usize"),
        ("neighbor", "main.pel", "points.values, row, col", "points.kind, row"),
        ("store", "main.pel", "Series::write", "let unused = Series::read(data, at, points.values, row, col);\n    Series::write"),
    ]
    for name, target, old, new in cases:
        export = "set_value" if name == "store" else "get_value"
        files = library["project_files"](sources, export, windows)
        require(old.encode() in files[target], "mutation missing " + name)
        files[target] = files[target].replace(old.encode(), new.encode())
        yield name, files
    for name, at, i, j, length in (
        ("outer_raw", 0, 4, 0, 80), ("inner_raw", 0, 0, 3, 80),
        ("base_raw", 1, 0, 0, 81), ("short_raw", 0, 0, 0, 11),
    ):
        pos = at + 16*i + 2*j + 10
        files = library["project_files"](sources, "get_value", windows)
        files["main.pel"] = f"""pub fn main(data: &[u8], at: usize, row: usize, col: usize) -> (r: usize)
    requires at == {at}, row == {i}, col == {j}, data.len() == {length}
    ensures r == data[{pos}] as usize
{{
    return data[{pos}] as usize;
}}
""".encode()
        yield name, files


CONTROL = ("padding", "neighbor", "store", "outer_raw", "inner_raw", "base_raw", "short_raw")
REJECT = {
    **dict.fromkeys(("outer", "inner", "alignment", "extent"), "this is assert"),
    "aggregate": "Series.points needs a scalar field",
    "missing": "array field Series.points.values needs an index",
    "scalar": "expected ), found ,",
    "path": "Point.values is a scalar field",
    "arity": "Series.points.values needs 2 indices",
    "overflow": "index 18446744073709551615 outside Series.points.values",
    **dict.fromkeys(("swapped", "wrong", *CONTROL), "cannot prove a permitted read"),
}
LOCK = {
    "layout lock": "main.read_window changed",
    "stale receipt": "no successful build receipt",
    "moved field": "cannot prove a permitted read",
}


def manifest_cases(folder):
    yield "library", (folder / "storage.peli").read_text()
    for a in ("packed L", "L", "L align(32)"):
        for b in ("packed M", "M"):
            for n in (1, 3, 257):
                yield f"{a}-{b}-{n}".replace(" ", ""), (
                    f"layout {a} {{ pad: u8, v: [u32be; 3], c: u8 }}\n"
                    f"layout {b} {{ x: u8, t: [L; {n}], z: u16 }}\n"
                    "layout N { m: M, v: [M; 2], y: u16le }\n")


def digest(data):
    return hashlib.sha256(data).hexdigest()


def fingerprint(layout):
    return digest(json.dumps(layout, sort_keys=True, separators=(",", ":")).encode())


MODES = ("values", "values", "registers", "values")
MIXED = {
    "old pack": ("proofs/nested_get_value.pack", "macos-arm64/libnested.a"),
    "old archive": ("linux-arm64/libnested.a", "linux-arm64/libnested.a"),
}


def variant(s, regular, original, policy):
    app = s.work / "nestedlib"
    counts = []
    for i, mode in enumerate(MODES):
        kit = s.work / ("mode-" + str(i))
        result = json.loads(s.run(s.pel, "build", "--lib", app, "--policy", policy, "-o", kit,
                                  "--jobs", "2", "--json", name=f"nested {mode} {i}", env={"PEL_OPT": mode}))
        require(result["verified"] is True and result["policy_sha256"] == regular["policy_sha256"]
                and set(result["staged_approvals"].values()) == {"retained"}, "mode changed approval")
        counts.append(dict(mode=mode, code=result["body_sha256"], work=result["proof_work"]))
    built = dict(code=result["body_sha256"])
    verified, _, _, _ = record_project(s, app, kit, policy, built, "nested", "nested-values", whole=True, slices=True)
    for name, (file, artifact) in MIXED.items():
        mixed = s.work / name.replace(" ", "-")
        if file.startswith("proofs/"):
            shutil.copytree(kit / "proofs", mixed / "proofs")
            shutil.copy2(original / file, mixed / file)
            s.run(s.verifier, "--assemble-library", mixed, "--policy", policy, env={"PATH": "/no-tools"},
                  name="nested mixed proof control")
            shutil.copy2(kit / artifact, mixed / artifact)
        else:
            shutil.copytree(kit, mixed)
            shutil.copy2(original / file, mixed / file)
        reason = "library artifact differs: " + artifact
        rejected = json.loads(s.run(s.verifier, "--library", mixed, "--policy", policy, "--json",
                                    env={"PATH": "/no-tools"}, reject=reason, name="nested " + name))
        require(rejected["verified"] is False and rejected["error"] == reason, "wrong rejection for " + name)
    return verified, counts


def nested(s):
    folder = s.share / "examples/nested"
    report, _, original, policy = record_library(s, "nested", "nested", whole=True, slices=True, mode="registers")
    values, modes = variant(s, report, original, policy)
    layouts, invalid, controls = {}, {}, {}
    for tag, source in manifest_cases(folder):
        file = s.work / (tag + ".peli")
        file.write_text(source)
        actual = json.loads(s.run(s.pel, "layout", file, "--json", name="nested layout " + tag))
        require(actual == layout_manifest(source), "independent layout mismatch " + tag)
        layouts[tag] = fingerprint(actual)
    for tag, (source, error) in INVALID.items():
        file = s.work / (tag + ".peli")
        file.write_text(source)
        s.run(s.pel, "layout", file, "--json", name="nested invalid " + tag, reject=error)
        try:
            layout_manifest(source)
        except No:
            invalid[tag] = error
        else:
            raise ValueError("independent reader accepted " + tag)
    fast = {"PEL_FAST": "1", "PEL_NO_DIAGNOSE": "1"}
    for tag, files in invalid_programs(folder):
        path = s.work / ("bad-" + tag)
        path.mkdir()
        for name, data in files.items():
            (path / name).write_bytes(data)
        manifest = path / "pel.toml"
        if tag in CONTROL:
            manifest.write_bytes(files["pel.toml"].split(b"read_windows")[0])
            s.run(s.pel, "build", path, name="nested control " + tag, env=fast)
            controls[tag] = digest((path / "build/program.bin").read_bytes())
            manifest.write_bytes(files["pel.toml"])
        s.run(s.pel, "build", path, name="nested reject " + tag, reject=REJECT[tag], env=fast)
    path = s.work / "stale"
    path.mkdir()
    storage = path / "storage.peli"
    text = (folder / "storage.peli").read_text()
    storage.write_text(text)
    (path / "pel.toml").write_text('path = "driver"\nexact = true\ntarget = "function"\n'
                                  'read_windows = ["main.data[Series::field(0,points.values,0,0)]"]\n')
    (path / "main.pel").write_text("""pub fn main(data: &[u8]) -> (r: usize)
    requires 80 <= data.len()
    ensures r == data[10] as usize
{
    return data[10] as usize;
}
""")
    s.run(s.pel, "build", path, name="nested exact field", env=fast)
    s.run(s.pel, "approve", path, "--all", name="nested approve")
    s.run(s.pel, "build", path, name="nested locked field", env=fast)
    storage.write_text(text.replace("values:", "aux: u16, values:"))
    s.run(s.pel, "build", path, name="nested layout lock", env=fast, reject=LOCK["layout lock"])
    s.run(s.pel, "report", path, "--json", name="nested stale receipt", reject=LOCK["stale receipt"])
    (path / "approved.lock").unlink()
    s.run(s.pel, "build", path, name="nested moved field", env=fast, reject=LOCK["moved field"])
    return dict(report, values=values, modes=modes, layouts=layouts, invalid=invalid, controls=controls, c_cases=16384, rust_cases=16384)


def expected_windows():
    start = r"(\(r:num -> num) (h:num -> num) p. r 0 <= p /\ p < r 0 + r 1 /\ r 0 + "
    tail = r" <= p /\ p < r 0 + "
    fields = {
        "value": ("r 2 + 16 * r 3 + 2 * r 4", 10, 2),
        "kind": ("r 2 + 80 * r 3 + 16 * r 4", 16, 1),
        "id": ("r 2 + 9 * r 3", 2, 4),
    }
    guards = {
        "value": r" /\ r 2 + 80 <= r 1 /\ MOD (r 2) 8 = 0 /\ r 3 < 4 /\ r 4 < 3",
        "kind": r" /\ r 2 + 176 <= r 1 /\ MOD (r 2) 8 = 0 /\ r 3 < 2 /\ r 4 < 4",
        "id": r" /\ r 2 + 32 <= r 1 /\ r 3 < 3",
    }
    for name, (address, offset, width) in fields.items():
        yield "nested_get_" + name, start + f"({address} + {offset})" + tail + f"({address} + {offset + width}){guards[name]})"
        yield "nested_set_" + name, start + "0" + tail + "0)"


def release_nested(root, system, logs):
    data = system["nested"]
    check = runpy.run_path(str(root / "hol/fieldcheck.py"))["checked_record_proofs"]
    _, entries, units, sizes, evidence = check(root, data, "nested", "nested", 6, whole=True, slices=True)
    require({name: e["read_window"] for name, e in entries.items()} == dict(expected_windows()),
            "unexpected nested field read window")
    for name, entry in entries.items():
        write = name.startswith("nested_set_")
        args = ["&mut [u8]" if write else "&[u8]"] + ["usize"] * (2 + int(not name.endswith("_id")) + int(write))
        require(entry["parameters"] == args and entry["output"] == ("data" if write else "")
                and entry["axioms"] == ["eta", "infinity", "select"], "unexpected nested field interface")
    cases = manifest_cases(root / "examples/nested")
    require(data["layouts"] == {k: fingerprint(layout_manifest(source)) for k, source in cases}
            and data["invalid"] == {tag: why for tag, (_, why) in INVALID.items()}, "different nested layouts")
    require(data["translations"] >= 900 and data["c_cases"] == data["rust_cases"] == 16384, "incomplete nested client or contract checks")
    commands = [c for c in system["commands"] if c["phase"] == "nested"]
    expected = [("nested invalid " + k, reason) for k, (_, reason) in INVALID.items()]
    expected.extend(("nested reject " + name, why) for name, why in REJECT.items())
    expected.extend(("nested " + name, why) for name, why in LOCK.items())
    expected.extend(("nested " + key, "library artifact differs: " + file) for key, (_, file) in MIXED.items())
    rejected = [(c["name"], c["rejection"]) for c in commands if "rejection" in c]
    positive = ["nested layout " + key for key in data["layouts"]] + ["nested control " + key for key in CONTROL]
    positive.extend(["nested exact field", "nested approve", "nested locked field"])
    positive.extend(f"nested {mode} {i}" for i, mode in enumerate(MODES))
    require(sorted(rejected) == sorted(expected) and all(c["status"] == int("rejection" in c) for c in commands)
            and all(sum(c["name"] == key for c in commands) == 1 for key in positive), "incomplete nested controls")
    controls = set(data["controls"].values())
    values = data["values"]
    _, _, optimized, _, optimized_proof = check(root, values, "nested", "nested", 6, whole=True, slices=True)
    require(data["translations"] == values["translations"] and evidence != optimized_proof, "missing optimized proofs")
    changed = {k for k in entries if units[k]["image"] != optimized[k]["image"]}
    require(len(changed) >= 4 and "nested_get_value" in changed
            and all(optimized[k]["image"][0] < units[k]["image"][0] for k in changed),
            "expected smaller accessors")
    for key in entries:
        a, b = units[key]["proofs"], optimized[key]["proofs"]
        require(a.keys() == b.keys()
                and all(a[part] == b[part] for part in ("main_face", "main_shape", "vocab_digits"))
                and all((a[part] != b[part]) == (key in changed) for part in ("main_body", "main_code", "program")),
                "different data or stale proofs for " + key)
    require([row["mode"] for row in data["modes"]] == list(MODES), "missing optimization switches")
    previous = data
    hits = []
    for row in data["modes"]:
        chosen = data if row["mode"] == "registers" else values
        require(row["code"] == chosen["code"] and row["work"].keys() == entries.keys(), "wrong cached machine code")
        count = 0
        for key, work in row["work"].items():
            fresh = {"main_body", "main_code", "main_facts", "program"} if chosen["code"][key] != previous["code"][key] else set()
            require(work["regenerated"] == sorted(fresh) and work["reused"] == sorted(units[key]["proofs"].keys() - fresh)
                    and type(work["bytes"]) is int and work["bytes"] > 0, "stale proof reuse for " + key)
            count += len(work["reused"])
        hits.append(count)
        previous = chosen
    require(data["controls"].keys() == set(CONTROL) and len(controls) == len(CONTROL)
            and all(re.fullmatch("[a-f0-9]{64}", h) and h != "0"*64 for h in controls), "missing nested control")
    guests = [(i, r) for i, r in enumerate(system["linux_receivers"]) if r["name"] == "nested" and r["phase"] == "nested"]
    require(len(guests) == 2, "incomplete nested Linux receivers")
    hashes = set()
    for version, tag in ((data, "nested"), (values, "nested-values")):
        linked = [item["sha256"] for item in version["linked"]]
        require(not controls.intersection(version["code"].values()) and len(set(linked)) == 4
                and not hashes.intersection(linked)
                and all(re.fullmatch("[a-f0-9]{64}", h) and h != "0"*64 for h in linked)
                and sorted(item["platform"] for item in version["linked"]) == ["linux-arm64"]*2 + ["macos-arm64"]*2,
                "missing nested host images")
        hashes.update(linked)
        require({tag + "-host", tag + "-host-rust"} <= set(system["linux"])
                and any(r["phase"] == "nested" and r["policy_sha256"] == version["policy_sha256"]
                        and r["exports"] == len(entries) and r["linked"] == 4 and r["images"] == linked
                        and f"PEL LINUX CHECKED /libraries-{i} 4" in logs.splitlines() for i, r in guests),
                "incomplete nested Linux receiver " + tag)
    return dict(exports=len(entries), policy_sha256=data["policy_sha256"], layouts=len(data["layouts"]),
                translations=data["translations"], proof_sha256=evidence, body_bytes=sum(sizes.values()),
                bytes=sum(unit["image"][0] for unit in units.values()), independent=data["independent"],
                optimized_bytes=sum(unit["image"][0] for unit in optimized.values()), reuse=hits,
                optimized_proof_sha256=optimized_proof, optimized_independent=values["independent"],
                linked=len(hashes), rejected=len(rejected), calls=len(hashes)*data["c_cases"]*len(entries))
