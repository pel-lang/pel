from pathlib import Path
import hashlib
import json
import re
import runpy

ROOT = Path(__file__).resolve().parents[1]
nested = runpy.run_path(str(ROOT / "hol/nestedcheck.py"))
layout_manifest, No, require = (nested[k] for k in ("layout_manifest", "No", "require"))
fingerprint = nested["fingerprint"]
INVALID = {
    "empty": ("layout R tagged(k) {}", "empty layout R"),
    "repeated": ("layout R tagged(k) { x: u8 = 1, y: u16 = 2 - 1 }", "duplicate tag 1"),
    "collision": ("layout R tagged(k) { k: u8 = 7 }", "duplicate field R.k"),
    "negative": ("layout R tagged(k) { x: u8 = -1 }", "needs a byte constant"),
    "too large": ("layout R tagged(k) { x: u8 = 256 }", "needs a byte constant"),
    "no tag": ("layout R tagged(k) { x: u8 }", "expected ="),
    "overflow": ("layout R tagged(k) { x: [u8; 18446744073709551615] = 17 }", "exceeds the address space"),
    "padding": ("layout R tagged(k) { x: [u8; 18446744073709551611] = 0, y: u32 = 1 }", "exceeds the address space"),
}
CONTROL = ("early", "incorrect", "padding", "sibling", "nested", "writer")
REJECT = {
    **dict.fromkeys(CONTROL, "cannot prove a permitted read"),
    **dict.fromkeys(("inactive", "wrong tag", "store"), "active tag of Choice.count"),
    "missing parent": "active tag of Event.details.address",
    "narrow": "value range of Choice.count",
    "partial": "requires a scalar variant",
    "tag write": "use init to change the tag",
    "not variant": "is not a variant",
    "switch": "use init to change the tag",
    **dict.fromkeys(("mutating", "setter"), "use a separate statement for calls and access to a mutable variant"),
}
LOCK = {
    "changed tag": "main.read_window changed",
    "expired": "no successful build receipt",
    "mismatch": "cannot prove a permitted read",
}


def cases(folder):
    yield "library", (folder / "storage.peli").read_text()
    for kind, head in (("packed", "packed R"), ("over", "R align(32)"), ("natural", "R")):
        for n in (1, 2, 5, 7, 16, 31, 32, 33, 257):
            yield kind + str(n), (f"layout Payload align(16) {{ kind: u16be, id: [u32; {n}] }}\n"
                                  f"layout {head} tagged(key) {{ none: u8 = 0, part: Payload = 1, raw: [u8; {n}] = 255 }}\n"
                                  "layout Page { len: u16, items: [R; 3] }\n")


def raw(tag, byte):
    return f"""pub fn main(data: &[u8]) -> (r: usize)
    requires 8 <= data.len()
    ensures data[0] as usize == {tag} ==> r == data[{byte}] as usize,
        data[0] as usize != {tag} ==> r == 256
{{
    if data[0] as usize == {tag} {{
        return data[{byte}] as usize;
    }}
    return 256;
}}
"""


def project(storage, source, window=None):
    manifest = 'path = "driver"\nexact = true\ntarget = "function"\n'
    if window:
        manifest += 'read_windows = ["main.data[' + window + ']"]\n'
    return {"storage.peli": storage, "pel.toml": manifest, "main.pel": source}


def invalid_programs(storage):
    win = "Choice::field(0,count)"
    def getter(name, expr, length=8, window=win):
        src = f"pub fn main(data: &[u8]) -> (r: usize) requires {length} <= data.len() ensures r == {expr} {{ return {expr}; }}\n"
        return name, project(storage, src, window)

    yield getter("early", "data[4] as usize")
    yield "incorrect", project(storage, raw(42, 4), win)
    yield "padding", project(storage, raw(7, 2), win)
    yield "sibling", project(storage, raw(7, 6), win)
    yield getter("nested", "data[1] as usize", 9, "Event::field(0,details.status)")
    yield getter("inactive", "Choice::read(data, 0, count)", window=None)
    yield getter("not variant", "Choice::tag(kind)", window=None)
    wrong = raw(42, 4).replace("data[4] as usize", "Choice::read(data, 0, count)")
    yield "wrong tag", project(storage, wrong)
    for key, statement in (
        ("tag write", "Choice::write(data, 0, kind, 42);"),
        ("switch", "Event::write(data, 0, details.kind, 42);"),
        ("partial", "Choice::init(data, 0, code, 0, 13);"),
        ("store", "Choice::write(data, 0, count, 13);"),
        ("missing parent", "Event::init(data, 0, details.address, 1);"),
        ("narrow", "Choice::init(data, 0, count, 65536);"),
    ):
        yield key, project(storage, f"pub fn main(data: &mut [u8]) -> (r: usize) requires 9 <= data.len() ensures r == 0 free data {{ {statement} return 0; }}\n")
    for name, statement in (
        ("mutating", "return change(data) + Choice::read(data, 0, count);"),
        ("setter", "Choice::write(data, 0, count, change(data)); return 1;"),
    ):
        yield name, project(storage, f"""fn change(data: &mut [u8]) -> (r: usize)
    requires 8 <= data.len()
    ensures r == 1, data == Choice::initialized(old(data), 0, address, 0)
{{
    Choice::init(data, 0, address, 0);
    return 1;
}}

pub fn main(data: &mut [u8]) -> (r: usize)
    requires 8 <= data.len(), Choice::read(data, 0, kind) == Choice::tag(count)
    ensures r <= 65536
    free data
{{
    {statement}
}}
""")
    yield "writer", project(storage, """pub fn main(data: &mut [u8]) -> (r: usize)
    requires 8 <= data.len()
    ensures r == old(data)[0] as usize, data == Choice::initialized(old(data), 0, count, 3)
{
    let prior = data[0] as usize;
    Choice::init(data, 0, count, 3);
    return prior;
}
""", "0..0")


def put(path, files):
    path.mkdir()
    for key, value in files.items():
        (path / key).write_text(value)


def checks(s, folder):
    layouts, invalid, controls = {}, {}, {}
    for tag, source in cases(folder):
        path = s.work / (tag + ".peli")
        path.write_text(source)
        record = json.loads(s.run(s.pel, "layout", path, "--json", name="variants layout " + tag))
        require(record == layout_manifest(source) and record["schema"] == "pel-layout-2", "variant layout mismatch " + tag)
        layouts[tag] = fingerprint(record)
    for tag, (source, error) in INVALID.items():
        path = s.work / (tag + ".peli")
        path.write_text(source)
        s.run(s.pel, "layout", path, "--json", name="variants invalid " + tag, reject=error)
        try:
            layout_manifest(source)
        except No:
            invalid[tag] = error
        else:
            raise ValueError("independent reader accepted variant " + tag)
    fast = {"PEL_FAST": "1", "PEL_NO_DIAGNOSE": "1"}
    text = (folder / "storage.peli").read_text()
    for tag, files in invalid_programs(text):
        path = s.work / ("bad-" + tag.replace(" ", "-"))
        put(path, files)
        if tag in CONTROL:
            policy = path / "pel.toml"
            policy.write_text(files["pel.toml"].split("read_windows")[0])
            s.run(s.pel, "build", path, env=fast, name="variants control " + tag)
            controls[tag] = hashlib.sha256((path / "build/program.bin").read_bytes()).hexdigest()
            policy.write_text(files["pel.toml"])
        s.run(s.pel, "build", path, env=fast, name="variants reject " + tag, reject=REJECT[tag])
    path = s.work / "changes"
    put(path, project(text, raw(7, 4), "Choice::field(0,count)"))
    s.run(s.pel, "build", path, name="variants matched", env=fast)
    s.run(s.pel, "approve", path, "--all", name="variants approve")
    s.run(s.pel, "build", path, name="variants retained", env=fast)
    (path / "storage.peli").write_text(text.replace("count: u16le = 7", "count: u16le = 8"))
    s.run(s.pel, "build", path, name="variants changed tag", env=fast, reject=LOCK["changed tag"])
    s.run(s.pel, "report", path, "--json", name="variants expired", reject=LOCK["expired"])
    (path / "approved.lock").unlink()
    s.run(s.pel, "build", path, name="variants mismatch", env=fast, reject=LOCK["mismatch"])
    return dict(layouts=layouts, invalid=invalid, controls=controls)


def variants(s):
    report, _, _, _ = record_library(s, "variants", "variants", whole=True, slices=True, mode="values")
    return dict(report, **checks(s, s.share / "examples/variants"), c_cases=65536, rust_cases=65536)


def expected_windows():
    base = r"(\(r:num -> num) (h:num -> num) p. r 0 <= p /\ p < r 0 + r 1 /\ "
    no_reads = base + r"r 0 + 0 <= p /\ p < r 0 + 0)"
    return {
        "variants_count": base + (r"(p = r 0 + r 2 \/ h (r 0 + r 2) = 7 /\ r 0 + (r 2 + 4) <= p /\ p < r 0 + (r 2 + 6))"
                                  r" /\ r 2 + 8 <= r 1 /\ MOD (r 2) 4 = 0)"),
        "variants_code": base + (r"(p = r 0 + (r 2 + 8 * r 3 + 4) \/ h (r 0 + (r 2 + 8 * r 3 + 4)) = 255"
                                 r" /\ r 0 + (r 2 + 8 * r 3 + r 4 + 8) <= p /\ p < r 0 + (r 2 + 8 * r 3 + r 4 + 9))"
                                 r" /\ r 2 + 32 <= r 1 /\ MOD (r 2) 4 = 0 /\ r 3 < 3 /\ r 4 < 3)"),
        "variants_status": base + (r"(p = r 0 + r 2 \/ h (r 0 + r 2) = 2 /\ (p = r 0 + (r 2 + 1)"
                                   r" \/ h (r 0 + (r 2 + 1)) = 0 /\ r 0 + (r 2 + 5) <= p /\ p < r 0 + (r 2 + 6)))"
                                   r" /\ r 2 + 9 <= r 1)"),
        "variants_assign": no_reads,
        "variants_select": no_reads,
        "variants_set_count": no_reads,
    }


def release_variants(root, system, logs):
    data = system["variants"]
    check = runpy.run_path(str(root / "hol/fieldcheck.py"))["checked_record_proofs"]
    _, entries, units, sizes, evidence = check(root, data, "variants", "variants", 6, whole=True, slices=True)
    require({k: v["read_window"] for k, v in entries.items()} == expected_windows(), "wrong discriminated read permissions")
    for name, entry in entries.items():
        write = name in ("variants_assign", "variants_select", "variants_set_count")
        params = ["&mut [u8]" if write else "&[u8]"] + ["usize"] * (3 if name == "variants_code" else 1 + int(write))
        require(entry["parameters"] == params and entry["output"] == ("data" if write else "")
                and entry["axioms"] == ["eta", "infinity", "select"], "unexpected variant signature or assumptions")
    require(data["layouts"] == {k: fingerprint(layout_manifest(text)) for k, text in cases(root / "examples/variants")}
            and data["invalid"] == {k: reason for k, (_, reason) in INVALID.items()}, "variant layouts differ")
    require(data["translations"] >= 900 and data["c_cases"] == data["rust_cases"] == 65536,
            "missing translation or variant client tests")
    commands = [c for c in system["commands"] if c["phase"] == "variants"]
    rejected = [(c["name"], c["rejection"]) for c in commands if "rejection" in c]
    expected = [("variants invalid " + k, reason) for k, (_, reason) in INVALID.items()]
    expected.extend(("variants reject " + key, reason) for key, reason in REJECT.items())
    expected.extend(("variants " + name, reason) for name, reason in LOCK.items())
    positive = ["variants " + k for k in ("matched", "approve", "retained")]
    positive.extend("variants layout " + key for key in data["layouts"])
    positive.extend("variants control " + key for key in CONTROL)
    positive.extend(["policy variantslib", "build variantslib", "rust", "native"])
    require(sorted(rejected) == sorted(expected) and all(c["status"] == int("rejection" in c) for c in commands)
            and all(sum(c["name"] == key for c in commands) == 1 for key in positive), "incomplete variant checks")
    controls = set(data["controls"].values())
    linked = [r["sha256"] for r in data["linked"]]
    require(set(data["controls"]) == set(CONTROL) and len(controls) == len(CONTROL)
            and not controls.intersection(data["code"].values()) and len(set(linked)) == len(linked) == 4
            and sorted(row["platform"] for row in data["linked"]) == ["linux-arm64"]*2 + ["macos-arm64"]*2
            and all(re.fullmatch("[0-9a-f]{64}", h) and h != "0"*64 for h in controls.union(linked)), "missing variant images")
    receivers = [(i, r) for i, r in enumerate(system["linux_receivers"]) if r["name"] == "variants" and r["phase"] == "variants"]
    require(len(receivers) == 1 and {"variants-host", "variants-host-rust"} <= set(system["linux"])
            and all(r["phase"] == "variants" and r["policy_sha256"] == data["policy_sha256"] and r["exports"] == len(entries)
                    and r["linked"] == 4 and r["images"] == linked and f"PEL LINUX CHECKED /libraries-{i} 4" in logs.splitlines()
                    for i, r in receivers), "missing Linux variant replay")
    return dict(exports=len(entries), layouts=len(data["layouts"]), policy_sha256=data["policy_sha256"],
                translations=data["translations"], proof_sha256=evidence, body_bytes=sum(sizes.values()),
                bytes=sum(u["image"][0] for u in units.values()), independent=data["independent"],
                linked=len(linked), rejected=len(rejected), calls=9*len(linked)*data["c_cases"])
