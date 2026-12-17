import json
from pathlib import Path
import re
import runpy

ROOT = Path(__file__).resolve().parents[1]
RECORD = runpy.run_path(str(ROOT / "hol/fieldcheck.py"))
MUTABLE = runpy.run_path(str(ROOT / "hol/mutablecheck.py"))
SPANS = MUTABLE["spans"]
LIB = runpy.run_path(str(ROOT / "hol/library.py"))
READER = runpy.run_path(str(ROOT / "hol/roundtrip.py"))
require, sha, digest = (RECORD[k] for k in ("require", "sha", "digest"))
EXTENT = "cannot prove a permitted read"
WRONG = "the postcondition does not follow at the return"
BAD = "this is asserted here"
SIGNED = "expected a scalar parameter or constant, got x"
CHANGES = {
    "extend": ("get_code", "Ext (Ldsr 0 3 0 0 10 3 0)", "Ldrb 0 0 10", WRONG),
    "half": ("get_value", "Ldsr 1 3 0 0 10 3 0", "Ldsr 1 1 0 0 10 3 0", WRONG),
    "wide": ("get_temp", "Ldsr 1 1 10 0 10 3 0", "Ldsr 2 1 10 0 10 3 0", EXTENT),
    "endian": ("get_shift", "Ext (Dp1 0 2 0 10)", "Mov 0 10", WRONG),
    "stride": ("get_value", "Movz 12 12", "Movz 12 11", EXTENT),
    "offset": ("get_tick", "Addi 10 10 12", "Addi 10 10 11", EXTENT),
    "byte": ("set_code", "Strb 3 0 10", "Strb 2 0 10", WRONG),
    "store": ("set_delta", "Ldsr 2 0 3 0 10 3 0", "Ldsr 1 0 3 0 10 3 0", WRONG),
    "truncate": ("wrap_temp", "Dp1 0 1 11 3", "Dp1 0 2 11 3", WRONG),
}
INVALID = {
    "below-byte": ("set_code", ", -128 <= x", ", -129 <= x", "range of i8 before assignment"),
    "above-byte": ("set_code", "x < 128", "x <= 128", "range of i8 before assignment"),
    "below-half": ("set_temp", "-32768 <= x", "-32769 <= x", "range of i16 before assignment"),
    "above-half": ("set_value", "x < 32768", "x <= 32768", "range of i16 before assignment"),
    "column": ("get_value", ", col < Batch::count(readings.values)", "", BAD),
    "row": ("set_tick", ",\n        row < Batch::count(readings)", "", BAD),
    "align": ("set_value", "at % Batch::align() == 0, ", "", BAD),
    "tail": ("get_code", "at + Sample::size()", "at + 8", BAD),
    "read": ("set_code", "Sample::write", "let y = Sample::read(data, at, code);\n    Sample::write", EXTENT),
    "adjacent": ("get_delta", "Sample::field(at,delta)", "Sample::field(at,shift)", EXTENT),
    "upper-bits": ("set_code", "0..0", "0..x", SIGNED),
    "signed-base": ("set_temp", "0..0", "Sample::field(x,temp)", SIGNED),
    "signed-index": ("set_value", "0..0", "Batch::field(at,readings.values,row,x)", SIGNED),
    "unsigned": ("set_delta", "at, delta, x);", "at, delta, x as u32);", "i32 and unsigned values require an explicit conversion"),
    "width": ("wrap_temp", "x as i16);", "x as i8);", WRONG),
}


def challenges(folder):
    sources = LIB["inputs"](folder)[2]
    windows = json.loads((folder / "pel.lib.json").read_bytes())["read_windows"]
    for tag, (name, old, new, error) in INVALID.items():
        files = LIB["project_files"](sources, name, windows)
        target = "pel.toml" if old == "0..0" or tag == "adjacent" else "main.pel"
        require(files[target].count(old.encode()) == 1, "missing sample mutation " + tag)
        files[target] = files[target].replace(old.encode(), new.encode())
        yield tag, files, target, error


def reject_source(s, settings):
    hashes = {}
    for tag, files, target, error in challenges(s.share / "examples/samples"):
        path = s.work / ("invalid-" + tag)
        path.mkdir()
        for key, data in files.items():
            (path / key).write_bytes(data)
        s.run(s.pel, "build", path, env=settings, name="samples source " + tag, reject=error)
        require(not (path / "build/report.json").exists(), "receipt survived wrong layout")
        hashes[tag] = sha(path / target)
    return hashes

EDITS = {"endian": "i16le", "signedness": "u16be", "width": "i32be"}
LOCK = "main: ensures (pel_main_ensures) changed"
RECEIPT = "no successful build receipt"


def test_edits(s, settings):
    path = s.work / "edits"
    path.mkdir()
    folder = s.share / "examples/samples"
    storage = path / "storage.peli"
    text = (folder / "storage.peli").read_text()
    storage.write_text(text)
    (path / "pel.toml").write_text('target = "function"\npath = "driver"\nexact = true\n'
                                   'read_windows = ["main.data[Sample::field(at,temp)]"]\n')
    (path / "main.pel").write_text("""pub fn main(data: &[u8], at: usize) -> (r: i32)
    requires at + Sample::size() <= data.len()
    ensures r == Sample::read(data, at, temp) as i32
{
    return Sample::read(data, at, temp) as i32;
}
""")
    lock = path / "approved.lock"
    evidence = {}
    for tag, ty in {"initial": "i16be", **EDITS, "restore": "i16be"}.items():
        storage.write_text(text.replace("i16be", ty))
        if tag != "initial":
            lock.write_bytes(approval)
            if tag in EDITS:
                s.run(s.pel, "build", path, env=settings, name="samples lock " + tag, reject=LOCK)
                s.run(s.pel, "report", path, "--json", env=settings, name="samples stale " + tag, reject=RECEIPT)
                lock.unlink()
        s.run(s.pel, "build", path, env=settings, name="samples edit " + tag)
        if tag == "initial":
            s.run(s.pel, "approve", path, "--all", env=settings, name="samples approve")
            approval = lock.read_bytes()
        build = path / "build"
        evidence[tag] = dict(source=sha(storage), code=(build / "program.bin").read_bytes().hex(),
                             proofs={p.stem: sha(p) for p in build.glob("*.holproof")})
    return evidence

FIELDS = {
    "code": (7, 1),
    "temp": (1, 2),
    "delta": (3, 4),
    "shift": (8, 4),
    "tick": (12, 4),
    "value": (6, 2),
}
SYMBOLS = {"samples_" + op + "_" + field: (op, field)
           for field in FIELDS for op in (("get", "set", "wrap") if field in ("temp", "code") else ("get", "set"))}
FACTS = SPANS["facts"]


def samples(s):
    tag = "samples-test"
    settings = {"PEL_OPT": "guided", "PEL_FACTS": "memory", "PEL_FAST": "1", "PEL_CACHE": str(s.work / "samples-cache")}
    app, _, policy, baseline = s.component("samples", "samples", tag=tag, policy=ROOT / "hol/clients/samples.policy",
                                           env=dict(settings, PEL_FACTS="1"))
    storage = app / "storage.peli"
    layout = json.loads(s.run(s.pel, "layout", storage, "--json", name="samples layout"))
    require(layout == READER["layout_manifest"](storage.read_text()), "layout readers differ")
    original = {"samples_" + name: FACTS(folder) for name, folder in SPANS["guide"]["folders"](app).items()}
    before = SPANS["capture"](app, "samples")
    builds = []
    for step in ("guided", "repeat"):
        kit = s.work / ("samples-" + step + ".kit")
        built = json.loads(s.run(s.pel, "build", "--lib", app, "--policy", policy, "--jobs", "2",
                                 "-o", kit, "--json", name="samples " + step, env=settings))
        require(built["verified"] and built["policy_sha256"] == sha(policy), "unapproved sample build")
        builds.append(dict(code=built["body_sha256"], work=built["proof_work"]))
    data, roots, _, _ = record_project(s, app, kit, policy, dict(code=builds[-1]["code"]), "samples", tag,
                                       whole=True, slices=True)
    imports = {symbol: sorted(set(SPANS["uses"](folder, "main_body"))
                              & {"narrowguard", "signedreads", "windowsteps", "writesteps"}) for symbol, folder in roots.items()}
    return dict(data, layout=layout, builds=builds, baseline=baseline["code"], before=before,
                after=SPANS["capture"](app, "samples"), original=original, imports=imports,
                bounds={name: FACTS(folder) for name, folder in roots.items()}, cases=65536,
                edits=test_edits(s, settings), invalid=reject_source(s, settings),
                changes=RECORD["reject_instructions"](s, roots, "samples", CHANGES))


def expected_window(field):
    start, width = FIELDS[field]
    base = "r 2"
    guard = r" /\ r 2 + 13 <= r 1"
    if field in ("tick", "value"):
        base += " + 12 * r 3"
        guard = r" /\ r 2 + 28 <= r 1 /\ MOD (r 2) 4 = 0 /\ r 3 < 2"
        if field == "value":
            base += " + 2 * r 4"
            guard += r" /\ r 4 < 3"
    return (r"(\(r:num -> num) (h:num -> num) p. r 0 <= p /\ p < r 0 + r 1"
            + rf" /\ r 0 + ({base} + {start}) <= p /\ p < r 0 + ({base} + {start + width})" + guard + ")")


def valid_hash(value):
    return type(value) is str and re.fullmatch("[0-9a-f]{64}", value) and value != "0" * 64


def reads(code):
    widths = SPANS["load_widths"](code)
    signed = []
    for i in range(0, len(code), 4):
        word = int.from_bytes(code[i:i + 4], "little")
        if word & 0xbfe0fc00 == 0x38e06800:
            require(all((word >> shift) & 31 != 31 for shift in (0, 5, 16)), "unsupported signed load register")
            signed.append(1 << (word >> 30))
    return widths, signed


def check_edits(text, edits):
    base = edits["initial"]
    require(edits.keys() == {"initial", "restore", *EDITS} and base == edits["restore"]
            and len({stage["code"] for stage in edits.values()}) == 4, "missing layout invalidation")
    for label, ty in {"initial": "i16be", **EDITS}.items():
        row = edits[label]
        proofs = row["proofs"]
        require(row["source"] == digest(text.replace("i16be", ty).encode())
                and reads(bytes.fromhex(row["code"])) == (([], [2]) if label == "endian" else ([4 if label == "width" else 2], []))
                and proofs.keys() == base["proofs"].keys() and all(map(valid_hash, proofs.values())),
                "wrong signed access after edit")
        if label != "initial":
            require(all(proofs[k] != base["proofs"][k] for k in ("main_ranges", "main_code", "main_body", "main_face", "main_facts", "program"))
                    and (proofs["main_shape"] == base["proofs"]["main_shape"]) == (label != "width")
                    and proofs["vocab_digits"] == base["proofs"]["vocab_digits"], "stale theorem dependency")


def check_builds(data, units):
    require(len(data["builds"]) == 2, "missing repeated sample request")
    hits = []
    for i, stage in enumerate(data["builds"]):
        require(stage["code"] == data["code"] and stage["work"].keys() == units.keys(), "unstable sample build")
        count = 0
        for name, unit in units.items():
            task = stage["work"][name]
            kept, fresh = set(task["reused"]), set(task["regenerated"])
            require(kept | fresh == unit["proofs"].keys() and not kept & fresh
                    and sorted(kept) == task["reused"] and sorted(fresh) == task["regenerated"]
                    and type(task["bytes"]) is int and task["bytes"] > 0, "missing sample proof inventory")
            if i:
                require(not fresh, "unchanged sample was reproved")
            elif SYMBOLS[name][0] != "get":
                require({"main_ranges", "main_code", "main_body", "program"} <= fresh,
                        "reused write after a changed permission")
            count += len(kept)
        hits.append(count)
    return hits


def checked(root, data):
    _, entries, units, _, evidence = RECORD["checked_record_proofs"](
        root, data, "samples", "samples", len(SYMBOLS), whole=True, slices=True)
    text = (root / "examples/samples/storage.peli").read_text()
    require(data["layout"] == READER["layout_manifest"](text) and data["cases"] == 65536
            and entries.keys() == SYMBOLS.keys()
            and all(data[k].keys() == units.keys() for k in ("before", "after", "original", "bounds", "imports", "baseline")),
            "wrong sample layout or coverage")
    check_edits(text, data["edits"])
    hits = check_builds(data, units)
    sizes = [0, 0]
    for symbol, (op, field) in SYMBOLS.items():
        read = op == "get"
        entry = entries[symbol]
        dims = 2 if field == "value" else int(field == "tick")
        params = ["&[u8]" if read else "&mut [u8]", *(["usize"] * (dims + 1))]
        claims = {"pel_main_unique", "program_i32", "program_machine_code", "program_read_code",
                  "program_read_window", "program_sized"}
        if not read:
            params.append("i32")
            claims.add("pel_main_unique_data")
        window = expected_window(field) if read else MUTABLE["EMPTY"]
        require(entry["read_window"] == window and entry["stack_bytes"] == 0 and entry["parameters"] == params
                and entry.get("result", "usize") == ("i32" if read else "usize")
                and entry["output"] == ("" if read else "data") and entry["theorem_sha256"].keys() == claims,
                "wrong sample signature or permission " + symbol)
        a, b = (bytes.fromhex(data[k][symbol]) for k in ("before", "after"))
        require(digest(a) == data["baseline"][symbol] and digest(b) == data["code"][symbol]
                and len(b) == data["functions"][symbol]["bytes"], "unbound sample code")
        sizes[0] += len(a)
        sizes[1] += len(b)
        width = FIELDS[field][1]
        proof = units[symbol]["proofs"].get("main_ranges")
        before, after = data["original"][symbol], data["bounds"][symbol]
        imports = []
        if read:
            fused = field in ("code", "value")
            if fused:
                imports.append("signedreads")
            elif width < 4:
                imports.append("narrowguard")
            imports.append("windowsteps")
            expected = ([], [width]) if fused else ([width], [])
            require(before == after and a == b and reads(b) == expected, "wrong signed read size")
            SPANS["check_certificate"](after, proof, width, window)
        else:
            if width > 1:
                imports.append("writesteps")
            require(reads(a) == reads(b) == ([], []) and MUTABLE["stores"](a) == [(1, 0)] * width and MUTABLE["stores"](b) == [(width, 0)]
                    and len(a) > len(b), "wrong signed store size")
            SPANS["check_certificate"](before, before.get("proof"), None, window)
            MUTABLE["check_permission"](after, proof, before)
        require(data["imports"][symbol] == imports, "incorrect signed access dependency")
    changes, bad = data["changes"], data["invalid"]
    expected = {tag: digest(files[target]) for tag, files, target, _ in challenges(root / "examples/samples")}
    require(changes.keys() == CHANGES.keys() and bad == expected
            and len(set(changes.values())) == len(CHANGES) and all(map(valid_hash, changes.values()))
            and all(map(valid_hash, bad.values())), "missing signed access challenge")
    for label, (op, _, _, _) in CHANGES.items():
        require(changes[label] != units["samples_" + op]["proofs"]["main_code"], "unchanged challenge")
    return dict(policy=data["policy_sha256"], proofs=evidence, exports=len(entries), independent=data["independent"],
                before=sizes[0], after=sizes[1], hits=hits, rejections=len(CHANGES) + len(INVALID) + 2 * len(EDITS))


def release_samples(root, system, logs):
    data = system["samples"]
    result = checked(root, data)
    commands = [c for c in system["commands"] if c["phase"] == "samples"]
    expected = [("samples source " + name, config[-1]) for name, config in INVALID.items()]
    expected.extend(("samples reject " + name, config[-1]) for name, config in CHANGES.items())
    for tag in EDITS:
        expected.extend([("samples lock " + tag, LOCK), ("samples stale " + tag, RECEIPT)])
    require(all(c["status"] == int("rejection" in c) for c in commands)
            and sorted((c["name"], c["rejection"]) for c in commands if "rejection" in c) == sorted(expected),
            "unexpected sample rejection")
    steps = ["build samples-test", "replay samples-test functions", "samples guided", "samples repeat",
             "samples layout", "samples approve", *("samples edit " + k for k in ("initial", *EDITS, "restore")),
             *("samples code " + k for k in CHANGES)]
    require(all(sum(c["name"] == k and c["status"] == 0 for c in commands) == 1 for k in steps),
            "unverified signed field step")
    guests = [(i, r) for i, r in enumerate(system["linux_receivers"]) if r["name"] == "samples" and r["phase"] == "samples"]
    linked = [item["sha256"] for item in data["linked"]]
    require(len(guests) == 1 and {"samples-test-host", "samples-test-host-rust"} <= set(system["linux"])
            and len(set(linked)) == 4 and all(map(valid_hash, linked))
            and sorted(x["platform"] for x in data["linked"]) == ["linux-arm64"] * 2 + ["macos-arm64"] * 2
            and all(r["policy_sha256"] == result["policy"] and r["images"] == linked and r["linked"] == 4
                    and r["exports"] == len(SYMBOLS) and f"PEL LINUX CHECKED /libraries-{i} 4" in logs.splitlines()
                    for i, r in guests), "missing signed field link")
    return result
