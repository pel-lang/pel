import hashlib
from pathlib import Path
import re
import runpy

ROOT = Path(__file__).resolve().parents[1]
RECORD = runpy.run_path(str(ROOT / "hol/fieldcheck.py"))
require, sha = RECORD["require"], RECORD["sha"]
TYPED = {
    "conversions_" + name: ([param], result)
    for param, result, exports in (
        ("usize", "i32", ("extend8", "extend16", "plus8", "minus16", "next8", "prev16")),
        ("usize", "usize", ("bits8", "bits16")),
        ("i32", "usize", ("low8", "low16")),
        ("i32", "i32", ("checked8", "checked16", "bump8", "bump16")),
    ) for name in exports
}
CHANGES = {
    "width": ("extend8", "Bfm 0 0 0 0 0 7", "Bfm 0 0 0 0 0 15"),
    "operand": ("extend16", "Bfm 0 0 0 0 0 15", "Bfm 0 0 0 1 0 15"),
    "offset": ("plus8", "AddI 0 0 0 0 0 1", "AddI 0 0 0 0 0 2"),
    "direction": ("minus16", "AddI 0 1 0 0 0 7", "AddI 0 0 0 0 0 7"),
    "wrap": ("next8", "AddI 0 0 0 0 0 1", "AddI 0 1 0 0 0 1"),
    "update": ("bump16", "AddI 0 0 0 0 0 1", "AddI 0 0 0 0 0 0"),
}
WRONG = "the postcondition does not follow at the return"
BOUNDARY = "i8 and i16 are local values"


def invalid():
    for width in (8, 16):
        half = 1 << (width - 1)
        ty = "i" + str(width)
        fit = "range of " + ty + " before assignment"
        header = "pub fn main(x: i32) -> (r: i32) "
        yield ty + " parameter", f"pub fn main(x: {ty}) -> (r: i32) ensures r == x {{ return x; }}", BOUNDARY
        yield ty + " result", f"pub fn main(x: i32) -> (r: {ty}) ensures r == x {{ return x; }}", BOUNDARY
        yield ty + " unguarded", header + f"ensures r == x {{ let v: {ty} = x; return v; }}", fit
        for label, value in [("upper", half), ("lower", -half - 1)]:
            yield ty + " " + label, header + f"ensures r == {value} {{ let v: {ty} = {value}; return v; }}", fit
        yield ty + " update", header + f"requires -{half} <= x, x < {half} ensures r == x + 1 {{ let mut v: {ty} = x; v = v + 1; return v; }}", fit
        yield ty + " inferred", header + f"ensures r == x {{ let mut v = x as {ty}; v = x; return v; }}", fit
        yield ty + " false cast", header + f"ensures r == x {{ return x as {ty}; }}", WRONG
        yield ty + " promotion", header + f"ensures r == ((x as {ty}) + 1) {{ return ((x as {ty}) + 1) as {ty}; }}", WRONG
    yield "different moduli", "pub fn main(x: usize) -> (r: usize) ensures r == x % 255 { return (x as u8) as usize; }", WRONG
    yield "wrong residue", "pub fn main(x: usize) -> (r: usize) ensures r == (x + 255) % 256 { return (x as u8) as usize; }", WRONG


def test_source(s, settings):
    refused = {}
    for label, text, why in invalid():
        root = s.work / ("incorrect " + label)
        root.mkdir()
        (root / "pel.toml").write_text('target = "function"\npath = "driver"\n')
        (root / "main.pel").write_text(text + "\n")
        s.run(s.pel, "build", root, env=settings, name="conversions source " + label, reject=why)
        require(not (root / "build/report.json").exists(), "wrong signed program has a receipt")
        refused[label] = why
    return refused


def conversions(s):
    tag = "conversions-test"
    settings = {"PEL_OPT": "guided", "PEL_FAST": "1", "PEL_CACHE": str(s.work / "conversions-cache")}
    app, kit, policy, built = s.component("conversions", "conversions", tag=tag,
                                          policy=ROOT / "hol/clients/conversions.policy", env=settings)
    data, roots, _, _ = record_project(s, app, kit, policy, built, "conversions", tag,
                                       whole=True, slices=True, dual=True)
    data["arm"] = {k: (folder / "program.bin").read_bytes().hex() for k, folder in roots.items()}
    data["source"] = test_source(s, settings)
    data["changes"] = RECORD["reject_instructions"](s, roots, "conversions",
                                                     {k: (*v, WRONG) for k, v in CHANGES.items()})
    data["cases"] = 4 * 65536
    return data


def arm_ops(image):
    require(len(image) % 4 == 0 and image.endswith(bytes.fromhex("c0035fd6")), "missing return from conversion")
    source, ops = 0, []
    for at in range(0, len(image) - 4, 4):
        word = int.from_bytes(image[at:at + 4], "little")
        require((word >> 5) & 31 == source and word & 31 < 31, "incorrect scalar input")
        source = word & 31
        opcode = word & ~1023
        if opcode in (0x13001c00, 0x13003c00, 0xd3401c00, 0xd3403c00, 0xd3407c00):
            ops.append(("i" if opcode < 1 << 31 else "u") + str(1 + ((word >> 10) & 63)))
        else:
            require(word & 0xffc00000 in (0x11000000, 0x51000000), "unexpected arithmetic width")
            ops.append(("-" if word & (1 << 30) else "+") + str((word >> 10) & 4095))
    require(source == 0, "wrong result register")
    return ops


def expected_ops():
    result = {}
    for width in ("8", "16"):
        result["extend" + width] = ["i" + width]
        result["bits" + width] = ["i" + width]
        result["low" + width] = ["u" + width]
        result["checked" + width] = ["u32"]
        result["bump" + width] = ["+1"]
    result.update(plus8=["i8", "+1"], minus16=["i16", "-7"], next8=["+1", "i8"], prev16=["-1", "i16"])
    return {"conversions_" + export: ops for export, ops in result.items()}


def checked(root, data):
    _, entries, units, _, evidence = RECORD["checked_record_proofs"](
        root, data, "conversions", "conversions", len(TYPED), whole=True, dual=TYPED)
    shape = expected_ops()
    require(entries.keys() == shape.keys() == data["arm"].keys(), "incomplete scalar exports")
    for symbol, sequence in shape.items():
        raw = bytes.fromhex(data["arm"][symbol])
        require(arm_ops(raw) == sequence and [len(raw), hashlib.sha256(raw).hexdigest()] == units[symbol]["image"],
                "unbound scalar conversion " + symbol)
    require(data["cases"] == 4 * 65536 and data["translations"] >= 1500, "conversion coverage is too small")
    negative = {label: why for label, _, why in invalid()}
    require(negative == data["source"] and CHANGES.keys() == data["changes"].keys()
            and len(set(data["changes"].values())) == len(CHANGES), "missing scalar challenge")
    for label, (name, _, _) in CHANGES.items():
        proof = data["changes"][label]
        require(re.fullmatch("[a-f0-9]{64}", proof) and proof != "0" * 64
                and units["conversions_" + name]["proofs"]["main_code"] != proof, "unmodified conversion code")
    return dict(policy=data["policy_sha256"], proofs=evidence, exports=len(entries), independent=data["independent"],
                rejections=len(negative) + len(CHANGES), arm_bytes=sum(x["image"][0] for x in units.values()),
                x86_bytes=sum(x["x86_image"][0] for x in units.values()))


def release_conversions(root, system, logs):
    data = system["narrow"]
    result = checked(root, data)
    commands = [c for c in system["commands"] if c["phase"] == "narrow"]
    rejected = [("conversions source " + tag, why) for tag, _, why in invalid()]
    rejected.extend(("conversions reject " + tag, WRONG) for tag in CHANGES)
    require(all(c["status"] == int("rejection" in c) for c in commands)
            and sorted((c["name"], c["rejection"]) for c in commands if "rejection" in c) == sorted(rejected),
            "wrong conversion rejections")
    positive = ["build conversions-test", "replay conversions-test functions", *("conversions code " + tag for tag in CHANGES)]
    require(all(sum(c["name"] == k and c["status"] == 0 for c in commands) == 1 for k in positive),
            "missing conversion proof step")
    guests = [(i, r) for i, r in enumerate(system["linux_receivers"]) if r["name"] == "conversions" and r["phase"] == "narrow"]
    linked = [item["sha256"] for item in data["linked"]]
    platforms = [os + "-" + arch for os in ("linux", "macos") for arch in ("arm64", "x86_64")]
    tests = {"conversions-test-" + arch + suffix for arch in ("host", "x86") for suffix in ("", "-rust")}
    require(len(guests) == 1 and tests <= set(system["linux"])
            and len(set(linked)) == 8 and all(re.fullmatch("[a-f0-9]{64}", h) and h != "0" * 64 for h in linked)
            and sorted(x["platform"] for x in data["linked"]) == sorted(platforms * 2)
            and all(r["policy_sha256"] == result["policy"] and r["images"] == linked and r["linked"] == 8
                    and r["exports"] == result["exports"] and f"PEL LINUX CHECKED /libraries-{i} 8" in logs.splitlines()
                    for i, r in guests), "incomplete conversion replay")
    return result
