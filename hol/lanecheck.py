import json
import re
import runpy
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OPS = {"first_zero": "scanlib", "common_prefix": "scanlib", "first_zero_from": "probes", "common_nonzero": "probes"}


def sources(root, name="probes"):
    base = root / "examples/probes"
    config = json.loads((base / "pel.lib.json").read_bytes())
    config.update(name=name, exports=list(OPS))
    files = {op + ".pel": (root / "examples" / project / (op + ".pel")).read_bytes() for op, project in OPS.items()}
    files["pel.toml"] = (base / "pel.toml").read_bytes()
    files["pel.lib.json"] = (json.dumps(config, indent=2) + "\n").encode()
    files["pel.toml"] = b'path = "driver"\nexact = true\n'
    return files


guide = runpy.run_path(str(ROOT / "hol/guidancecheck.py"))
require, digest, sha, folders, uses = (guide[k] for k in ("require", "digest", "sha", "folders", "uses"))
SWITCHES = ("lanes", "lanes", "scalar", "lanes")
PARAMETERS = dict(first_zero=["&[u8]"], common_prefix=["&[u8]", "&[u8]"], first_zero_from=["&[u8]", "usize"],
                  common_nonzero=["&[u8]", "&[u8]"])
BOUNDS = "a condition is not provable"
INVARIANT = "is not shown again when the code comes back to it"
CHANGES = {
    "guard": ("first_zero", "Movz 13 16", "Movz 13 15", INVARIANT),
    "limit": ("first_zero", "Subi 12 1 16", "Subi 12 1 15", INVARIANT),
    "block": ("first_zero", "Cmp 12 4", "Cmp 1 4", BOUNDS),
    "phase": ("first_zero", "Blo 40", "Blo 4", INVARIANT),
    "skip": ("first_zero", "Addi 4 4 16", "Addi 4 4 17", INVARIANT),
    "tail": ("first_zero", "Cbz 13 12", "Cbz 13 8", INVARIANT),
    "address": ("first_zero", "Vldr 16 0 0 4", "Vldr 16 0 1 4", "symex: no piece at"),
    "equality": ("common_prefix", "Vceq 0 0 1", "Vceq 0 0 0", INVARIANT),
    "combined": ("common_nonzero", "Vmin 6 0 5", "Vmin 6 5 5", INVARIANT),
    "second": ("common_prefix", "Csel 1 0 0 12 3 1 2", "Csel 1 0 0 12 1 3 2", INVARIANT),
}


def capture(app):
    return {"probes_" + op: (folder / "program.bin").read_bytes().hex() for op, folder in folders(app).items()}


def challenges(s, roots):
    records = {}
    for tag, (op, old, new, why) in CHANGES.items():
        folder = roots["probes_" + op]
        path = s.work / ("lanes-" + tag)
        path.mkdir()
        lib = path / "main_code.lib"
        text = (folder / "main_code.thy").read_text()
        require(text.count(old) == 1, "wrong mutation site " + tag)
        (path / "main_code.thy").write_text(text.replace(old, new))
        for key in ("main_code", "main_body"):
            deps = (folder / (key + ".uses")).read_text().splitlines()
            args = [a for p in deps for a in ("--use", lib if Path(p).name == "main_code.lib" else p)]
            if key == "main_code":
                s.run(s.bin / "pel-prover", *args, "--save", lib, path / "main_code.thy",
                      "--export", path / "main_code.holproof", name="lane code " + tag)
            else:
                require(sum(Path(p).name == "main_code.lib" for p in deps) == 1, "missing code import")
                s.run(s.bin / "pel-prover", *args, folder / "main_body.thy", "--export", path / "main_body.holproof",
                      name="lane reject " + tag, reject=why)
        records[tag] = dict(code=sha(path / "main_code.holproof"), why=why)
    return records


def lanes(s):
    tag = "lane-probes"
    source = s.work / "lanes-source"
    source.mkdir()
    files = sources(s.share)
    for path, blob in files.items():
        (source / path).write_bytes(blob)
    policy = ROOT / "hol/clients/probes.policy"
    settings = dict(PEL_OPT="guided", PEL_FACTS="scalar", PEL_CACHE=str(s.work / "lane-cache"))
    app, _, _, baseline = s.component("scanlib", "probes", policy=policy, tag=tag, source=source, env=settings)
    before = capture(app)
    builds = []
    for i, mode in enumerate(SWITCHES):
        kit = s.work / ("lanes-kit-" + str(i))
        report = json.loads(s.run(s.pel, "build", "--lib", app, "--policy", policy, "-o", kit, "--jobs", "2",
                                  "--json", name=f"lanes switch {i}", env=dict(settings, PEL_FACTS=mode)))
        require(report["verified"] is True and report["policy_sha256"] == sha(policy), "unapproved vector code")
        for op, folder in folders(app).items():
            require(uses(folder, "main_body").count("lanesteps") == int(mode == "lanes")
                    and "lanesteps" not in uses(folder, "main_code"), "wrong vector proof dependency " + op)
        builds.append(dict(mode=mode, code=report["body_sha256"], work=report["proof_work"]))
    data, roots, _, _ = record_project(s, app, kit, policy, dict(code=report["body_sha256"]), "probes", tag,
                                       whole=True, slices=True)
    return dict(data, before=before, after=capture(app), baseline=baseline["code"], builds=builds,
                changes=challenges(s, roots), sources={p: digest(blob) for p, blob in files.items()})


def operations(image):
    require(image and len(image) % 4 == 0, "bad instruction length")
    filters = (
        ("load", 0x3ce06800, 0x1f03ff),
        ("compare", 0x6e208c00, 0x1f03ff),
        ("combine", 0x6e206c00, 0x1f03ff),
        ("minimum", 0x6e31a800, 0x3ff),
        ("move", 0x0e013c00, 0x3ff),
    )
    return [name for i in range(0, len(image), 4) for name, code, fields in filters
            if int.from_bytes(image[i:i + 4], "little") & ~fields == code]


def check_app(root, data):
    check = runpy.run_path(str(root / "hol/fieldcheck.py"))["checked_record_proofs"]
    _, entries, units, _, evidence = check(root, data, "probes", "probes", 4, whole=True, slices=True, shared=PARAMETERS)
    require(data["sources"] == {k: digest(blob) for k, blob in sources(root).items()} and data["translations"] > 0
            and entries.keys() == data["baseline"].keys() == data["before"].keys() == data["after"].keys(),
            "wrong scan inputs")
    sizes = [0, 0]
    for symbol, unit in units.items():
        op = symbol.removeprefix("probes_")
        before, after = (bytes.fromhex(data[key][symbol]) for key in ("before", "after"))
        loads = PARAMETERS[op].count("&[u8]")
        expect = ["load"] * loads + (["compare"] if loads == 2 else [])
        if op == "common_nonzero":
            expect.append("combine")
        expect.extend(["minimum", "move"])
        require(not operations(before) and operations(after) == expect and digest(before) == data["baseline"][symbol]
                and [len(after), digest(after)] == unit["image"], "wrong vector operations " + symbol)
        sizes[0] += len(before)
        sizes[1] += len(after)
    previous = "scalar"
    hits = []
    for mode, record in zip(SWITCHES, data["builds"], strict=True):
        require(mode == record["mode"] and record["work"].keys() == entries.keys()
                and data["code" if mode == "lanes" else "baseline"] == record["code"], "stale vector code")
        count = 0
        for symbol, cost in record["work"].items():
            changes = {"main_body", "main_code", "main_facts", "program"} if previous != mode else set()
            inventory = set(units[symbol]["proofs"])
            require(cost["reused"] == sorted(inventory - changes) and cost["regenerated"] == sorted(changes)
                    and type(cost["bytes"]) is int and cost["bytes"] > 0, "wrong vector proof reuse")
            count += len(cost["reused"])
        hits.append(count)
        previous = mode
    require(data["changes"].keys() == CHANGES.keys(), "missing vector mutation")
    proofs = set()
    for tag, (op, _, _, why) in CHANGES.items():
        trial = data["changes"][tag]
        proof = trial["code"]
        require(trial["why"] == why and re.fullmatch("[a-f0-9]{64}", proof) and proof not in proofs
                and units["probes_" + op]["proofs"]["main_code"] != proof, "bad vector mutation " + tag)
        proofs.add(proof)
    return dict(sizes=sizes, hits=hits, exports=len(entries), proofs=evidence, policy=data["policy_sha256"],
                independent=data["independent"], rejections=len(proofs))


def release_lanes(root, system, logs):
    data = system["lanes"]
    result = check_app(root, data)
    commands = [c for c in system["commands"] if c["phase"] == "lanes"]
    expected = sorted(("lane reject " + tag, why) for tag, (_, _, _, why) in CHANGES.items())
    require(all(c["status"] == int("rejection" in c) for c in commands)
            and sorted((c["name"], c["rejection"]) for c in commands if "rejection" in c) == expected,
            "wrong vector rejections")
    positive = ["build lane-probes", "replay lane-probes functions", *("lane code " + tag for tag in CHANGES),
                *(f"lanes switch {i}" for i in range(len(SWITCHES)))]
    require(all(sum(c["name"] == key and c["status"] == 0 for c in commands) == 1 for key in positive),
            "missing vector proof step")
    guests = [(i, r) for i, r in enumerate(system["linux_receivers"]) if r["name"] == "probes" and r["phase"] == "lanes"]
    linked = [item["sha256"] for item in data["linked"]]
    require(len(guests) == 1 and {"lane-probes-host", "lane-probes-host-rust"} <= set(system["linux"])
            and len(set(linked)) == 4 and all(re.fullmatch("[a-f0-9]{64}", h) and h != "0"*64 for h in linked)
            and sorted(x["platform"] for x in data["linked"]) == ["linux-arm64"]*2 + ["macos-arm64"]*2
            and all(r["policy_sha256"] == result["policy"] and r["images"] == linked and r["linked"] == 4
                    and r["exports"] == result["exports"] and f"PEL LINUX CHECKED /libraries-{i} 4" in logs.splitlines()
                    for i, r in guests), "incomplete vector replay")
    return result
