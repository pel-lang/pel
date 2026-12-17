import hashlib
import json
from pathlib import Path
import re
import runpy
import shutil

ROOT = Path(__file__).resolve().parents[1]
UNITS = runpy.run_path(str(ROOT / "hol/unitcheck.py"))
LIBRARY = runpy.run_path(str(ROOT / "hol/library.py"))
LINKER = runpy.run_path(str(ROOT / "hol/units.py"))
require, sha, digest = UNITS["require"], UNITS["sha"], UNITS["digest"]
GRAPH = {"main": ["narrow", "reduce"], "narrow": ["reduce"], "reduce": []}
TARGETS = {"reduce": [], "bucket": ["reduce"], "narrow": ["reduce"], "pair": ["narrow", "reduce"]}
STACK = {"returns_reduce": 0, "returns_bucket": 96, "returns_narrow": 96, "returns_pair": 192}
MODES = ("exports", "auto", "1", "exports")
POLICY = "hol/clients/returns_pair.policy"
SYMBOLS = {"first": "pel_sum_first", "second": "pel_sum_second"}
BINDING = "public interface or layout changed"
ERRORS = {
    "missing": "missing implementation for reduce",
    "weaker": BINDING,
    "signature": BINDING,
    "effects": BINDING,
    "declaration": BINDING,
    "removed": "missing component proof",
    "unbound": "unbound result proof",
    "circular": "unbound result proof",
    "body": "unbound result proof",
    "changed": "unit file changed",
    "conflict": "conflicting proof",
    "rehashed": "independent unit replay failed",
}


def checksum(text):
    return hashlib.sha256(text.encode()).hexdigest()


def sources(root):
    source = root / "examples/returns"
    files = {p.name: p.read_bytes() for p in source.iterdir() if p.suffix in (".pel", ".peli", ".toml")}
    return LIBRARY["project_files"](files, "pair")


def produce(s, public, name, text, label, mode="exports"):
    src = s.work / (label + " input")
    src.mkdir()
    (src / (name + ".pel")).write_bytes(text)
    shutil.copyfile(s.share / "examples/units/pel.toml", src / "pel.toml")
    obj = s.work / (label + " object")
    data = json.loads(s.run(s.pel, "unit", src, name, "--interfaces", public, "-o", obj,
                            env={"PEL_OPT": "guided", "PEL_FACTS": mode}, name="result unit " + label))
    shutil.rmtree(src)
    elapsed = data.pop("elapsed_seconds", None)
    require(type(elapsed) in (int, float) and elapsed > 0
            and data == json.loads((obj / "unit.json").read_bytes()) and data["name"] == name
            and data["calls"] == GRAPH[name], "wrong detached unit")
    LINKER["check_metadata"](data, LINKER["interfaces"](public))
    return obj


def unit_record(obj):
    unit = json.loads((obj / "unit.json").read_bytes())
    name = unit["name"]
    nodes = unit["proofs"]
    checker = unit["checker"]
    return dict(name=name, unit=sha(obj / "unit.json"), inputs=unit["inputs"], calls=unit["calls"],
                proof=checker["Proof"], code=checker["Code"], size=checker["Bytes"], interfaces=unit["interfaces"],
                results={k: v for k, v in nodes.items() if k.endswith("_result")},
                faces={k: v for k, v in unit["declarations"].items() if k.endswith("_face")},
                imports={suffix: sorted(x for x in nodes[name + "_" + suffix]["uses"] if x.endswith("_result"))
                         for suffix in ("body", "code")})


def reject(s, public, main, narrow, reduce):
    policy = s.share / POLICY
    emitted = {}

    def attempt(key, caller=main, inner=narrow, provider=reduce, api=public):
        output = s.work / ("bad link " + key)
        parts = [caller, inner] + ([provider] if provider else [])
        s.run(s.pel, "build", "--units", api, *parts, "--policy", policy, "-o", output,
              name="reject result " + key, reject=ERRORS[key])
        require(not output.exists(), "failed link published " + key)
        emitted[key] = ERRORS[key]

    attempt("missing", provider=None)
    for key, old, new in (("weaker", ", r < 256", ""), ("signature", "x: usize", "x: u32"),
                          ("effects", ";", "\n    reads at most 1 time, at most 2 bytes;"),
                          ("declaration", "x % 256", "x % 128")):
        api = s.work / (key + " changed")
        shutil.copytree(public, api)
        path = api / "reduce.peli"
        src = path.read_text()
        require(src.count(old) == 1, "missing mutation site")
        path.write_text(src.replace(old, new))
        attempt(key, api=api)

    def modified(folder, tag):
        obj = s.work / ("mutant " + tag + " " + folder.name)
        shutil.copytree(folder, obj)
        meta = obj / "unit.json"
        record = json.loads(meta.read_bytes())
        nodes = record["proofs"]
        key = "reduce_result"
        if tag == "removed":
            del nodes[key]
        elif tag == "unbound":
            nodes[key]["uses"].remove("reduce_face")
        elif tag == "circular":
            nodes[key]["uses"].append(record["name"] + "_body")
        elif tag == "body":
            nodes[record["name"] + "_body"]["uses"].remove(key)
        else:
            path = obj / (key + ".holproof")
            path.write_bytes(b"invalid\n" + path.read_bytes())
            if tag != "changed":
                nodes[key]["hashes"][".holproof"] = sha(path)
        meta.write_bytes(LINKER["encode"](record))
        return obj

    for key in ("removed", "unbound", "circular", "body", "changed", "conflict", "rehashed"):
        other = modified(narrow, key) if key == "rehashed" else narrow
        attempt(key, modified(main, key), other)
    return emitted


def detached(s):
    files = sources(s.share)
    public = s.work / "interfaces only"
    LINKER["materialize"](public, {k: v for k, v in files.items() if k.endswith(".peli")})
    obj = {}
    for name in ("main", "narrow"):
        obj[name] = produce(s, public, name, files[name + ".pel"], name)
    obj["base"] = produce(s, public, "narrow", files["narrow.pel"], "base", "1")
    weak = s.work / "weakened"
    shutil.copytree(public, weak)
    claim = weak / "reduce.peli"
    claim.write_text(claim.read_text().replace(", r < 256", ""))
    obj["weak"] = produce(s, weak, "narrow", files["narrow.pel"], "weak")
    obj["restored"] = produce(s, public, "narrow", files["narrow.pel"], "restored")
    obj["first"] = produce(s, public, "reduce", files["reduce.pel"], "first")
    alt = s.share / "examples/returns_alt/reduce.pel"
    obj["second"] = produce(s, public, "reduce", alt.read_bytes(), "second")
    original = {k: UNITS["contents"](f) for k, f in obj.items()}
    records = {k: unit_record(folder) for k, folder in obj.items()}
    reports, commands, objects = {}, {}, []
    for tag, symbol in SYMBOLS.items():
        order = [obj["main"], obj["narrow"], obj[tag]]
        if tag == "second":
            order.reverse()
        data, cmd, artifact = UNITS["link"](s, public, tag, order, s.share / POLICY, symbol)
        reports[tag], commands[tag] = data, cmd
        objects.append(artifact)
    require(original == {k: UNITS["contents"](f) for k, f in obj.items()}, "linking changed a component")
    hosts = UNITS["clients"](s, objects, "return_units")
    UNITS["check_hosts"](s, hosts, commands, reports)
    errors = reject(s, public, obj["main"], obj["narrow"], obj["first"])
    return dict(units=records, links=reports, rejected=errors)


def folders(app):
    return {p.parent.name: p for p in sorted(app.glob("build/library-1/*/*/build"))}


def bodies(app):
    return {"returns_" + n: (p / "program.bin").read_bytes().hex() for n, p in folders(app).items()}


def dependencies(path):
    return [Path(x).stem for x in path.read_text().splitlines()]


def proof(folder, supplier):
    stem = supplier + "_result"
    trace = folder / (stem + ".holproof")
    lib = folder / (stem + ".lib")
    return dict(face=(folder / (supplier + "_face.thy")).read_text(),
                script=(folder / (stem + ".thy")).read_text(), uses=dependencies(folder / (stem + ".uses")),
                hashes={ext: sha(folder / (stem + ext)) for ext in LINKER["SUFFIXES"]},
                closed=[x for x in trace.read_text().splitlines() if x.startswith("lemma ")],
                exports=[x for x in lib.read_text().splitlines() if x.startswith("fact ")])


def inspect(app, enabled):
    require(folders(app).keys() == TARGETS.keys(), "incomplete result library")
    out = {}
    for export, folder in folders(app).items():
        expected = {name + "_result" for name in TARGETS[export]} if enabled else set()
        for ext in (".lib", ".thy", ".holproof", ".uses"):
            require({p.stem for p in folder.glob("*_result" + ext)} == expected, "incorrect result inventory")
        for suffix in ("main_body", "main_code", "program"):
            imported = {k for k in dependencies(folder / (suffix + ".uses")) if k.endswith("_result")}
            require(imported == expected, "stale return fact in " + export + " " + suffix)
        out[export] = {name: proof(folder, name) for name in TARGETS[export]} if enabled else {}
    return out


def returns(s):
    policy = ROOT / "hol/clients/returns.policy"
    env = dict(PEL_OPT="guided", PEL_FACTS="1", PEL_CACHE=str(s.work / "return-cache"))
    app, _, _, first = s.component("returns", "returns", policy=policy, env=env)
    plain = bodies(app)
    inspect(app, False)
    builds = []
    for i, mode in enumerate(MODES):
        kit = s.work / f"returns-kit-{i}"
        data = json.loads(s.run(s.pel, "build", "--lib", app, "--policy", policy, "-o", kit, "--jobs", "2", "--json",
                                name=f"returns build {i}", env=dict(env, PEL_FACTS=mode)))
        require(data["verified"] is True and data["policy_sha256"] == sha(policy), "different policy")
        facts = inspect(app, mode in ("exports", "auto"))
        builds.append(dict(mode=mode, code=data["body_sha256"], work=data["proof_work"]))
    info, _, _, _ = record_project(s, app, kit, policy, dict(code=data["body_sha256"]), "returns", "returns",
                                    whole=True, slices=True)
    return dict(info, builds=builds, baseline=first["code"], plain=plain, optimized=bodies(app), facts=facts,
                detached=detached(s))


def check_fact(name, record, hashes):
    label = "pel_" + name + "_bound_result_"
    lines = [line for line in record["script"].splitlines() if line.startswith("theorem ")]
    statement = (f"! (v_x:num) (v_r:num). pel_{name}_requires v_x ==> "
                 f"pel_{name}_ensures v_x v_r ==> v_r <= 255")
    key = label + checksum(record["face"] + "\n" + statement)
    ids = record["hashes"]
    require(ids.keys() == set(LINKER["SUFFIXES"]) and all(digest(v) for v in ids.values())
            and ids[".holproof"] == hashes[name + "_result"] and ids[".thy"] == checksum(record["script"])
            and lines == ["theorem " + key + ": " + statement]
            and len(record["closed"]) == len(record["exports"]) == 1
            and re.fullmatch(rf"lemma {key} 0 [0-9]+", record["closed"][0])
            and re.fullmatch(rf"fact {key} false [0-9]+", record["exports"][0]), "wrong public result bound")
    uses = record["uses"]
    require(len(set(uses)) == len(uses) and [n for n in uses if n.endswith("_face")] == [name + "_face"]
            and not any(n.endswith(("_body", "_code", "_ranges", "_result", "_rules", "_shape")) for n in uses),
            "return proof uses private inputs")


def check_library(info, units):
    require(info["facts"].keys() == TARGETS.keys() and info["code"].keys() == info["baseline"].keys()
            == info["optimized"].keys() == info["plain"].keys() == STACK.keys(), "missing result programs")
    sizes = [0, 0]
    shared = {}
    for name, targets in TARGETS.items():
        symbol = "returns_" + name
        proofs = units[symbol]["proofs"]
        facts = info["facts"][name]
        require(facts.keys() == set(targets) and {k for k in proofs if k.endswith("_result")}
                == {k + "_result" for k in targets} and not any(k.endswith("_ranges") for k in proofs),
                "wrong result providers")
        for supplier, record in facts.items():
            check_fact(supplier, record, proofs)
            require(shared.setdefault(supplier, record) == record, "different theorem for the same provider")
        code = []
        for index, (blob, hashes) in enumerate((("plain", "baseline"), ("optimized", "code"))):
            raw = bytes.fromhex(info[blob][symbol])
            require(len(raw) > 0 and len(raw) % 4 == 0 and hashlib.sha256(raw).hexdigest() == info[hashes][symbol],
                    "different return function image")
            sizes[index] += len(raw)
            code.append(raw)
        require((code[0] == code[1]) == (not targets) and len(code[1]) == units[symbol]["image"][0],
                "unexpected code change")
    require(sizes[1] < sizes[0], "no return instruction savings")
    hits = []
    previous = False
    for mode, build in zip(MODES, info["builds"], strict=True):
        enabled = mode in ("exports", "auto")
        require(build["mode"] == mode and build["code"] == info["code" if enabled else "baseline"]
                and build["work"].keys() == units.keys(), "different result switch")
        reused = 0
        for symbol, work in build["work"].items():
            active = set(units[symbol]["proofs"])
            results = {p for p in active if p.endswith("_result")}
            if not enabled:
                active -= results
            hits_now, new = map(set, (work["reused"], work["regenerated"]))
            require(hits_now | new == active and not hits_now & new
                    and sorted(hits_now) == work["reused"] and sorted(new) == work["regenerated"]
                    and type(work["bytes"]) is int and work["bytes"] > 0, "wrong project proof inventory")
            if enabled != previous and results:
                require({"main_body", "main_code", "program"} <= new
                        and (not enabled or results <= new)
                        and all(k in hits_now for k in active if k.endswith("_face")), "wrong result invalidation")
            else:
                require(not new, "recomputed unchanged inputs")
            reused += len(hits_now)
        hits.append(reused)
        previous = enabled
    return shared, sizes, hits


def check_objects(root, data, shared):
    units = data["units"]
    files = sources(root)
    require(units.keys() == {"main", "narrow", "base", "weak", "restored", "first", "second"}
            and data["links"].keys() == SYMBOLS.keys() and data["rejected"] == ERRORS, "incomplete detached checks")
    for tag, unit in units.items():
        name = "reduce" if tag in SYMBOLS else "main" if tag == "main" else "narrow"
        targets = GRAPH[name]
        require(unit["name"] == name and unit["calls"] == targets and all(digest(unit[k]) for k in
                ("unit", "inputs", "proof", "code")) and unit["size"] > 0 and unit["size"] % 4 == 0,
                "wrong detached caller")
        active = set() if tag in ("weak", "base") else {k + "_result" for k in targets}
        require(unit["results"].keys() == active and unit["imports"] ==
                {k: sorted(active) for k in ("code", "body")}, "wrong detached proof dependencies")
        for k in (name, *targets):
            source = files[k + ".peli"]
            if k == "reduce" and tag == "weak":
                source = source.replace(b", r < 256", b"")
            require(unit["interfaces"][k + ".peli"] == hashlib.sha256(source).hexdigest(), "wrong detached interface")
        for k, result in unit["results"].items():
            provider = k.removesuffix("_result")
            fact = shared[provider]
            require(result == {key: fact[key] for key in ("uses", "hashes")}
                    and unit["faces"][provider + "_face"] == checksum(fact["face"]),
                    "library and unit do not share a proof")
    caller, base, weak = (units[k] for k in ("narrow", "base", "weak"))
    require(caller == units["restored"] and caller["inputs"] == base["inputs"] != weak["inputs"]
            and base["code"] == weak["code"] != caller["code"] and base["size"] == weak["size"] > caller["size"]
            and len({unit["proof"] for unit in (caller, base, weak)}) == 3, "stale code or proof after contract change")
    for tag, symbol in SYMBOLS.items():
        report = data["links"][tag]
        UNITS["verify_link"](root, tag, report, graph=GRAPH, policy=root / POLICY, symbol=symbol)
        for name in GRAPH:
            saved = units[tag if name == "reduce" else name]
            require(report["units"][name] == dict(producer_inputs=saved["inputs"], calls=GRAPH[name],
                    code=saved["code"], proof=saved["proof"], unit=saved["unit"]), "link changed a component")
    a, b = data["links"].values()
    require(a["bytes"] != b["bytes"] and a["image"] != b["image"] and a["linked_hosts"] == b["linked_hosts"]
            and units["first"]["code"] != units["second"]["code"], "implementation was not replaced")
    return [base["size"], caller["size"]]


def release_returns(root, system, logs):
    info = system["returns"]
    commands = [c for c in system["commands"] if c["phase"] == "returns"]
    required = ["build returns", "replay returns functions", "return_units C", "return_units Rust"]
    required.extend(f"returns build {i}" for i in range(len(MODES)))
    required.extend("result unit " + name for name in info["detached"]["units"])
    for tag in SYMBOLS:
        required.extend((kind + tag) for kind in ("link ", "mach-object ", "object ", "linked units "))
    require(all(sum(c["name"] == key and c["status"] == 0 for c in commands) == 1 for key in required)
            and all(c["status"] == int("rejection" in c) for c in commands)
            and [(c["name"], c["rejection"]) for c in commands if "rejection" in c]
                == [("reject result " + k, v) for k, v in ERRORS.items()], "missing result checks")
    check = runpy.run_path(str(root / "hol/fieldcheck.py"))["checked_record_proofs"]
    raw, entries, units, _, evidence = check(root, info, "returns", "returns", 4, whole=True, scalar=True, stack=STACK)
    shared, sizes, hits = check_library(info, units)
    caller = check_objects(root, info["detached"], shared)
    linked = [item["sha256"] for item in info["linked"]]
    guests = [(i, v) for i, v in enumerate(system["linux_receivers"]) if v["name"] == "returns" and v["phase"] == "returns"]
    require(len(guests) == 1 and {"returns-host", "returns-host-rust", "return_units-c", "return_units-rust"}
            <= set(system["linux"]) and len(set(linked)) == 4 and all(digest(x) for x in linked)
            and sorted(x["platform"] for x in info["linked"]) == ["linux-arm64"]*2 + ["macos-arm64"]*2
            and all(g["policy_sha256"] == hashlib.sha256(raw).hexdigest() and g["phase"] == "returns"
                    and g["images"] == linked and g["linked"] == 4 and g["exports"] == len(entries)
                    and f"PEL LINUX CHECKED /libraries-{i} 4" in logs.splitlines() for i, g in guests),
            "missing return clients")
    return dict(images=sizes, caller=caller, reusable=len(shared), hits=hits, evidence=evidence,
                independent=info["independent"], rejections=len(ERRORS), links=len(SYMBOLS))
