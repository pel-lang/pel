import hashlib
import json
from pathlib import Path
import shutil


STACK = {"main": ["top8"], "top8": ["peek__pel_u8"], "peek__pel_u8": ["get__pel_u8"], "get__pel_u8": []}
PACKET = {"main": ["read_count", "read_stamp"], "read_count": [], "read_stamp": []}
THEOREMS = {"pel_main_unique", "program_machine_code", "program_sized"}
SYMBOLS = {"read": "pel_stack_read", "view": "pel_stack_view", "packet": "pel_packet_get"}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def contents(folder):
    return {p.name: sha(p) for p in sorted(folder.iterdir()) if p.is_file()}


def public(s, packet):
    source = s.share / "examples"
    dst = s.work / ("packet api" if packet else "stack api")
    dst.mkdir()
    folders = (source / "units/public", source / "recordlib") if packet else (source / "units/sequence", source / "cutproof", source / "elements")
    for folder in folders:
        for item in folder.glob("*.peli"):
            shutil.copyfile(item, dst / item.name)
    return dst


def produce(s, api, name, relative, tag):
    files = s.share / "examples"
    src = s.work / (tag + " source")
    src.mkdir()
    shutil.copyfile(files / "units/pel.toml", src / "pel.toml")
    shutil.copyfile(files / relative, src / Path(relative).name)
    out = s.work / (tag + " compile")
    data = json.loads(s.run(s.pel, "unit", src, name, "--interfaces", api, "-o", out,
                            env={"PEL_OPT": "registers"}, name="unit " + tag))
    shutil.rmtree(src)
    obj = s.work / (tag + " relocated")
    out.rename(obj)
    require(data["conditional"] is True and data["linked"] is False and data["checker"]["OK"] is True
            and data["name"] == name and data["checker"]["Calls"] == data["calls"] and
            data["checker"]["Proof"] == sha(obj / (name + "_body.holproof"))
            and data["checker"]["Machine"] == sha(obj / (name + "_code.holproof"))
            and all(p.suffix in (".json", ".lib", ".thy", ".holproof") for p in obj.iterdir()), "bad separate unit")
    return obj


def link(s, api, tag, parts, policy, symbol=None):
    cmd = (s.pel, "build", "--units", api, *parts, "--policy", policy)
    dest = s.work / ("linked " + tag)
    data = json.loads(s.run(*cmd, "-o", dest, name="link " + tag, env={"PEL_CACHE": str(s.work / "link cache")}))
    require(data["image"] == sha(dest / "program.bin") and data["policy"] == sha(policy)
            and data["bytes"] == (dest / "program.bin").stat().st_size
            and data["linked"] is True and not data["assumptions"]
            and json.loads((dest / "link.json").read_bytes()) == {k:v for k,v in data.items() if k not in ("elapsed_seconds", "replay_metrics")},
            "missing unit image or proof")
    for part in parts:
        unit = json.loads((part / "unit.json").read_bytes())
        item = data["units"][unit["name"]]
        require(item["proof"] == unit["checker"]["Proof"] and item["code"] == unit["checker"]["Code"]
                and item["producer_inputs"] == unit["inputs"] and item["calls"] == unit["calls"]
                and item["unit"] == sha(part / "unit.json"), "unit changed during link")
    verify = (s.verifier, dest / "program.pelproof", "--policy", policy, "--symbol", symbol or SYMBOLS[tag])
    objects = []
    for fmt in ("mach-object", "object"):
        obj = dest / (fmt + ".o")
        receipt = json.loads(s.run(*verify, "--" + fmt, obj, "--json", env={"PATH": "/no-tools"}, name=fmt + " " + tag))
        require(receipt.pop("object_sha256") == sha(obj), "different unit object")
        if objects:
            require(receipt == data["receipt"], "object receipt changed")
        data["receipt"] = receipt
        objects.append(obj)
    return data, verify, objects


def clients(s, objects, label="units"):
    src = s.share / "hol/clients"
    mac, linux = zip(*objects)
    sysroot = Path(s.run(*s.rustc, "--print", "sysroot").decode().strip())
    linker = sysroot / "lib/rustlib/aarch64-apple-darwin/bin/rust-lld"
    libs = {"DYLD_LIBRARY_PATH": str(sysroot / "lib")}
    c, rust, guest, static = [s.work / n for n in (f"{label}-host-c", f"{label}-host-rust", f"{label}-c", f"{label}-rust")]
    flags = ["-std=c17", "-Wall", "-Wextra", "-Werror", "-O2", "-I", s.share / "lib"]
    s.run("cc", "-arch", "arm64", *flags, src / f"{label}.c", *mac, "-o", c)
    s.run(c, name=f"{label} C")
    obj = guest.with_suffix(".o")
    s.run("cc", "-target", "aarch64-linux-gnu", *flags, "-DPEL_FREESTANDING", "-ffreestanding",
          "-fno-stack-protector", "-c", src / f"{label}.c", "-o", obj)
    s.run(linker, "-flavor", "gnu", "-m", "aarch64elf", "-static", "--fatal-warnings", "-o", guest, obj, *linux, env=libs)
    for target, out, paths, extra in (("aarch64-apple-darwin", rust, mac, ()),
                                      ("aarch64-unknown-linux-musl", static, linux, ("-C", f"linker={linker}"))):
        args = [arg for path in paths for arg in ("-C", f"link-arg={path}")]
        s.run(*s.rustc, "--edition", "2021", "-D", "warnings", "-O", "--target", target,
              *extra, *args, src / f"{label}.rs", "-o", out, env=libs)
    s.run(rust, name=f"{label} Rust")
    s.guests.extend([(guest.name, guest, b"", b"", False), (static.name, static, b"", b"", False)])
    return [c, rust, guest, static]


def check_hosts(s, hosts, commands, reports):
    flags = [v for host in hosts for v in ("--linked", host)]
    for tag, cmd in commands.items():
        raw = json.loads(s.run(*cmd, *flags, "--json", env={"PATH": "/no-tools"}, name="linked units " + tag))
        links = raw.pop("linked")
        require(raw == reports[tag]["receipt"] and [v["sha256"] for v in links] == [sha(p) for p in hosts],
                "different machine bytes in linked callers")
        reports[tag]["linked_hosts"] = [dict(platform=v["platform"], sha256=v["sha256"]) for v in links]


def positive(s):
    stack, packet = public(s, False), public(s, True)
    obj = {}
    for tag, api, target, path in (
        ("start", stack, "main", "units/main.pel"),
        ("top", stack, "top8", "stackread/top8.pel"),
        ("read", stack, "peek__pel_u8", "partread/peek.pel"),
        ("view", stack, "peek__pel_u8", "partview/peek.pel"),
        ("get", stack, "get__pel_u8", "elements/get.pel"),
        ("decode", packet, "main", "units/entry/main.pel"),
        ("count", packet, "read_count", "recordlib/read_count.pel"),
        ("stamp", packet, "read_stamp", "recordlib/read_stamp.pel"),
    ):
        obj[tag] = produce(s, api, target, path, tag)
    saved = {k: contents(v) for k, v in obj.items()}
    reports, commands, objects = {}, {}, []
    policy = s.share / "hol/clients/unit_stack.policy"
    wire = s.share / "hol/clients/unit_packet.policy"
    for tag, source, names, pin in (
        ("read", stack, ("start", "top", "read", "get"), policy),
        ("view", stack, ("view", "get", "top", "start"), policy),
        ("packet", packet, ("decode", "count", "stamp"), wire),
    ):
        report, verify, files = link(s, source, tag, [obj[k] for k in names], pin)
        reports[tag], commands[tag] = report, verify
        objects.append(files)
    require(saved == {k: contents(v) for k, v in obj.items()}, "unit link modified a proof object")
    hosts = clients(s, objects)
    check_hosts(s, hosts, commands, reports)
    return reports, stack, packet, obj, commands, hosts


def units(s):
    reports, stack, packet, obj, commands, hosts = positive(s)
    rejected = rejection_checks(s, stack, packet, obj)
    rejected.update(artifact_checks(s, commands["read"], hosts))
    return dict(links=reports, c_calls=63744, rust_calls=49152, rejected=rejected)


FAILURES = {
    "absent": "missing implementation for get__pel_u8",
    "duplicate": "duplicate unit peek__pel_u8",
    "extra": "unit outside the main dependency graph",
    "cycle": "recursive unit dependency at main",
    "layout": "public interface or layout changed",
    "contract": "public interface or layout changed",
    "definition": "public interface or layout changed",
    "axioms": "bad checked component",
    "code": "unit file changed",
    "trace": "independent unit replay failed",
    "unknown": "invalid separate compilation record",
    "unexpected": "invalid unit fields",
    "report": "independent Code mismatch",
    "signature": "bad calls from",
    "traversal": "bad proof in",
    "direct": "there is no top8.pel",
    "missing": "separate compilation requires the interface top8.peli",
    "trusted": "expected a public nonrecursive Pel implementation",
    "false": "the postcondition does not follow at the return",
    "policy": "contract differs from policy",
    "abi": "stack requirement differs from policy",
    "symbol": "missing or ambiguous linked symbol",
    "changed_mac": "linked bytes differ",
    "changed_linux": "linked bytes differ",
}


def rejection_checks(s, stack, packet, obj):
    policy = s.share / "hol/clients/unit_stack.policy"
    packet_policy = s.share / "hol/clients/unit_packet.policy"
    first = [obj[k] for k in ("start", "top", "read", "get")]
    record = [obj[k] for k in ("decode", "count", "stamp")]
    errors = {}

    def reject(tag, *args, output=True):
        dest = s.work / ("refused " + tag)
        s.run(s.pel, *args, *(("-o", dest) if output else ()), name="reject unit " + tag, reject=FAILURES[tag])
        require(not dest.exists(), f"{tag} published failed output")
        errors[tag] = FAILURES[tag]

    def reject_link(tag, parts, interface=stack, approved=policy):
        reject(tag, "build", "--units", interface, *parts, "--policy", approved)

    reject_link("absent", first[:-1])
    reject_link("duplicate", [*first, obj["view"]])
    reject_link("extra", [*first, obj["count"]], combined(s.work, stack, packet))
    for tag, interface, key, old, new in (
        ("layout", packet, "storage.peli", "align(16)", "align(32)"),
        ("contract", stack, "peek.peli", "cut <= i", "cut < i"),
        ("definition", stack, "parts.peli", "s.sub(cut,", "s.sub(0,"),
    ):
        changed = s.work / (tag + " api")
        shutil.copytree(interface, changed)
        path = changed / key
        value = path.read_text()
        require(value.count(old) == 1, "missing changed public declaration")
        path.write_text(value.replace(old, new))
        if interface == stack:
            reject_link(tag, first, changed)
        else:
            reject_link(tag, record, changed, packet_policy)
    for tag in ("cycle", "axioms", "unknown", "unexpected", "signature", "traversal", "code", "report", "trace"):
        changed = s.work / ("bad " + tag)
        shutil.copytree(first[-1], changed)
        meta = changed / "unit.json"
        unit = json.loads(meta.read_bytes())
        checked = unit["checker"]
        key = "get__pel_u8"
        if tag == "cycle":
            checked["Calls"] = unit["calls"] = ["main"]
            unit["interfaces"]["main.peli"] = sha(stack / "main.peli")
            unit["declarations"]["main_face"] = "0"*64
        elif tag == "axioms":
            checked["Axioms"].append("unchecked")
        elif tag == "unknown":
            unit["linked"] = True
        elif tag == "unexpected":
            unit["link_options"] = ["--trust"]
        elif tag == "signature":
            unit["calls"] = [key]
        elif tag == "traversal":
            unit["proofs"]["../program"] = unit["proofs"][key + "_code"]
        elif tag == "report":
            checked["Code"] = "0"*64
        elif tag == "code":
            path = changed / (key + "_code.lib")
            path.write_bytes(path.read_bytes() + b"x")
        elif tag == "trace":
            path = changed / (key + "_body.holproof")
            path.write_bytes(path.read_bytes()[:-128])
            checked["Proof"] = unit["proofs"][key + "_body"]["hashes"][".holproof"] = sha(path)
        meta.write_text(json.dumps(unit))
        reject_link(tag, [*first[:-1], changed])
    sources = s.share / "examples/units"
    project = s.work / "only caller"
    project.mkdir()
    for item in ("pel.toml", "main.pel"):
        shutil.copyfile(sources / item, project / item)
    for item in ("top8.peli", "main.peli"):
        shutil.copyfile(stack / item, project / item)
    reject("direct", "build", project, output=False)
    (project / "top8.peli").unlink()
    reject("missing", "unit", project, "main")
    shutil.copyfile(stack / "top8.peli", project / "top8.peli")
    original = (project / "main.pel").read_text()
    (project / "main.pel").write_text(original.replace("pub fn", "pub trust fn"))
    reject("trusted", "unit", project, "main")
    (project / "main.pel").write_text(original.replace("return v;", "return depth;"))
    reject("false", "unit", project, "main")
    return errors


def combined(work, stack, packet):
    shared = work / "union"
    shutil.copytree(stack, shared)
    for path in packet.glob("*.peli"):
        if path.name != "main.peli":
            shutil.copyfile(path, shared / path.name)
    return shared


def artifact_checks(s, cmd, hosts):
    directory = cmd[1].parent
    policy = cmd[3]
    wire = s.share / "hol/clients/unit_packet.policy"
    reduced = s.work / "smaller.policy"
    original = policy.read_text()
    reduced.write_text(original.replace('"stack_bytes": 384', '"stack_bytes": 368'))
    errors = {}

    def reject(tag, *args):
        s.run(*args, name="reject unit " + tag, reject=FAILURES[tag], env={"PATH": "/no-tools"})
        errors[tag] = FAILURES[tag]

    reject("policy", *cmd[:3], wire)
    reject("abi", *cmd[:3], reduced)
    reject("symbol", *cmd[:-1], "pel_missing", "--linked", hosts[0])
    machine = (directory / "program.bin").read_bytes()
    for tag, path in (("changed_mac", hosts[0]), ("changed_linux", hosts[2])):
        linked = path.read_bytes()
        require(linked.count(machine) == 1, "missing or repeated code in caller")
        wrong = bytearray(linked)
        wrong[linked.index(machine) + len(machine) - 1] ^= 1
        broken = s.work / tag
        broken.write_bytes(wrong)
        reject(tag, *cmd, "--linked", broken)
    return errors


def digest(value):
    return isinstance(value, str) and len(value) == 64 and all(c in "0123456789abcdef" for c in value) and value != "0"*64


def verify_link(root, tag, report, *, graph=None, policy=None, symbol=None):
    if graph is None:
        graph = PACKET if tag == "packet" else STACK
    if policy is None:
        policy = root / "hol/clients" / ("unit_packet.policy" if tag == "packet" else "unit_stack.policy")
    contract = json.loads(policy.read_bytes())
    receipt = report["receipt"]
    require(report["schema"] == "pel-linked-units-1" and report["linked"] is True and report["assumptions"] == []
            and report["policy"] == receipt["policy_sha256"] == sha(policy)
            and report["image"] == receipt["function_sha256"] and digest(report["image"])
            and report["bytes"] > 0 and report["bytes"] % 4 == 0, "incomplete separate link")
    require(receipt["verified"] is True and receipt["symbol"] == (symbol or SYMBOLS[tag]) and
            receipt["target"] == contract["format"] == "pel-arm64-function-1"
            and receipt["shared_model_proofs"] == 0 and receipt["stack_bytes"] == contract["stack_bytes"]
            and receipt["checked_theorems"] == sorted(THEOREMS) and contract["axioms"] == ["eta", "infinity", "select"],
            "unexpected unit verification policy")
    dual = report["independent"]
    require(dual["unchecked"] == 0 and dual["traces"] >= receipt["proofs"] >= len(graph)*3 + 1
            and dual["bytes"] >= dual["steps"] >= receipt["inference_steps"] > 0, "incomplete unit proof replay")
    units = report["units"]
    require(units.keys() == graph.keys() and all(unit["calls"] == graph[key] and
            all(digest(unit[k]) for k in ("unit", "producer_inputs", "code", "proof")) for key, unit in units.items())
            and len({u["proof"] for u in units.values()}) == len(units), "wrong unit graph or proof")
    costs = report["replay_metrics"]
    require(costs.keys() == units.keys() and all(0 < row["seconds"] < report["elapsed_seconds"]
            and 0 <= row["hits"] < row["files"] and 0 < row["replayed"] <= row["steps"]
            and 0 <= row["obligation_hits"] <= row["obligations"] for row in costs.values()),
            "missing independent component costs")
    hosts = report["linked_hosts"]
    require([v["platform"] for v in hosts] == ["macos-arm64"]*2 + ["linux-arm64"]*2
            and all(digest(v["sha256"]) for v in hosts)
            and len({v["sha256"] for v in hosts}) == 4, "missing native clients or linked bytes")
    layout = report["layout"]
    require(layout["schema"] == "pel-layout-1", "wrong layout format")
    if tag == "packet":
        frame, reading = layout["layouts"]
        require((frame["name"], frame["size"], frame["align"], frame["packed"]) == ("Frame", 7, 1, True)
                and (reading["name"], reading["size"], reading["align"], reading["packed"]) == ("Reading", 32, 16, False)
                and frame["fields"][1] == dict(name="count", type="u32be", offset=1, bytes=4, stride=4, count=None, order="big")
                and reading["fields"][3] == dict(name="stamp", type="u64", offset=8, bytes=8, stride=8, count=None, order="little"),
                "mismatched public layout")
    else:
        require(layout["layouts"] == [], "unexpected public layout")


def release_units(root, system, logs):
    data = system["units"]
    require(data["c_calls"] == 63744 and data["rust_calls"] == 49152
            and all(system["linux"].count(k) == 1 for k in ("units-c", "units-rust"))
            and f"PEL LINUX PASS {len(system['linux'])}" in logs.splitlines(), "incomplete unit execution")
    commands = [c for c in system["commands"] if c.get("phase") == "units"]
    successful = [c["name"] for c in commands if c["status"] == 0 and "rejection" not in c]
    expected = ["unit " + name for name in ("start", "top", "read", "view", "get", "decode", "count", "stamp")]
    expected.extend(["units C", "units Rust"])
    expected.extend(prefix + name for name in SYMBOLS for prefix in ("link ", "mach-object ", "object ", "linked units "))
    require(all(successful.count(k) == 1 for k in expected), "incomplete separate compilation tests")
    failures = [c for c in commands if c["status"] != 0 or "rejection" in c or c["name"].startswith("reject unit ")]
    require(data["rejected"] == FAILURES and len(failures) == len(FAILURES)
            and {c["name"]: c.get("rejection") for c in failures if c["status"] == 1}
            == {"reject unit " + k: message for k, message in FAILURES.items()}, "missing unit rejection")
    links = data["links"]
    require(links.keys() == SYMBOLS.keys(), "missing separately compiled program")
    for name, report in links.items():
        verify_link(root, name, report)
    before, after = links["read"], links["view"]
    require(before["linked_hosts"] == after["linked_hosts"] == links["packet"]["linked_hosts"]
            and len({r["image"] for r in links.values()}) == 3 and before["bytes"] != after["bytes"],
            "unverified change in link layout")
    same = STACK.keys() - {"peek__pel_u8"}
    for name in same:
        require(before["units"][name] == after["units"][name], "unrelated unit changed after relink")
    old, new = [r["units"]["peek__pel_u8"] for r in (before, after)]
    require(all(old[k] != new[k] for k in ("producer_inputs", "unit", "code", "proof")), "unchanged implementation")
    return dict(compiled=8, unchanged=sorted(same), rejected=len(FAILURES), bytes={k:v["bytes"] for k,v in links.items()},
                traces=sum(r["independent"]["traces"] for r in links.values()),
                inferences=sum(r["independent"]["steps"] for r in links.values()),
                platforms=2, c_calls=data["c_calls"], rust_calls=data["rust_calls"])
