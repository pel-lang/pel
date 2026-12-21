import sys
import json
from pathlib import Path
import runpy


ROOT = Path(__file__).resolve().parents[1]
APP = runpy.run_path(str(ROOT / "hol/application.py"))
HEAP = runpy.run_path(str(ROOT / "hol/heapcheck.py"))
check_replay = runpy.run_path(str(ROOT / "hol/loopbudget.py"))["check_replay"]
REGIONS = runpy.run_path(str(ROOT / "hol/regions.py"), init_globals={"check_replay": check_replay})
require = HEAP["require"]
sha = HEAP["FW"]["sha"]
APPS = {"mapspan": (352, {"plan_pair", "set_column__pel_u64", "copy_within__pel_u64",
                          "grow_columns__pel_u64", "find_run", "span_count__pel_u64"}),
        "unspan": (336, {"set_column__pel_u64", "clear_id", "copy_within__pel_u64", "grow_columns__pel_u64", "cell_resolve"}),
        "mapped": (288, {"claim", "find_run", "fill_range__pel_u64"}),
        "retireid": (192, {"cell_resolve"}), "wordregion": (0, set()),
        "heapmap": (320, {"grow_pair__pel_u64", "copy_within__pel_u64", "fill_range__pel_u64", "find_run", "plan_pair"}),
        "dropmap": (304, {"grow_pair__pel_u64", "copy_within__pel_u64", "cell_resolve", "clear_id"})}
BASE = "pel-linux-arm64-region64-1"
THEOREMS = (REGIONS["CLAIMS"] - {"pel_main_unique_data"}) | {"region_word_loaded", "region_word_adapter", "region_word_gate"}


def workload():
    seed = 0x43698cde0a9b1627
    mask = (1 << 64) - 1

    def choice():
        nonlocal seed
        seed ^= (seed << 13) & mask
        seed ^= seed >> 7
        seed ^= (seed << 17) & mask
        return seed

    active = []
    live = largest = failed = fragmented = reclaimed = issued = capacity = 0
    for step in range(2048):
        request = (step // 512) * 65536 + 1 + choice() % 65536
        old = capacity
        capacity = ((request + 65535) // 65536) * 8192
        choice()
        if step % 17 == 0 and old:
            choice()
        elif active and choice() % 5 < 2:
            index = choice() % len(active)
            _, count = active[index]
            active[index] = active[-1]
            active.pop()
            live -= count
            reclaimed += count
        else:
            count = mask if step % 61 == 0 else 0 if step % 61 == 1 else 1 + choice() % 997
            first = 1
            for at, size in sorted(active):
                if first + count <= at:
                    break
                first = at + size
            if not count or first + count > capacity:
                failed += 1
                if 0 < count <= capacity - 1 - live:
                    fragmented += 1
            else:
                active.append((first, count))
                issued += 1
                live += count
                largest = max(largest, live)
                choice()
    return dict(steps=2048, failures=failed, fragmented=fragmented, peak_live_words=largest,
                reclaimed_words=reclaimed + live, released_bytes=capacity * 16, paired_bytes=capacity * 16, generations=issued)


def span_workload():
    seed = 0x927AAB12345F64AC
    mask = (1 << 64) - 1

    def choice():
        nonlocal seed
        seed ^= (seed << 13) & mask
        seed ^= seed >> 7
        seed ^= (seed << 17) & mask
        return seed

    slots = {}
    live = charged = peak = padding = failed = fragmented = retired = issued = 0
    for step in range(4096):
        request = step // 512 * 65536 + 1 + choice() % 65536
        size = (request + 65535) // 65536 * 65536
        length = size // 576 * 8
        key = choice() % 96
        count = mask if step % 79 == 0 else 0 if step % 79 == 1 else 1 + choice() % 2051
        choice()
        if key in slots:
            _, width, original = slots.pop(key)
            live -= original
            charged -= width
            retired += original
            continue
        needed = (count + 7) // 8
        start = 1
        for p, width, _ in sorted(slots.values()):
            if start + needed <= p:
                break
            start = p + width
        if not count or start + needed > length:
            failed += 1
            fragmented += int(0 < needed <= length - 1 - charged)
            continue
        issued += 1
        slots[key] = start, needed, count
        live += count
        charged += needed
        peak = max(peak, live)
        padding = max(padding, charged * 8 - live)
    return dict(steps=4096, failures=failed, fragmented=fragmented, peak_live_words=peak,
                peak_padding_words=padding, reclaimed_words=retired+live, released_bytes=size, generations=issued,
                metadata_bytes=8*length, available_bytes=64*(length-1))


def output(stats, spans):
    rows = ((stats, ("steps", "failures", "fragmented", "peak_live_words", "reclaimed_words", "released_bytes", "paired_bytes")),
            (spans, ("steps", "failures", "fragmented", "peak_live_words", "peak_padding_words", "reclaimed_words",
                     "released_bytes", "generations")))
    return "".join(" ".join(str(row[k]) for k in keys) + "\n" for row, keys in rows).encode()


MUTANTS = {
    "octets": ("[u64]", "[u8]", "the region target needs main"),
    "bytes": ("target = \"region64\"", "target = \"region\"", "the region target needs main"),
    "argument": ("arg: usize", "arg: u8", "the region target needs main"),
    "capacity": ("data.len() <= 35184372088832", "requested <= data.len()", "must accept all granted capacities"),
    "address": ("data[0] = arg", "data[data.len()] = arg", "no proof on the new path"),
    "error": ("return data.len();", "return 18446744073709551615;", "must exclude 18446744073709551615"),
}


def source_checks(s, env):
    src = s.example("wordregion")
    for key, (old, new, why) in MUTANTS.items():
        path = s.work / ("map-invalid-" + key)
        path.mkdir()
        for file in ("pel.toml", "main.pel"):
            text = (src / file).read_text().replace(old, new)
            if key == "error":
                text = text.replace("r == data.len(),", "r == 18446744073709551615,")
            (path / file).write_text(text)
        got = json.loads(s.run(s.pel, "build", path, "--json", reject=why, env=dict(env, PEL_FAST="1"),
                               name="mapped reject " + key))
        require(got["ok"] is False and got["error"]["kind"] == "build", "wrong word region rejection")


def mapped(s):
    packages = (*HEAP["PACKAGES"], "handles", "columns", "mappedblocks", "planes", "granules")
    stats, spans = workload(), span_workload()
    data = word_regions(s, "mapped", APPS, packages, output(stats, spans), source_checks)
    return dict(data, workload=stats, spans=spans)


SCOPE_THEOREMS = {"scope_installed", "scope_bytes", "scope_made", "scope_sized", "scope_wrapper", "scope_machine_code"}


def mapping_layout(target):
    require(target in ("region64", "scope", "scope64"), "unexpected mapped application " + target)
    scoped = target.startswith("scope")
    start = 68 if scoped else 0
    prefix = start + 276 + (8 if target.endswith("64") else 0)
    return start, prefix, "scope" if scoped else "region"


def word_regions(s, phase, apps, packages, expected, check_sources, targets=None):
    targets = targets or dict.fromkeys(apps, "region64")
    require(targets.keys() == apps.keys(), "missing mapping targets")
    env = dict(PEL_OPT="guided", PEL_FACTS="auto", PEL_CACHE=str(s.work / "mapping-cache"), PEL_JOBS="1")
    for package in packages:
        s.example(package)
    outputs = {}
    projects = []
    objects = []
    inputs = {}
    for name in apps:
        start, prefix, _ = mapping_layout(targets[name])
        root = s.example(name)
        policy = s.share / "hol/clients" / (name + ".policy")
        policies = s.work / (name + "-policies")
        policies.mkdir()
        (policies / (name + ".json")).write_bytes(policy.read_bytes())
        kit = s.work / (name + "-linux")
        record = json.loads(s.run(s.pel, "build", "--app", root, "--policies", policies, "-o", kit,
                                  "--jobs", "1", "--json", env=env, name=phase + " build " + name))
        project, = (root / "build/program-1").glob("*/" + name)
        projects.append(project)
        build = project / "build"
        machine = build / name
        image = machine.read_bytes()
        proofs = {p.stem: sha(p) for p in sorted(build.glob("*.holproof"))}
        obj = kit / "linux-arm64" / (name + ".o")
        objects.append(obj)
        bundle = kit / (name + ".pack")
        record.update(image=image.hex(), machine_bytes=len(image), machine=sha(machine), code=sha(build / "program.bin"),
                      adapter=image[start + 276:prefix].hex(), proofs=proofs, bundle=sha(bundle), object=sha(obj))
        require(record["target"] == targets[name] and image[prefix:] == (build / "program.bin").read_bytes(), "wrong mapped callback")
        outputs[name] = record
        inputs[name] = (bundle, policy, image, build)
    hosts = REGIONS["clients"](s, objects, phase, expected, profile=True)
    independent = REGIONS["crosscheck"](s, projects)
    for name, (bundle, policy, image, build) in inputs.items():
        receipt = outputs[name]["verification"].copy()
        receipt.pop("object_sha256")
        command = [s.verifier, bundle, "--policy", policy, "--symbol", "pel_" + name]
        args = [flag for host in hosts for flag in ("--linked", host)]
        linked = json.loads(s.run(*command, *args, "--json", env={"PATH": "/no-tools"}, name=phase + " link " + name))
        matches = [dict(path=str(p), platform="linux-arm64", sha256=sha(p)) for p in hosts]
        require(linked == dict(receipt, linked=matches), "word mapping replay differs for " + name)
        outputs[name]["linked"] = REGIONS["reported_links"](matches)
        if s.crosscheck:
            s.regions.append((bundle, policy, linked, None))
        changed = s.work / (name + "-substitute")
        host = hosts[0].read_bytes()
        require(host.count(image) == 1, "ambiguous mapped image")
        pos = host.index(image) + (52 if targets[name].startswith("scope") else 280)
        changed.write_bytes(host[:pos] + bytes([host[pos] ^ 1]) + host[pos + 1:])
        bad = s.work / (name + "-rejected.o")
        denied = json.loads(s.run(*command, "--linked", changed, "--object", bad, "--json",
                                  env={"PATH": "/no-tools"}, reject="linked bytes differ", name=phase + " reject " + name))
        require(not denied["verified"] and not bad.exists(), "caller accepted a changed adapter")
    example = phase if phase in inputs else next(iter(apps))
    _, _, image, build = inputs[example]
    start, _, machine_name = mapping_layout(targets[example])
    position = 48 if start else 276
    bad = s.work / "bad-word.arm64"
    bad.write_bytes(image[:position] + bytes([image[position] ^ 32]) + image[position + 1:])
    logs = s.work / "bad-word-check"
    reason = machine_name + "_machine differs from "
    s.run(sys.executable, "-IB", s.share / "hol/checkall.py", "--go", s.bin / "pel-check", "--py", "all",
          "--jobs", "1", "--log", logs, "--image", build / (machine_name + "entry.holproof"), machine_name + "_machine", bad, build,
          reject=reason, name=phase + " reject conversion")
    require(all(reason + str(bad) in (logs / log).read_text() for log in ("go0.log", "py0.log")),
            "both interpreters must reject word conversion changes")
    check_sources(s, env)
    return dict(apps=outputs, independent=independent,
                clients={lang: sha(s.share / f"hol/clients/{phase}.{lang}") for lang in ("c", "rs")})


def release_mapped(root, system, logs):
    data = system["mapped"]
    require(data["workload"] == workload() and data["spans"] == span_workload(), "different mapped heap workload")
    record = release_regions(root, system, logs, "mapped", APPS, MUTANTS)
    return dict(record, workload=data["workload"], spans=data["spans"])


def release_regions(root, system, logs, phase, apps, mutants, targets=None):
    targets = targets or dict.fromkeys(apps, "region64")
    require(targets.keys() == apps.keys(), "missing mapping targets")
    formats = {"pel-linux-arm64-" + target + "-1" for target in targets.values()}
    data = system[phase]
    require(set(data["apps"]) == set(apps)
            and data["clients"] == {k: sha(root / f"hol/clients/{phase}.{k}") for k in ("c", "rs")},
            "different mapping clients or applications for " + phase)
    check_replay(phase, data["independent"], "all")
    require(f'PEL LINUX REGIONS {len(system["linux_regions"])}' in logs, "missing Linux mapping replay")
    symbols = {"pel_" + name for name in apps}
    executables = [phase + "-c", phase + "-rust"]
    receivers = [r for r in system["linux_regions"] if r["target"] in formats and r["symbol"] in symbols]
    require(len(receivers) == len(apps), "missing Linux word mapping")
    digest = HEAP["FW"]["digest"]
    hosts = None
    shared = {}
    prefix = None
    for name, (frame, helpers) in apps.items():
        target = targets[name]
        start, body, machine_name = mapping_layout(target)
        adapter = "050180d22108c59a" if target.endswith("64") else ""
        claims = THEOREMS if adapter else REGIONS["CLAIMS"] - {"pel_main_unique_data"}
        if start:
            claims = claims | SCOPE_THEOREMS
        row = data["apps"][name]
        spec, files, manifest, _, graph = APP["read_app"](root / "examples" / name)
        require(row["sources"] == {k: digest(v) for k, v in files.items()} and row["packages"] == graph
                and row["manifest_sha256"] == manifest and row["entry"] == spec["entry"] and row["name"] == name
                and row["target"] == spec["target"] == target, "different mapping program " + name)
        approval = root / "hol/clients" / (name + ".policy")
        policy = json.loads(approval.read_bytes())
        verified = row["verification"]
        image = bytes.fromhex(row["image"])
        require(row["verified"] and verified["verified"] and verified["target"] == policy["format"] == "pel-linux-arm64-" + target + "-1"
                and verified["symbol"] == "pel_" + name and verified["stack_bytes"] == policy["stack_bytes"] == frame
                and verified["policy_sha256"] == sha(approval) == row["policy_sha256"]
                and verified["object_sha256"] == row["objects"]["linux-arm64"] == row["object"]
                and verified["function_sha256"] == row["machine"] == digest(image)
                and len(image) == row["machine_bytes"] and len(image) > body and len(image) % 4 == 0
                and image[start + 276:body].hex() == row["adapter"] == adapter
                and (prefix is None or image[:start + 276] == prefix) and digest(image[body:]) == row["code"]
                and row["proof_bundle_bytes"] > 0 and verified["inference_steps"] > 0 and verified["proofs"] > 0
                and claims | {"pel_main_unique_" + policy["output"]} == set(verified["checked_theorems"])
                and all(len(bytes.fromhex(k)) == 32 for k in (row["object"], row["bundle"])),
                "incomplete mapped code " + name)
        prefix = image[:start + 276]
        proofs = row["proofs"]
        require({k for k in proofs if k.endswith("_body")} == {"main_body", *(k + "_body" for k in helpers)}
                and {"program", machine_name + "entry"} <= proofs.keys() and all(len(bytes.fromhex(v)) == 32 for v in proofs.values()),
                "different mapped helpers " + name)
        for part in ("vocab_" + k for k in HEAP["VOCAB"]) if "blocks" in graph else ():
            require(proofs[part] == shared.setdefault(part, proofs[part]), "different allocation proof " + part)
        if "columns" in graph:
            layout = ("grow_columns__pel_u64_body", "set_column__pel_u64_body") if "planes" in graph else ("grow_pair__pel_u64_body",)
            for part in (*layout, "copy_within__pel_u64_body"):
                key = (layout, part)
                require(proofs[part] == shared.setdefault(key, proofs[part]), "different layout proof " + part)
        expected = dict(verified, linked=row["linked"])
        del expected["object_sha256"]
        require(expected in receivers and [x["path"] for x in row["linked"]] == executables
                and all(x["platform"] == "linux-arm64" and len(bytes.fromhex(x["sha256"])) == 32 for x in row["linked"])
                and (hosts is None or hosts == row["linked"]), "different Linux caller " + name)
        hosts = row["linked"]
    profiles = {}
    for host in executables:
        row = system["linux_profiles"][host]
        require(host in system["linux"] and all(type(row[k]) is int and row[k] >= (0 if k == "cpu_ns" else 1)
                for k in ("wall_ns", "cpu_ns", "peak_kib")) and
                f'PEL LINUX PROFILE {host} {row["wall_ns"]} {row["cpu_ns"]} {row["peak_kib"]}' in logs,
                "missing guest profile " + host)
        profiles[host] = row
    commands = [c for c in system["commands"] if c["phase"] == phase]
    denied = [(phase + " reject " + k, item[-1]) for k, item in mutants.items()]
    example = phase if phase in apps else next(iter(apps))
    denied.append((phase + " reject conversion", mapping_layout(targets[example])[2] + "_machine differs from "))
    denied.extend((phase + " reject " + k, "linked bytes differ") for k in apps)
    ok = [f"{phase} {verb} {k}" for k in apps for verb in ("build", "link")] + ["independent region replay"]
    require(data["elapsed_seconds"] > 0 and all(c["status"] == int("rejection" in c) for c in commands)
            and all(sum(c["name"] == k and c["status"] == 0 for c in commands) == 1 for k in ok)
            and sorted((c["name"], c["rejection"]) for c in commands if "rejection" in c) == sorted(denied),
            "missing mapping checks for " + phase)
    return dict(apps=len(apps), rejections=len(denied), independent=data["independent"], profiles=profiles)
