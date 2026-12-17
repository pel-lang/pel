from pathlib import Path
import hashlib
import json
import re
import runpy

ROOT = Path(__file__).resolve().parents[1]
NAMES = ("nested", "variants")
MODES = ("lean", "lean", "values", "lean")
DENIED = "stack requirement differs from policy"


def require(ok, why):
    if not ok:
        raise ValueError(why)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def frames_app(s, name):
    tag = "lean-" + name
    plain, lean = (ROOT / "hol/clients" / (n + ".policy") for n in (name, name + "-lean"))
    app, framed, _, first = s.component(name, name, policy=plain, tag=tag, env={"PEL_OPT": "values"})
    bodies = {name + "_" + p.parent.parent.name: p.read_bytes().hex() for p in app.glob("build/library-1/*/*/build/program.bin")}
    builds = []
    for i, mode in enumerate(MODES):
        kit = s.work / (tag + "-" + str(i))
        policy = lean if mode == "lean" else plain
        report = json.loads(s.run(s.pel, "build", "--lib", app, "--policy", policy, "-o", kit,
                                  "--jobs", "2", "--json", name=f"{tag} {mode} {i}", env={"PEL_OPT": mode}))
        require(report["verified"] is True and report["policy_sha256"] == digest(policy.read_bytes()),
                "unreviewed frame change")
        builds.append(dict(mode=mode, code=report["body_sha256"], work=report["proof_work"]))
    result, _, _, _ = record_project(s, app, kit, lean, dict(code=report["body_sha256"]), name, tag,
                                      whole=True, slices=True, approval=name + "-lean")
    for key, folder, policy in (("old policy", kit, plain), ("new policy", framed, lean)):
        s.run(s.verifier, "--library", folder, "--policy", policy, "--json", env={"PATH": "/no-tools"},
              reject=DENIED, name=f"{tag} {key}")
    return dict(result, before=first["code"], bodies=bodies, builds=builds)


def check_app(root, name, data):
    stored = json.loads((root / "experiments/devloop" / (name + "-m109.json")).read_bytes())[name]
    if name == "nested":
        stored = stored["values"]
    require(data["before"] == stored["code"] and data["bodies"].keys() == stored["code"].keys(),
            "wrong reference code")
    source = json.loads((root / "hol/clients" / (name + ".policy")).read_bytes())
    check = runpy.run_path(str(root / "hol/fieldcheck.py"))["checked_record_proofs"]
    raw, entries, units, sizes, evidence = check(root, data, name, name, 6, whole=True, slices=True, approval=name + "-lean")
    require(json.loads(raw) == dict(source, exports=entries) and entries.keys() == source["exports"].keys()
            and data["translations"] == stored["translations"], "changed library interface")
    total = 0
    for symbol, entry in entries.items():
        old = source["exports"][symbol]
        before, after = (e["theorem_sha256"] for e in (old, entry))
        require(old["stack_bytes"] == 96 and entry == dict(old, stack_bytes=0, theorem_sha256=after)
                and before.keys() == after.keys()
                and {k for k in before if before[k] != after[k]} == {"program_machine_code", "program_read_window", "program_read_code"},
                "unexpected change in the accepted function " + symbol)
        code = bytes.fromhex(data["bodies"][symbol])
        prefix = (0xD10183FF, 0xF90003FD, 0xF90007FE, 0x1000001D + ((len(code) - 12) // 4 << 5))
        suffix = (0xF94003FD, 0xF94007FE, 0x910183FF, 0xD65F03C0)
        words = tuple(int.from_bytes(code[i:i+4], "little") for i in range(0, len(code), 4))
        require(digest(code) == data["before"][symbol] and words[:4] == prefix and words[-4:] == suffix
                and len(code) == data["functions"][symbol]["bytes"] + 28
                and digest(code[16:-16] + code[-4:]) == data["code"][symbol], "unexpected frame transformation " + symbol)
        total += len(code)
    require([b["mode"] for b in data["builds"]] == list(MODES), "missing frame switches")
    previous = "values"
    hits = []
    for b in data["builds"]:
        require(b["code"] == (data["before"] if b["mode"] == "values" else data["code"])
                and b["work"].keys() == entries.keys(), "stale code after changing frames")
        fresh = {"main_body", "main_code", "main_facts", "program"} if previous != b["mode"] else set()
        count = 0
        for symbol, cost in b["work"].items():
            require(cost["regenerated"] == sorted(fresh) and cost["reused"] == sorted(units[symbol]["proofs"].keys() - fresh)
                    and type(cost["bytes"]) is int and cost["bytes"] > 0, "wrong proof reuse " + symbol)
            count += len(cost["reused"])
        hits.append(count)
        previous = b["mode"]
    return dict(before=total, after=total - len(entries)*28, exports=len(entries), proofs=evidence,
                policy=data["policy_sha256"], hits=hits, independent=data["independent"])


def lean(s):
    return {name: frames_app(s, name) for name in NAMES}


def release_lean(root, system, logs):
    results = {}
    images = set()
    commands = [c for c in system["commands"] if c["phase"] == "lean"]
    require(system["lean"].keys() == set(NAMES) | {"elapsed_seconds"} and all(c["status"] == int("rejection" in c) for c in commands),
            "incomplete frame tests")
    rejected = [(c["name"], c["rejection"]) for c in commands if "rejection" in c]
    expected = [(f"lean-{n} {k} policy", DENIED) for n in NAMES for k in ("old", "new")]
    require(sorted(rejected) == sorted(expected), "missing incompatible frame approval tests")
    for name in NAMES:
        tag = "lean-" + name
        data = system["lean"][name]
        result = results[name] = check_app(root, name, data)
        positive = [f"build {tag}", f"replay {tag} functions"] + [f"{tag} {m} {i}" for i, m in enumerate(MODES)]
        require(all(sum(c["name"] == key and c["status"] == 0 for c in commands) == 1 for key in positive), "missing frame build or replay")
        guests = [(i, r) for i, r in enumerate(system["linux_receivers"]) if r["name"] == name and r["phase"] == "lean"]
        linked = [item["sha256"] for item in data["linked"]]
        require(len(guests) == 1 and {tag + "-host", tag + "-host-rust"} <= set(system["linux"])
                and len(set(linked)) == 4 and all(re.fullmatch("[a-f0-9]{64}", h) and h != "0"*64 for h in linked)
                and sorted(x["platform"] for x in data["linked"]) == ["linux-arm64"]*2 + ["macos-arm64"]*2
                and not images.intersection(linked)
                and all(r["policy_sha256"] == result["policy"] and r["images"] == linked and r["linked"] == 4
                        and r["exports"] == result["exports"] and f"PEL LINUX CHECKED /libraries-{i} 4" in logs.splitlines()
                        for i, r in guests), "incomplete linked replay " + name)
        images.update(linked)
    return results
