from pathlib import Path
import json
import re
import runpy
import sys


ROOT = Path(__file__).resolve().parents[1]
F = runpy.run_path(str(ROOT / "hol/fieldcheck.py"))
require, canonical, digest, sha = (F[k] for k in ("require", "canonical", "digest", "sha"))
SPECS = {
    "wordvalues_fits": (["&[u8]", *["usize"] * 4], "usize", 96, ""),
    **{"wordvalues_read" + suffix: (["&[u8]", "usize", "usize"], "usize", 96, "") for suffix in ("be", "le")},
    **{"wordvalues_write" + suffix: (["&mut [u8]", *["usize"] * 3], "usize", 96, "s") for suffix in ("be", "le")},
}
POLICY = {
    "width": "a value must fill one or two registers",
    "padded": "implicit padding",
    "reorder": "library artifact differs:",
    "output": "value result must fill one register",
    "position": "value parameters differ from proved registers",
    "absent": "unknown, duplicate or incompatible callback",
    "different": "unknown, duplicate or incompatible callback",
    "duplicate": "unknown, duplicate or incompatible callback",
    "selector": "library artifact differs:",
    "fields": "invalid or duplicate value field",
    "member": "library artifact differs:",
}
CHANGES = {
    "binding": ("h", "uint32_t field_status", "uint16_t field_status"),
    "return": ("rs", "-> PelValueReply;", "-> usize;"),
    "table": ("h", "case 0: return wordvalues_readbe", "case 0: return wordvalues_readle"),
    "failure": ("rs", "_ => ::core::option::Option::None", "_ => ::core::option::Option::Some(wordvalues_readle)"),
}
IMAGES = {"program": ("readbe", "", "program_machine"), "xprogram": ("writele", ".x86_64", "xprogram_machine")}


def mutate(value, key):
    fields = value["types"]["Reply"]
    callbacks = value["callbacks"]["Read"]
    read = value["functions"]["readbe"]
    if key == "width":
        fields[1]["type"] = "u16"
    elif key == "padded":
        fields[0]["type"] = "u16"
    elif key == "reorder":
        fields.reverse()
    elif key == "output":
        for target in callbacks:
            value["functions"][target]["result"] = "Window"
    elif key == "position":
        read["parameters"].reverse()
    elif key == "absent":
        callbacks[0] = "missing"
    elif key == "different":
        callbacks[1] = "writele"
    elif key == "duplicate":
        callbacks[1] = callbacks[0]
    elif key == "selector":
        callbacks.reverse()
    elif key == "fields":
        fields[1]["name"] = fields[0]["name"]
    elif key == "member":
        fields[0]["name"] = "length"
    else:
        raise ValueError(key)


def wordvalues(s):
    tag = "wordvalues"
    env = {"PEL_OPT": "registers", "PEL_FACTS": "auto", "PEL_FAST": "1", "PEL_CACHE": str(s.work / "value-cache")}
    app, kit, policy, built = s.component(tag, tag, tag=tag, policy=ROOT / "hol/clients/wordvalues.policy", env=env)
    data, roots, _, _ = record_project(s, app, kit, policy, built, tag, tag, whole=True, slices=True, dual=True, values=True)
    for key, reason in POLICY.items():
        trial = json.loads(policy.read_bytes())
        mutate(trial["values"], key)
        path = s.work / (key + ".policy")
        path.write_bytes(canonical(trial))
        s.run(s.verifier, "--library", kit, "--policy", path, "--json", env={"PATH": "/no-tools"},
              reject=reason, name=tag + " reject " + key)
    for key, (ext, old, new) in CHANGES.items():
        path = kit / (tag + "." + ext)
        saved = path.read_bytes()
        require(old.encode() in saved, "missing value binding " + key)
        try:
            path.write_bytes(saved.replace(old.encode(), new.encode(), 1))
            s.run(s.verifier, "--library", kit, "--policy", policy, "--json", env={"PATH": "/no-tools"},
                  reject="library artifact differs: " + path.name, name=tag + " reject " + key)
        finally:
            path.write_bytes(saved)
    for proof, (name, suffix, machine) in IMAGES.items():
        folder = roots[tag + "_" + name]
        body = (folder / (name + suffix)).read_bytes()
        trial = s.work / (proof + ".bin")
        trial.write_bytes(bytes([body[0] ^ 1]) + body[1:])
        logs = s.work / ("rejected-" + proof)
        reason = machine + " differs from "
        s.run(sys.executable, "-IB", s.share / "hol/checkall.py", "--go", s.bin / "pel-check", "--py", "all",
              "--jobs", "1", "--log", logs, "--image", folder / (proof + ".holproof"), machine, trial, folder,
              reject=reason, name=tag + " reject " + proof)
        require(all(reason + str(trial) in (logs / log).read_text() for log in ("go0.log", "py0.log")),
                "both checkers must reject " + proof)
    data["clients"] = {ext: sha(ROOT / ("hol/clients/wordvalues." + ext)) for ext in ("c", "rs")}
    return data


def release_wordvalues(root, system, logs):
    tag = "wordvalues"
    data = system[tag]
    raw, entries, units, _, evidence = F["checked_record_proofs"](
        root, data, tag, tag, len(SPECS), whole=True, dual=SPECS, values=True)
    values = json.loads(raw)["values"]
    inputs = runpy.run_path(str(root / "hol/library.py"))["library_inputs"](root / "examples/wordvalues")
    require(values == inputs[-1] and digest(canonical(values)) == data["values_sha256"]
            and data["clients"] == {ext: sha(root / ("hol/clients/wordvalues." + ext)) for ext in ("c", "rs")}
            and data["bindings"] == {tag + "." + ext: sha(root / ("hol/clients/wordvalues.bindings." + ext)) for ext in ("h", "rs")}
            and data["translations"] > 0 and all("values" in x["proofs"] for x in units.values()),
            "invalid value interface evidence")
    rejected = dict(POLICY)
    rejected.update({k: "library artifact differs: wordvalues." + ext for k, (ext, _, _) in CHANGES.items()})
    rejected.update({k: m + " differs from " for k, (_, _, m) in IMAGES.items()})
    commands = [c for c in system["commands"] if c["phase"] == tag]
    require(all(c["status"] == int("rejection" in c) for c in commands)
            and sorted((c["name"], c["rejection"]) for c in commands if "rejection" in c) ==
            sorted((tag + " reject " + k, v) for k, v in rejected.items())
            and all(sum(c["name"] == k and c["status"] == 0 for c in commands) == 1
                    for k in ("build wordvalues", "replay wordvalues functions")), "wrong value checks")
    guests = [(i, r) for i, r in enumerate(system["linux_receivers"]) if r["name"] == r["phase"] == tag]
    linked = [item["sha256"] for item in data["linked"]]
    platforms = [os + "-" + arch for os in ("linux", "macos") for arch in ("arm64", "x86_64")]
    tests = {tag + "-" + arch + suffix for arch in ("host", "x86") for suffix in ("", "-rust")}
    require(len(guests) == 1 and tests <= set(system["linux"])
            and len(set(linked)) == 8 and all(re.fullmatch("[a-f0-9]{64}", h) and h != "0" * 64 for h in linked)
            and sorted(x["platform"] for x in data["linked"]) == sorted(platforms * 2)
            and all(r["policy_sha256"] == data["policy_sha256"] and r["images"] == linked and r["linked"] == 8
                    and r["exports"] == len(entries) and f"PEL LINUX CHECKED /libraries-{i} 8" in logs.splitlines()
                    for i, r in guests), "incomplete value replay")
    return dict(exports=len(entries), rejections=len(rejected), evidence=evidence, independent=data["independent"],
                callbacks=values["callbacks"], bytes={k: [v["image"][0], v["x86_image"][0]] for k, v in units.items()})
