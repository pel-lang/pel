from pathlib import Path
import re
import runpy
import sys


ROOT = Path(__file__).resolve().parents[1]
F = runpy.run_path(str(ROOT / "hol/fieldcheck.py"))
require, sha = F["require"], F["sha"]
EDITS = {
    "capacity": ("write", "x.data[0..x.data.len()]", "x.data[0..x.data.capacity()]", "this assert"),
    "overlap": ("rotate", "first = &mut x.data[0..1]", "first = &mut x.data[0..2]", "this assert"),
    "empty": ("key", "let bytes = move x.data;", "let bytes = move x.data; let p = &x.data[0..0];", "empty after move"),
    "borrow": ("key", "let bytes = move x.data;",
               "let p = &x.data[0..0]; let bytes = move x.data; let n = p.len();", "part p is live"),
    "alias": ("write", "let bytes = &mut x.data", "let bytes = &x.data", "incompatible element type or permission"),
    "shared": ("pair", "let byte = &mut x.data", "let byte = &x.data", "cannot write through the read-only borrow"),
    "read": ("pair", "let previous = key[0];", "let p = &x.data[at..at + 1]; let previous = key[0]; let seen = p[0];", "this assert"),
    "transfer": ("key", "let bytes = move x.data;", "let b = move x.keys; x.keys = move b; let bytes = move x.data;",
                 "part selected is live"),
}


def fieldviews(s):
    pkg = s.example("borrows")
    env = dict(PEL_OPT="guided", PEL_FACTS="auto", PEL_FAST="1", PEL_JOBS="1", PEL_CACHE=str(s.work / "fv-cache"))
    policy = s.share / "hol/clients/fieldviews.policy"
    app, kit, _, built = s.component("fieldviews", "fieldviews", policy=policy, tag="field-views", env=env)
    info, roots, _, _ = record_project(s, app, kit, policy, built, "fieldviews", "field-views", fixed=True)
    for label, (name, old, new, reason) in EDITS.items():
        target = app / (name + ".pel")
        source = target.read_text()
        require(source.count(old) == 1, "ambiguous borrow edit " + label)
        target.write_text(source.replace(old, new))
        output = s.work / ("invalid-" + label)
        try:
            s.run(s.pel, "build", "--lib", app, "--policy", policy, "-o", output, "--jobs", "1", "--json",
                  env=env, reject=reason, name="field range reject " + label)
            require(not output.exists(), "incorrect field loan delivered a library")
        finally:
            target.write_text(source)
    for op in ("write", "pair"):
        build = roots["fieldviews_" + op]
        wrong = s.work / (op + ".arm64")
        code = (build / "program.bin").read_bytes()
        wrong.write_bytes(code[:-4] + bytes(4))
        logs = s.work / (op + "-logs")
        why = "buffer_machine differs from "
        s.run(sys.executable, "-IB", s.share / "hol/checkall.py", "--go", s.bin / "pel-check", "--py", "all",
              "--jobs", "1", "--log", logs, "--image", build / "program.holproof", "buffer_machine", wrong, build,
              reject=why, name="field image reject " + op)
        require(all(why + str(wrong) in (logs / name).read_text() for name in ("go0.log", "py0.log")),
                "both verifiers must reject the changed image")
    return dict(verified=info, package=sha(pkg / "parts.peli"))


def release_fieldviews(root, system, logs):
    data = system["fieldviews"]
    require(data["elapsed_seconds"] > 0 and data["package"] == sha(root / "examples/borrows/parts.peli"),
            "wrong field view inputs")
    lib = data["verified"]
    raw, entries, units, _, evidence = F["checked_record_proofs"](root, lib, "fieldviews", "fieldviews", 4)
    hosts = [v["sha256"] for v in lib["linked"]]
    guests = [(i, r) for i, r in enumerate(system["linux_receivers"]) if r["phase"] == "fieldviews" and r["name"] == "fieldviews"]
    require({"field-views-host", "field-views-host-rust"} <= set(system["linux"]) and lib["translations"] > 0
            and sorted(v["platform"] for v in lib["linked"]) == ["linux-arm64"] * 2 + ["macos-arm64"] * 2
            and len(set(hosts)) == 4 and all(re.fullmatch("[0-9a-f]{64}", x) for x in hosts)
            and len(guests) == 1 and all(
                r["images"] == hosts and r["linked"] == 4 and r["exports"] == len(entries) and r["policy_sha256"] == F["digest"](raw)
                and f"PEL LINUX CHECKED /libraries-{i} 4" in logs.splitlines() for i, r in guests),
            "missing field view clients")
    expected = [("field range reject " + name, row[-1]) for name, row in EDITS.items()]
    expected.extend(("field image reject " + op, "buffer_machine differs from ") for op in ("write", "pair"))
    commands = [cmd for cmd in system["commands"] if cmd["phase"] == "fieldviews"]
    require(all(cmd["status"] == int("rejection" in cmd) for cmd in commands)
            and all(sum(c["name"] == k and c["status"] == 0 for c in commands) == 1
                    for k in ("build field-views", "replay field-views functions"))
            and sorted((cmd["name"], cmd["rejection"]) for cmd in commands if "rejection" in cmd) == sorted(expected),
            "missing field lifetime test")
    return dict(exports=len(entries), rejections=len(expected), evidence=evidence, independent=lib["independent"],
                bytes={name: v["image"][0] for name, v in units.items()})
