import hashlib
import json
from pathlib import Path
import re
import runpy
import sys

ROOT = Path(__file__).resolve().parents[1]
library = runpy.run_path(str(ROOT / "hol/library.py"))
budget = runpy.run_path(str(ROOT / "hol/loopbudget.py"))
require = budget["require"]
ACCESS = {
    "insert": ["copy_within.s[src..src+count]"],
    "remove": ["copy_within.s[src..src+count]"],
    "extend": ["main.v.items[0..0]", "vec_extend.b[0..0]", "copy_from.dst[0..0]"],
    **{name: ["main.v.items[0..0]", "vec_" + name + ".b[0..0]"] for name in ("clear", "push", "set", "truncate")},
    "reserve": ["main.a[base..base+n]", "vec_reserve.a[base..base+n]", "copy_from.dst[0..0]"],
    "grow_push": ["main.a[base..base+n]", "copy_from.dst[0..0]", "vec_push.b[0..0]"],
}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def programs():
    for package in ("vectors", "vecuse"):
        folder = ROOT / "examples" / package
        _, exports, sources, *_ = library["inputs"](folder)
        for export in exports:
            base = re.sub(r"(8|64)$", "", export)
            files = library["project_files"](sources, export)
            yield export, files, ACCESS.get(base, [])


def install(project, files, windows):
    project.mkdir()
    for name, data in files.items():
        if name == "pel.toml" and windows is not None:
            data += ("read_windows = " + json.dumps(windows) + "\n").encode()
        (project / name).write_bytes(data)


def replay_args(projects, jobs, logs, checker):
    args = [sys.executable, "-I", "-B", ROOT / "hol/checkall.py", "--go", checker,
            "--py", "all", "--jobs", str(jobs), "--log", logs]
    dirs = []
    for app in projects:
        build = app / "build"
        entry = json.loads((build / "report.json").read_text())["contract_theorem"]
        require(entry in ("buffer_machine_code", "program_machine_code"), "unrecognized read window ABI")
        args.extend(("--image", build / "program.holproof", entry.removesuffix("_code"), build / "program.bin"))
        dirs.append(build)
    return args + dirs


ENTRY = ("insert8", "reserve64", "exchange8", "push64")
WIDTH = (8, 64)
CONTROL = ("ordinary", "permitted", "write")
REJECT = {
    "policy": "machine read window differs from policy",
    "claim": "buffer_read_code differs from policy",
    "callee": "cannot prove a permitted read",
    "caller": "callee read outside the accessible area",
    "duplicate": "duplicate read window",
    "unknown": "must refer to a reachable slice or owner",
    "parameter": "expected a scalar parameter",
    "overflow": "constant bound exceeds u64",
    "terms": "at most 32 terms",
    "target": "requires path",
    "lock": "main.read_window changed",
    "receipt": "no successful build receipt",
    "narrow": "cannot prove a permitted read",
    "unapproved": "reported read window differs from approval",
}
for width in WIDTH:
    REJECT["load" + str(width)] = "cannot prove a permitted read"


def probe(bits, read):
    load = "let previous = b[i];\n    " if read else ""
    body = f"""pub fn main(b: &mut [u{bits}], i: usize, x: usize) -> (r: usize)
    requires i < b.len(), x < 256
    ensures b == old(b).put(i, x as u{bits}), r == 0
{{
    {load}b[i] = x as u{bits};
    return 0;
}}
"""
    return {"pel.toml": b'path = "driver"\nexact = true\ntarget = "function"\n', "main.pel": body.encode()}


def expected(name):
    reg = r"r 0 <= p /\ p < r 0 + "
    head = r"(\(r:num -> num) (h:num -> num) p. "
    scale = "8 * " if name.endswith("64") else ""
    if name in ENTRY:
        regions = reg + r"8 * r 1 \/ r 2 <= p /\ p < r 2 + " + scale + "r 3"
        regions += r" /\ p < r 2 + " + scale + "load 8 h (r 0 + 8)"
        if name == "push64":
            regions += r" /\ r 2 + 8 * 0 <= p /\ p < r 2 + 8 * 0"
        if name == "reserve64":
            regions += r" /\ r 2 + 8 * r 4 <= p /\ p < r 2 + 8 * (r 4 + r 5)"
        if name == "exchange8":
            regions += r" \/ r 6 <= p /\ p < r 6 + r 7"
    else:
        if name.startswith("ordinary"):
            return None
        lo, hi = ("r 2", "(r 2 + 1)") if name.startswith("permitted") else ("0", "0")
        regions = reg + scale + "r 1 /\\ r 0 + " + scale + lo + " <= p /\\ p < r 0 + " + scale + hi
    return head + regions + ")"


def windows(s):
    projects, records, packages = [], {}, {}
    fast = {"PEL_FAST": "1", "PEL_NO_DIAGNOSE": "1"}

    def reject(tag, *cmd):
        s.run(*cmd, env=fast, reject=REJECT[tag], name="reject window " + tag)

    def build(name, files, rules, deliver=False):
        app = s.work / name
        install(app, files, rules)
        projects.append(app)
        s.run(s.pel, "build", app, env=fast, name="window " + name)
        if deliver:
            s.run(s.pel, "approve", app, "--all")
            s.run(s.pel, "build", app, env=fast, name="approved window " + name)
        report = json.loads(s.run(s.pel, "report", app, "--json"))
        image = (app / "build/program.bin").read_bytes()
        entry = report["contract_theorem"]
        claim = entry.replace("_machine_code", "_read_code") if rules is not None else None
        require(report["exact"] and not report["assumptions"] and not report["open"] and not report["given"]
                and report.get("read_window") == expected(name) and report.get("read_window_theorem") == claim
                and report["targets"][0]["sha256"] == digest(image), "invalid window report for " + name)
        row = records[name] = dict(image=digest(image), size=len(image), stack=report["stack_bytes"], entry=entry,
                                   window=report.get("read_window"), claim=claim)
        if not deliver:
            return
        policy, bundle = s.work / (name + ".policy"), s.work / (name + ".bundle")
        s.run(s.verifier, "--write-policy", app, "-o", policy, name="window policy " + name)
        s.run(s.verifier, "--pack", app, "-o", bundle, name="window pack " + name)
        checked = json.loads(s.run(s.verifier, bundle, "--policy", policy, "--json",
                                   name="window replay " + name, env={"PATH": "/no-tools"}))
        data = json.loads(policy.read_bytes())
        require(report["approval"] == "all" and data["read_window"] == expected(name)
                and ("main.read_window " + digest(expected(name).encode())) in (app / "approved.lock").read_text().splitlines(),
                name + " lacks the approved window")
        row.update(receipt=checked, policy=digest(policy.read_bytes()), pinned=data["theorem_sha256"])
        packages[name] = bundle, policy

    library_cases = {name: (files, rules) for name, files, rules in programs() if name in ENTRY}
    for bits in WIDTH:
        suffix = str(bits)
        for kind, rules in zip(CONTROL, (None, ["main.b[i..i+0+1]"], ["main.b[0..0]"])):
            build(kind + suffix, probe(bits, kind != "write"), rules, kind == "permitted" and bits == 64)
        blocked = s.work / ("load" + suffix)
        install(blocked, probe(bits, True), ["main.b[0..0]"])
        reject("load" + suffix, s.pel, "build", blocked)
    for name in ENTRY:
        build(name, *library_cases[name], deliver=True)

    locked = s.work / "permitted64"
    report = locked / "build/report.json"
    original = report.read_bytes()
    report.write_bytes(original.replace(b"program_read_code", b"buffer_read_code"))
    reject("unapproved", s.verifier, "--write-policy", locked, "-o", s.work / "altered.policy")
    report.write_bytes(original)
    bundle, policy = packages[ENTRY[0]]
    wrong = s.work / "mismatch.policy"
    for tag in ("policy", "claim"):
        data = json.loads(policy.read_bytes())
        if tag == "claim":
            data["theorem_sha256"]["buffer_read_code"] = "0" * 64
        else:
            data["read_window"] = data["read_window"].replace("load 8 h (r 0 + 8)", "r 3")
        wrong.write_text(json.dumps(data, indent=2) + "\n")
        reject(tag, s.verifier, bundle, "--policy", wrong)
    invalid = {
        "duplicate": ["main.b[0..0]"] * 2,
        "unknown": ["other.b[0..0]"],
        "parameter": ["main.b[b..0]"],
        "overflow": ["main.b[0..18446744073709551615+1]"],
        "terms": ["main.b[0.." + "+".join(["i"] * 33) + "]"],
        "target": [],
        "callee": ["copy_within.s[0..0]"],
        "caller": ["main.v.stack[0..0]"],
    }
    for tag, rules in invalid.items():
        dest = s.work / tag
        files = library_cases["insert8"][0] if tag == "callee" else probe(64, False)
        if tag == "caller":
            files = library_cases["exchange8"][0]
        if tag == "target":
            files["pel.toml"] = b'path = "driver"\nexact = true\n'
        install(dest, files, rules)
        reject(tag, s.pel, "build", dest)

    replay = s.run(*replay_args(projects, 2, s.work / "logs", s.bin / "pel-check"),
                   name="window dual").decode().strip().splitlines()[-1]
    budget["check_replay"]("read windows", replay, "all")
    for tag, project in (("lock", locked), ("narrow", s.work / "permitted8")):
        path = project / "pel.toml"
        path.write_text(path.read_text().replace("i..i+0+1", "0..0"))
        reject(tag, s.pel, "build", project)
        if tag == "lock":
            reject("receipt", s.pel, "report", project, "--json")
    s.example("vec")
    kit, _, _, _ = record_library(s, "windows", "windows", fixed=True)
    return dict(programs=records, independent=replay, rejected=REJECT, library=kit)


def release_windows(root, system, logs):
    data = system["windows"]
    rows, summary = data["programs"], data["independent"]
    wanted = set(ENTRY) | {kind + str(w) for kind in CONTROL for w in WIDTH}
    require(rows.keys() == wanted and data["rejected"] == REJECT, "missing read window cases")
    success = [c["name"] for c in system["commands"] if c["status"] == 0]
    rejected = {c["name"]: c.get("rejection") for c in system["commands"] if c["status"] == 1}
    require(all(rejected.get("reject window " + k) == v for k, v in REJECT.items()), "missing window rejection")
    budget["check_replay"]("read windows", summary, "all")
    traces, steps, size = map(int, re.findall(r"\d+", summary)[:3])
    require(traces > len(rows) and size > steps > 0 and success.count("window dual") == 1, "missing dual replay")
    for name, row in rows.items():
        entry = "buffer_machine_code" if name in ENTRY else "program_machine_code"
        claim = entry.replace("_machine_code", "_read_code") if expected(name) else None
        require(success.count("window " + name) == 1 and row["window"] == expected(name)
                and row["claim"] == claim and row["entry"] == entry and 0 < row["size"] and row["size"] % 4 == 0
                and row["stack"] > 0 and re.fullmatch("[a-f0-9]{64}", row["image"]), "invalid window for " + name)
        if name not in ENTRY and name != "permitted64":
            continue
        receipt = row["receipt"]
        require(all(success.count(prefix + name) == 1 for prefix in
                    ("approved window ", "window policy ", "window pack ", "window replay "))
                and receipt["verified"] and receipt["function_sha256"] == row["image"]
                and receipt["policy_sha256"] == row["policy"] and receipt["stack_bytes"] == row["stack"]
                and receipt["shared_model_proofs"] == 0 and 0 < receipt["proofs"] <= traces
                and 0 < receipt["inference_steps"] <= steps
                and {claim, entry, "program_read_window", "program_read_code"} <= set(receipt["checked_theorems"])
                and set(receipt["checked_theorems"]) == set(row["pinned"])
                and all(re.fullmatch("[a-f0-9]{64}", v) and v != "0"*64 for v in row["pinned"].values()),
                "incomplete window receipt for " + name)
    for w in WIDTH:
        plain, ok, store = (rows[k + str(w)] for k in CONTROL)
        require(plain["image"] == ok["image"] != store["image"] and plain["size"] == ok["size"] == store["size"] + 4
                and plain["stack"] == ok["stack"] == store["stack"], "load did not survive in the control pair")
    checked = runpy.run_path(str(root / "hol/fieldcheck.py"))["checked_record_proofs"]
    kit = data["library"]
    _, entries, _, _, evidence = checked(root, kit, "windows", "windows", 2)
    require(set(entries) == {"windows_read", "windows_write"}
            and all(row["read_window"] and {"buffer_read_code", "program_read_code", "program_read_window"}
                    <= row["theorem_sha256"].keys() for row in entries.values()), "window library lost the stronger claim")
    linked = [e["sha256"] for e in kit["linked"]]
    hosts = [(i, r) for i, r in enumerate(system["linux_receivers"]) if r["name"] == "windows"]
    require({"windows-host", "windows-host-rust"} <= set(system["linux"]) and len(hosts) == 1
            and all(r["phase"] == "windows" and r["policy_sha256"] == kit["policy_sha256"]
                    and r["exports"] == len(entries) and r["linked"] == 4 and r["images"] == linked
                    and f"PEL LINUX CHECKED /libraries-{i} 4" in logs.splitlines() for i, r in hosts)
            and sorted(e["platform"] for e in kit["linked"]) == ["linux-arm64"]*2 + ["macos-arm64"]*2
            and len(set(linked)) == 4 and all(re.fullmatch("[a-f0-9]{64}", v) for v in linked),
            "incomplete window library links or receiver")
    return dict(programs=len(rows), packages=len(ENTRY) + 1, traces=traces, steps=steps, bytes=size, rejected=len(REJECT),
                exports=len(entries), linked=len(linked), library_proof_sha256=evidence, library_replay=kit["independent"])
