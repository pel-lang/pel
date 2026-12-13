import argparse
from concurrent.futures import ThreadPoolExecutor
import gzip
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import threading
import time

ROOT = Path(__file__).resolve().parents[1]


def sha(path):
    h = hashlib.sha256()
    with path.open("rb") as source:
        for chunk in iter(lambda: source.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def snapshot(work):
    files = subprocess.check_output(["git", "ls-files", "--cached", "--others", "--exclude-standard", "-z"],
                                    cwd=ROOT).decode().split("\0")
    manifest = []
    for name in sorted(set(files) - {""}):
        source = ROOT / name
        if source.is_symlink():
            raise SystemExit(f"unexpected symlink in source snapshot at {name}")
        if source.is_file():
            dest = work / name
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(source, dest)
            manifest.append(f"{sha(dest)}  {name}\n")
    return "".join(manifest)


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def archive_tools(tools, archive):
    with archive.open("xb") as output, gzip.GzipFile(filename="", mode="wb", fileobj=output, mtime=0) as compressed:
        with tarfile.open(mode="w|", fileobj=compressed) as tar:
            for path in [tools, *sorted(tools.rglob("*"))]:
                entry = tar.gettarinfo(str(path), arcname=str(path.relative_to(tools.parent)))
                entry.uid = entry.gid = entry.mtime = 0
                entry.uname = entry.gname = ""
                entry.mode = 0o755 if entry.isdir() or entry.mode & 0o111 else 0o644
                if entry.isdir():
                    tar.addfile(entry)
                else:
                    require(entry.isfile(), f"unexpected file in installation at {path}")
                    with path.open("rb") as data:
                        tar.addfile(entry, data)


def systems_result(system, logs):
    phases = ["library", "registers", "portability", "conversions", "signed", "loops", "buffers", "wordbuf", "slices",
              "paired", "packet", "ownership", "abstraction", "streams", "packages", "modules", "storage", "actors", "services", "files", "loans", "allocations", "generics"]
    require(all(f"Passed {name} in " in logs and name in system for name in phases), "incomplete systems phases")
    reports = system["linux_receivers"]
    cases = set(system["linux"])
    require(len(cases) == len(system["linux"]) >= 1014 and len(reports) >= 23 and
            f"PEL LINUX PASS {len(system['linux'])}" in logs and f"PEL LINUX LIBRARIES {len(reports)}" in logs,
            "Linux library replay or execution incomplete")
    loans = system["loans"]
    require(len(loans["valid"]) >= 8 and len(loans["rejected"]) >= 17
            and set(loans["proofs"]) == {"swap", "index"} and set(loans["restored"]) == {"driver", "old"}
            and all({"program_machine_code", "xprogram_machine_code"} <= set(r["checked_theorems"])
                    for r in loans["proofs"].values())
            and "pel_main_unique_s" in loans["proofs"]["swap"]["checked_theorems"]
            and sum(c.get("rejection", "").endswith("bounds of p") for c in system["commands"]
                    if c["name"].startswith("build cache_")) == 2, "incomplete slice borrow checks")
    arena = system["allocations"]
    require(len(arena["linked"]) == 8 and arena["c_triples"] == 42768 and arena["rust_cases"] == 65536
            and arena["rejected_translations"] >= 600 and len(arena["valid"]) >= 4
            and {"escape", "failed", "missing", "past", "conflict", "readonly", "corrupt"} <= set(arena["rejected"])
            and {"scratch-arm64", "scratch-arm64-rust", "scratch-x86_64", "scratch-x86_64-rust"} <= cases
            and any(r["name"] == "scratch" and r["exports"] == 4 and r["linked"] == 8
                    and r["policy_sha256"] == arena["policy_sha256"] for r in reports),
            "incomplete scoped allocation checks")
    generic = system["generics"]
    require(len(generic["rejected"]) >= 13 and generic["comparison_edits"] == 3
            and set(generic["search"]["dependencies"]) == {"elements"}
            and generic["search"]["dependencies"] == generic["edit"]["dependencies"]
            and generic["scalar"]["verified"], "incomplete executable generic checks")
    for name, count, comparisons in (("search", 5, 640), ("edit", 2, 340)):
        client = generic[name]
        require(len(client["linked"]) == 8 and client["c_cases"] == 16899 and client["rust_cases"] == 65536
                and client["rejected_translations"] >= comparisons
                and all(f"{name}-{arch}{suffix}" in cases for arch in ("arm64", "x86_64") for suffix in ("", "-rust"))
                and any(r["name"] == name and r["exports"] == count and r["linked"] == 8
                        and r["policy_sha256"] == client["policy_sha256"] for r in reports),
                f"incomplete generic client {name}")
    abi = system["registers"]
    require(abi["abi"] == "arm64-registers-1" and len(abi["parameters"]) == 6 and len(abi["linked"]) == 4 and
            {"words", "words-rust", "bytekit0-rust", "bytekit1-rust"} <= cases and
            any(r["name"] == "words" and r["exports"] == 6 and r["linked"] == 4 and
                r["policy_sha256"] == abi["policy_sha256"] for r in reports) and
            {"function parameters differ from policy", "unexpected uniqueness claim for pel_main_unique_present",
             "unsupported function register layout"} <= {r.get("rejection") for r in system["commands"]},
            "incomplete register ABI or client checks")
    conversions = system["conversions"]
    require(len(conversions["linked"]) == 4 and {"netword", "netword-rust"} <= cases
            and conversions["exhaustive_u16"] == 65536 and conversions["c_cases"] == 151862
            and conversions["rust_cases"] == 131072 and
            any(r["name"] == "netword" and r["exports"] == 8 and r["linked"] == 4 and
                r["policy_sha256"] == conversions["policy_sha256"] for r in reports)
            and set(conversions["narrowing"]) == {"u8", "u16", "u32"}
            and all(receipt["verified"] and "program_machine_code" in receipt["checked_theorems"]
                    and {"postcondition does not follow", "what widen requires does not follow"} <=
                    {r.get("rejection") for r in system["commands"] if r["name"].startswith(f"invalid {ty} ")}
                    for ty, receipt in conversions["narrowing"].items()),
            "incomplete byte conversion or network order checks")
    signed = system["signed"]
    require(len(signed["linked"]) == 8 and signed["c_pairs"] == 1048832 and signed["rust_pairs"] == 131072
            and signed["rejected_translations"] >= 2000 and len(signed["typed"]) == 7
            and {"signed-arm64", "signed-arm64-rust", "signed-x86_64", "signed-x86_64-rust"} <= cases
            and any(r["name"] == "signed32" and r["exports"] == 12 and r["linked"] == 8
                    and r["policy_sha256"] == signed["policy_sha256"] for r in reports)
            and {"function result type differs from policy", "library artifact differs: signed32.rs",
                 "library artifact differs: signed32.h"} <= {r.get("rejection") for r in system["commands"]}
            and {"upper", "lower", "negate", "intermediate", "branch", "literal", "mix", "widen",
                 "conditional", "partition", "rebuild", "entry", "approval", "target"} <=
            {r["name"].removeprefix("invalid signed ") for r in system["commands"]
             if r["name"].startswith("invalid signed ") and r.get("rejection")},
            "incomplete signed integer checks")
    loops = system["loops"]
    require(len(loops["linked"]) == 8 and loops["c_cases"] == 65810 and loops["rust_cases"] == 65536
            and len(loops["x86_bytes"]) == 7 and max(loops["x86_bytes"].values()) <= 64
            and loops["rejected_translations"] >= 900
            and all(f"scan-{arch}{suffix}" in cases for arch in ("arm64", "x86_64") for suffix in ("", "-rust"))
            and any(r["name"] == "scan" and r["exports"] == 7 and r["linked"] == 8 and
                    r["policy_sha256"] == loops["policy_sha256"] for r in reports)
            and {"stalled", "search", "sum", "nested", "jump"} <=
            {r["name"].removeprefix("invalid loop ") for r in system["commands"]
             if r["name"].startswith("invalid loop ") and r.get("rejection")},
            "incomplete loop checks")
    buffers = system["buffers"]
    require(len(buffers["linked"]) == len(buffers["replacement"]["linked"]) == 8
            and buffers["c_cases"] == 66049 and buffers["rust_cases"] == 65536
            and len(buffers["x86_bytes"]) == 8 and max(buffers["x86_bytes"].values()) <= 64
            and buffers["rejected_translations"] >= 1000
            and all({k for k, v in buffers[field].items() if v != buffers["replacement"][field][k]} ==
                    {"buffers_drop_prefix"} for field in ("code", "x86_code"))
            and all(f"{prefix}{arch}{suffix}" in cases for prefix in ("buffers-", "buffers-alt-")
                    for arch in ("arm64", "x86_64") for suffix in ("", "-rust"))
            and sum(r["name"] == "buffers" and r["exports"] == 8 and r["linked"] == 8 and
                    r["policy_sha256"] == buffers["policy_sha256"] for r in reports) == 2
            and {"invalid loop store", "invalid buffer capacity", "invalid buffer value",
                 "invalid buffer position", "invalid buffer source"} <=
            {r["name"] for r in system["commands"] if r.get("rejection")}
            and {"linked bytes differ for buffers_drop_prefix",
                 "expected an ELF function of the proved size: buffers_drop_prefix"} <=
            {r.get("rejection") for r in system["commands"]}, "incomplete buffer checks")

    rejected = {r["name"] for r in system["commands"] if r.get("rejection")}

    def check_buffers(name, exports, max_bytes, pairs, sequences, translations, failures):
        result = system[name]
        require(result["abi"] == "arm64-x86_64-registers-1" and 0 < result["bytes"] <= 64 * 1024 * 1024
                and len(result["linked"]) == 8 and len(result["x86_bytes"]) == exports
                and max(result["x86_bytes"].values()) <= max_bytes and result["c_cases"] == pairs
                and result["rust_cases"] == sequences and result["rejected_translations"] >= translations
                and all(f"{name}-{arch}{suffix}" in cases for arch in ("arm64", "x86_64") for suffix in ("", "-rust"))
                and any(r["name"] == name and r["exports"] == exports and r["linked"] == 8 and
                        r["policy_sha256"] == result["policy_sha256"] for r in reports)
                and failures <= rejected, f"incomplete {name} checks")
        return result

    words = check_buffers("wordbuf", 8, 64, 66049, 65536, 1000, {
        "invalid loop word scale", "invalid wordbuf width", "invalid wordbuf capacity", "invalid wordbuf swap",
        "invalid wordbuf shift", "invalid wordbuf stop", "invalid wordbuf reverse", "invalid wordbuf exchange",
    })
    require(words["contracts"]["wordbuf_exchange"] == abi["contracts"]["words_exchange"],
            "word exchange contract differs across architectures")
    check_buffers("slices", 7, 80, 16641, 32768, 900, {
        "invalid loop inner jump", "invalid slice nested", "invalid slice step", "invalid slice capacity",
        "invalid slice header", "invalid slice offset", "invalid slice gap", "invalid slice tail",
    })
    paired = check_buffers("paired", 8, 64, 16641, 32768, 1200, {
        "invalid loop second store", "paired policy missing", "paired policy order", "paired policy access",
        "invalid paired missing", "invalid paired erase", "invalid paired swap", "invalid paired size",
        "invalid paired gap", "invalid paired order", "invalid paired odd", "invalid paired high",
    })
    require(paired["contracts"]["paired_put"] == abi["contracts"]["words_put"]
            and len(paired["outputs"]) == 8 and all(len(set(names)) == 2 for names in paired["outputs"].values()),
            "incomplete two-output checks")
    require(0 < words["x86_proof_bytes"]["wordbuf_reverse"] <= 2_350_000
            and all(0 < paired["x86_proof_bytes"][symbol] <= 1_650_000 for symbol in ("paired_byte_planes", "paired_mirror")),
            "loop proof size regression")
    packet = check_buffers("packet", 6, 128, 65536, 2064, 1100, {
        "invalid helper result", "invalid helper requires", "invalid helper cycle", "invalid helper mutable",
        "invalid helper width",
    })
    require(set(packet["dependencies"]) == {"netword"} and max(packet["stack_bytes"].values()) <= 384
            and all(packet["contracts"]["packet_" + k] == conversions["contracts"]["netword_" + f]
                    for k, f in [("get16", "read16"), ("get32", "read32"), ("octet", "octet"), ("swap", "swap")]),
            "incomplete helper contract checks")
    portable = system["portability"]
    require(portable["abi"] == "arm64-x86_64-registers-1"
            and len(portable["linked"]) == len(portable["replacement"]["linked"]) == 8
            and all(portable["contracts"]["portable_" + k] == abi["contracts"]["words_" + k]
                    for k in ("room", "get", "width"))
            and all(portable["contracts"]["portable_" + k] == conversions["contracts"]["netword_" + k]
                    for k in ("read16", "read32", "put16", "put32", "pack16", "patch32"))
            and portable["exhaustive_u16"] == 65536 and portable["c_stores"] == 329138
            and portable["rust_stores"] == 262144
            and all({k for k, v in portable[field].items() if v != portable["replacement"][field][k]} == {"portable_max"}
                    for field in ("code", "x86_64"))
            and all(prefix + arch + suffix in cases and (arch != "x86_64" or
                    f"PEL LINUX ROSETTA {prefix}{arch}{suffix}" in logs)
                    for prefix in ("portable-", "portable-alt-") for arch in ("arm64", "x86_64") for suffix in ("", "-rust"))
            and sum(r["name"] == "portable" and r["exports"] == 17 and r["linked"] == 8 and
                    r["policy_sha256"] == portable["policy_sha256"] for r in reports) == 2
            and {"function bytes differ from xprogram_machine", "x86-64 target differs from policy",
                 "x86-64 model differs from policy", "linked bytes differ for portable_max",
                 "linked bytes differ for portable_window", "linked bytes differ for portable_put32"}
            <= {r.get("rejection") for r in system["commands"]},
            "incomplete dual architecture proofs or clients")
    services = system["linux_services"]
    modules = system["modules"]
    programs = modules["programs"]
    require(set(programs) == {n + v for n in ("deltaencode", "deltadecode") for v in ("", "-changed")}
            and all(info["verified"] and info["verification"] in services and
                    {"program_serves", "pel_public_law"} <= set(info["verification"]["checked_theorems"]) and
                    {"main_body", "law"} <= set(info["proof_work"]["reused"]) and
                    set(info["packages"]) == {"delta", "scanwire"} and
                    all(tag + "-" + mode in cases for mode in ("bytes", "stream", "read-error", "full", "eof"))
                    for tag, info in programs.items())
            and all(programs[k]["executables"] != programs[k + "-changed"]["executables"]
                    and programs[k]["policy_sha256"] == programs[k + "-changed"]["policy_sha256"]
                    and "delta_body" in programs[k + "-changed"]["proof_work"]["regenerated"]
                    for k in ("deltaencode", "deltadecode"))
            and modules["adjacent_pairs"] == 65536 and modules["bytes_per_stream"] > 1048576
            and {"public_lossless", "spec_frames_raw", "spec_initial_raw"} <= set(modules["common_definitions"])
            and {"delta-roundtrip", "delta-reverse", "delta-changed-roundtrip", "delta-changed-reverse"} <= cases
            and {"dependency cycle", "duplicate package source", "does not follow", "main.law:"} <=
            {r.get("rejection") for r in system["commands"] if r["name"].startswith("invalid program ")},
            "missing Pel package, linked proof or round trip")
    stream = system["services"]
    wire = stream["kvwire"]["verification"]
    expected = [stream["count"], stream["upcase"], wire]
    require(f"PEL LINUX SERVICES {len(services)}" in logs
            and all(r in services and r["verified"] and "program_serves" in r["checked_theorems"] for r in expected)
            and "pel_public_law" in wire["checked_theorems"]
            and {"kvwire-full", "kvwire-bulk", "kvwire-read-error", "count-restart"} <= cases,
            "Linux service replay or execution incomplete")
    file = system["files"]
    disk = file["verification"]
    require(disk in services and disk["verified"] and disk["target"] == "pel-linux-arm64-file-1"
            and {"program_file", "pel_public_law"} <= set(disk["checked_theorems"])
            and file["executions"] == sum(name.startswith("filekv-") for name in cases) >= 642
            and {"filekv-insert-kill", "filekv-delete-kill", "filekv-after-kill", "filekv-deleted", "filekv-no-space",
                 "filekv-repair-space", "filekv-restart-space", "filekv-length-65535", "filekv-length-65536"} <= cases
            and all(f"filekv-{prefix}-{n}" in cases for n in range(49) for prefix in ("tear", "reopen"))
            and {"acknowledgement without sync", "recovery of an incomplete record"} <=
            {r["name"] for r in system["commands"] if r.get("rejection") == "main.law:"},
            "Linux file replay or execution incomplete")
    builds = system["linux_builds"]
    require({"upcase.linux", "upcase.serve", "count.serve", "kvwire.serve", "filekv.linux"} <= builds.keys()
            and f"PEL LINUX PRODUCERS {len(builds)}" in logs and "upcase-batch" in cases
            and all(f"PEL LINUX PRODUCED {image} " in logs and re.fullmatch("[0-9a-f]{64}", entry["receipt_sha256"])
                    for image, entry in builds.items()), "Linux rebuild or receipt comparison incomplete")
    exports = sum(r["exports"] for r in reports)
    linked = sum(r["linked"] for r in reports)
    require(exports >= 163 and linked >= 138 and system["storage"]["protocol_export"] == "journal_get"
            and system["actors"]["protocol_export"] == "mail_seal", "missing linked operation proofs")
    return dict(phases=phases, linux_executions=len(cases), linux_receivers=len(reports),
                linux_builds=builds, verified_services=len(services), verified_program_apps=len(programs),
                roundtrip_bytes=modules["bytes_per_stream"], file_executions=file["executions"], file_proofs=disk["proofs"],
                file_inferences=disk["inference_steps"], file_byte_cuts=file["byte_cuts"],
                exports=exports, linked=linked, rejection_checks=sum("rejection" in r for r in system["commands"]),
                recovery_cuts=system["storage"]["interruption_points"],
                schedules_per_host=system["actors"]["exhaustive_schedules_per_host"])


def release(out, work, kernel, serial, client_toolchain=None, scale=False):
    files = snapshot(work)
    out.mkdir(parents=True)
    (out / "source.sha256").write_text(files)
    env = {k: v for k, v in os.environ.items() if not k.startswith("PEL_")}
    env.update(PEL_LINUX_KERNEL=str(kernel), PEL_REQUIRE_LINUX="1", CARGO_TARGET_DIR=str(work / "target"))
    tools = out / "pel-tools"
    stages = {}
    clock = time.monotonic()
    lock = threading.Lock()
    memory = os.sysconf("SC_PHYS_PAGES") * os.sysconf("SC_PAGE_SIZE")
    cpus = os.cpu_count() or 1
    parallel = not serial and memory >= 24 << 30 and cpus >= 10
    workers = 3 if parallel and memory >= 40 << 30 and cpus >= 14 else 2 if parallel else 1
    if parallel:
        env["PEL_OVERLAP_PROOFS"] = "1"
        env["PEL_MODULE_JOBS"] = str(min(6, cpus // 2))
        env["PEL_JOBS"] = "2"
        env["PEL_PROJECT_JOBS"] = str(min(4, cpus // 4))
    versions = {name: subprocess.check_output(args, text=True, cwd=work, env=env).splitlines()[0] for name, args in (
        ("rustc", ["rustc", "--version"]), ("cargo", ["cargo", "--version"]), ("go", ["go", "version"]),
        ("swift", ["swiftc", "--version"]), ("python", [sys.executable, "--version"]))}
    result = dict(source_sha256=sha(out / "source.sha256"), kernel_sha256=sha(kernel),
                  host=platform.platform(), toolchains=versions, parallel_checks=parallel, seconds=stages, passed=False)
    result["module_jobs"] = int(env.get("PEL_MODULE_JOBS", "8"))
    result["project_jobs"] = int(env.get("PEL_PROJECT_JOBS", "4"))
    result["proof_jobs"] = int(env.get("PEL_JOBS", "4"))
    result["suite_workers"] = workers
    client_options = []
    if client_toolchain:
        client_options = ["--client-toolchain", client_toolchain]
        versions["client_rustc"] = subprocess.check_output(
            ["rustc", "+" + client_toolchain, "--version"], text=True, cwd=work, env=env).strip()

    def record():
        result["wall_seconds"] = round(time.monotonic() - clock, 2)
        partial = out / "result.tmp"
        partial.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
        partial.replace(out / "result.json")

    def run(name, *command):
        print(f"Starting {name}", flush=True)
        start = time.monotonic()
        path = out / (name + ".log")
        with path.open("xb") as log:
            proc = subprocess.run(command, cwd=work, env=env, stdout=log, stderr=subprocess.STDOUT)
        with lock:
            stages[name] = round(time.monotonic() - start, 2)
            record()
        text = path.read_text(errors="replace")
        if proc.returncode:
            print(f"Failed {name} in {stages[name]} seconds. See {path}", file=sys.stderr, flush=True)
        require(proc.returncode == 0, f"Check failed, see {path}\n{text[-2400:]}")
        print(f"Passed {name} in {stages[name]} seconds", flush=True)
        return text

    record()
    rust = run("rust", "cargo", "test", "--release", "--workspace", "--locked")
    result["rust_tests"] = sum(map(int, re.findall(r"test result: ok\. (\d+) passed", rust)))
    require(result["rust_tests"] > 0, "no Rust tests ran")
    run("tools", "sh", "hol/tools.sh")
    env.update(PEL_NOBUILD="1", PEL_GA_RESULTS=str(out))
    run("install", "sh", "hol/install.sh", tools)
    run("manifest", "sh", "-ec", 'cd "$1" && shasum -a 256 -c SHA256SUMS', "check", tools)
    archive = out / "pel-tools-macos-arm64.tar.gz"
    archive_tools(tools, archive)
    relocated = Path(tempfile.mkdtemp(prefix="pel-unpack-", dir=work))
    run("unpack", "tar", "-xzf", archive, "-C", relocated)
    restored = relocated / "pel-tools"
    run("relocated", "sh", "-ec", 'cd "$1" && shasum -a 256 -c SHA256SUMS && bin/pel --version', "check", restored)
    require((restored / "SHA256SUMS").read_bytes() == (tools / "SHA256SUMS").read_bytes(),
            "archive manifest differs")
    linux = out / "pel-tools-linux-arm64"
    run("linux-install", "sh", "hol/install.sh", "--linux-arm64", linux)
    require(sha(linux / "bin/pel-verify") == sha(tools / "share/pel/linux-arm64/pel-verify"),
            "Linux verifier differs across installations")
    linux_archive = out / "pel-tools-linux-arm64.tar.gz"
    archive_tools(linux, linux_archive)
    run("linux-unpack", "tar", "-xzf", linux_archive, "-C", relocated)
    native = relocated / linux.name
    run("linux-manifest", "sh", "-ec", 'cd "$1" && shasum -a 256 -c SHA256SUMS', "check", native)
    require((native / "SHA256SUMS").read_bytes() == (linux / "SHA256SUMS").read_bytes(),
            "Linux archive manifest differs")
    with ThreadPoolExecutor(max_workers=workers) as pool:
        proofs = pool.submit(run, "proofs", "sh", "hol/verify.sh", "--separate-budget")
        milestones = pool.submit(run, "milestones", sys.executable, "-I", "-B", "hol/ga.py", "all")
        systems = pool.submit(run, "systems", sys.executable, "-I", "-B", restored / "share/pel/hol/systems.py",
                              "--bin", restored / "bin", "--workers", "2" if parallel else "1", "--receiver",
                              "--producer", native, *client_options,
                              "--cache", work / "build/systems-cache", "--report", out / "systems.json")
        proof, ga, logs = proofs.result(), milestones.result(), systems.result()
    budget = run("budget", sys.executable, "-I", "-B", "hol/budget.py")
    require("budget: within hol/budget.json" in budget, "missing measured build and edit costs")
    loop_dir = work / "build/devloop"
    cache_dir = work / "build/cachecheck"
    tools_used = {name: sha(restored / "bin" / name) for name in ("pel", "pel-prover", "pel-check", "pel-verify")}
    replay_used = {name: sha(restored / "share/pel/hol" / name) for name in ("check.py", "checkall.py", "guard.py")}

    def measured(name, path, *options):
        driver = work / "hol" if name == "scale" else restored / "share/pel/hol"
        expected = tools_used.copy()
        if name == "scale":
            del expected["pel-verify"]
        try:
            run(name, sys.executable, "-I", "-B", driver / f"{name}.py", path, "--bin", restored / "bin", *options)
        finally:
            if (path / "result.json").is_file():
                shutil.copyfile(path / "result.json", out / f"{name}.json")
        data = json.loads((out / f"{name}.json").read_text())
        require(data["passed"] and data["tools"] == expected, f"{name} did not test the installed tools")
        return data

    loop = measured("devloop", loop_dir, "--repeat", "3", "--budget")
    require(loop["replay_tools"] == replay_used and loop["strict"] and not loop["quick"]
            and loop["budget"]["passed"] and loop["budget"]["sha256"] == sha(work / "hol/devloop.json")
            and len(loop["trials"]) == 3 and all(t["verify"]["steps"] > 0 for t in loop["trials"]),
            "development loop regression check is incomplete")
    result["devloop"] = dict(trials=len(loop["trials"]), budget=loop["budget"]["sha256"], median=loop["median"])
    checksums = measured("cachecheck", cache_dir)
    require(checksums["replay_tools"] == replay_used and len(checksums["diagnostics"]) >= 6
            and set(checksums["proof_options"]) == {"PEL_COMPUTE", "PEL_COUNT", "PEL_ARITH_MEMO", "PEL_MEMO_MB"}
            and all(option[4:].lower() + "_changed" in checksums["rows"] for option in checksums["proof_options"])
            and len(checksums["generated"]) >= 7 and checksums["rows"]["repair_generated"]["prover_processes"] == 0
            and len(checksums["declarations"]) >= 9
            and {"compatible_declaration", "changed_definition"} <= set(checksums["declarations"])
            and checksums["rows"]["check_replacement"]["status"] == 0
            and checksums["rows"]["changed_definition"]["status"] == 1
            and checksums["model_writers"] >= 2 and checksums["writers"] >= 2
            and checksums["bounded"]["bytes"] <= checksums["quota_mib"] * 1024 * 1024
            and checksums["trimmed"]["bytes"] <= checksums["quota_mib"] * 1024 * 1024 < checksums["unbounded"]["bytes"]
            and checksums["rows"]["lower_quota"]["prover_processes"] == 0
            and checksums["bounded"]["entries"] < checksums["unbounded"]["entries"]
            and set(checksums["reflection"]) == {"0", "3"} and checksums["supplied"]
            and all(checksums["rows"][key]["replay"].endswith("unchecked: 0") for key in
                    ("moved_replay", "split_replay", "replay", "restored_replay", "reflect_replay")),
            "proof cache regression check is incomplete")
    result["cachecheck"] = {k: v for k, v in checksums.items() if k not in ("tools", "rows")}
    result["cachecheck"]["steps"] = len(checksums["rows"])
    if scale:
        bench_dir = work / "build/toolbench"
        try:
            run("toolbench", sys.executable, "-I", "-B", "hol/toolbench.py", bench_dir,
                "--profile", "iterate", "--jobs", "4", "--budget")
        finally:
            if (bench_dir / "result.json").is_file():
                shutil.copyfile(bench_dir / "result.json", out / "toolbench.json")
        rebuild = json.loads((out / "toolbench.json").read_text())
        require(rebuild["passed"] and rebuild["budget"]["passed"] and rebuild["budget"]["profile"] == "iterate"
                and rebuild["budget"]["sha256"] == sha(work / "hol/toolbench.json"),
                "toolchain regression check is incomplete")
        result["toolbench"] = dict(budget=rebuild["budget"]["sha256"], median=rebuild["median"]["iterate"],
                                   target_bytes=rebuild["budget"]["target_bytes"])
        large = measured("scale", work / "build/scale", "--jobs", "4", "--budget")
        require(large["strict"] and large["replay_tools"] == replay_used and large["functions"] >= 205
                and large["budget"]["passed"] and large["budget"]["sha256"] == sha(work / "hol/scale.json"),
                "scale regression check is incomplete")
        result["scale"] = {k: large[k] for k in ("functions", "seconds", "replay", "edit_replay", "changed_groups")}
        result["scale"]["budget"] = large["budget"]["sha256"]
    system = json.loads((out / "systems.json").read_text())
    result["systems"] = systems_result(system, logs)
    checks = re.findall(r"^checked: (\d+) traces, (\d+) inferences, .*?; (\d+) traces, .*?; unchecked: (\d+)$",
                        proof, re.MULTILINE)
    require(len(checks) >= 2 and all(row[-1] == "0" for row in checks), "incomplete proof replay")
    for key, row in (("modules", checks[0]), ("projects", checks[-1])):
        require(int(row[0]) > 0 and int(row[2]) > 0, f"missing independent cross-checks for {key}")
        result[key] = dict(traces=int(row[0]), inferences=int(row[1]), python=int(row[2]), unchecked=int(row[3]))
    clauses = re.findall(r"^round trip: \d+ functions and \d+ spec fns of (\d+) projects, (\d+) clauses and cases .*?, 0 differences$",
                         proof, re.MULTILINE)
    edits = re.findall(r"^round trip under attack: (\d+) wrong translations of the contracts of (\d+) projects, 0 not caught$",
                       proof, re.MULTILINE)
    require(clauses and edits and clauses[-1][0] == edits[-1][1] and int(clauses[-1][0]) >= 84,
            "missing full contract read-back or mutation checks")
    result["contracts"] = dict(projects=int(clauses[-1][0]), clauses=int(clauses[-1][1]),
                               incorrect_translations_refused=int(edits[-1][0]))
    result["cpu_samples"] = sum(s.startswith("theorem cpu_") for s in (work / "build/cpu.thy").read_text().splitlines())
    require(result["cpu_samples"] >= 1080 and proof.count("calls on this CPU gave the right result") >= 2,
            "incomplete CPU comparison")
    for line in ("projects: ok", "PEL LINUX PASS 22",
                 f"modules: at most {result['module_jobs']} concurrent jobs"):
        require(line in proof, f"missing {line} in proofs.log")
    for phase in ("exact", "evidence", "delivery", "install", "interfaces", "producer", "limits",
                  "observations", "review", "producers", "trial", "revisions", "batch"):
        require(f"ga {phase} passed" in ga, f"missing {phase} result")
    require("PEL LINUX PASS 8" in ga, "Linux receiver was skipped")
    require("Linux observations verified" in ga, "Linux observation policy was skipped")
    swap = json.loads((out / "producers.json").read_text())
    require(swap["linux"] and swap["cases_per_program"] >= 257 and len(set(swap["elf_sha256"])) == 2,
            "incomplete producer comparison")
    result["producers"] = {k: v for k, v in swap.items() if k != "timings"}
    result["feedback"] = {}
    for name, total in (("trial", 10), ("revisions", 20)):
        data = json.loads((out / (name + ".json")).read_text())
        cases = data["cases"]
        require(data["linux"] and data["passed"] == total == len(cases), f"{name} incomplete")
        require(all(r["passed"] and r["macos_vectors"] == r["linux_vectors"] > 0 for r in cases.values()),
                f"{name} omitted vectors")
        result[name] = dict(passed=data["passed"], vectors_per_system=sum(r["linux_vectors"] for r in cases.values()),
                            wall_seconds=data["elapsed_seconds"], jobs=data["jobs"])
        result["feedback"].update(data["feedback"])
    require(set(result["feedback"]) == {"original", "alternate", "changed"}
            and all(not r["over"] for r in result["feedback"].values()), "incomplete feedback checks")
    batch = result["batch"] = json.loads((out / "batch.json").read_text())
    require(batch["cases"] == 30 and batch["wrong_policy_refused"] and batch["reused_proofs"] > 0,
            "batch replay incomplete")
    require(sha(tools / "bin/pel-verify") == batch["verifier"], "installed receiver differs from tested receiver")
    run("demo", sys.executable, "-I", "-B", "hol/demo.py", tools, out / "demo")
    run("restored-manifest", "sh", "-ec", 'cd "$1" && shasum -a 256 -c SHA256SUMS', "check", restored)
    copy = relocated / "repacked.tar.gz"
    archive_tools(restored, copy)
    require(sha(copy) == sha(archive), "archive is not reproducible after relocation")
    result["archive_sha256"] = sha(archive)
    linux_copy = relocated / "linux-repacked.tar.gz"
    archive_tools(native, linux_copy)
    require(sha(linux_copy) == sha(linux_archive), "Linux archive is not reproducible after relocation")
    result["linux_archive_sha256"] = sha(linux_archive)
    result["passed"] = True
    record()
    with (out / "SHA256SUMS").open("x") as manifest:
        for path in sorted(out.rglob("*")):
            if path.is_file() and path != Path(manifest.name):
                manifest.write(f"{sha(path)}  {path.relative_to(out)}\n")
    print(f"Local release checks passed. Results in {out}")


def main():
    parser = argparse.ArgumentParser(description="Check a clean snapshot and create a local release directory.")
    parser.add_argument("output", type=Path)
    parser.add_argument("--kernel", default=os.environ.get("PEL_LINUX_KERNEL"))
    parser.add_argument("--serial", action="store_true", help="run the test suites one at a time")
    parser.add_argument("--scale", action="store_true", help="also measure rebuilding the tools and replay the large checker")
    parser.add_argument("--client-toolchain", help="rustup toolchain for the C and Rust link tests")
    args = parser.parse_args()
    if args.output.exists() or args.output.is_symlink():
        parser.error("choose a new directory for the local release")
    if not args.kernel or not Path(args.kernel).is_file():
        parser.error("set PEL_LINUX_KERNEL to a local ARM64 Linux Image")
    with tempfile.TemporaryDirectory(prefix="pel-release-") as tmp:
        release(args.output.resolve(), Path(tmp).resolve(), Path(args.kernel).resolve(), args.serial, args.client_toolchain, args.scale)


if __name__ == "__main__":
    main()
