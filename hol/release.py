import argparse
from concurrent.futures import ThreadPoolExecutor
import gzip
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import runpy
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


def snapshot(work=None):
    files = subprocess.check_output(["git", "ls-files", "--cached", "--others", "--exclude-standard", "-z"],
                                    cwd=ROOT).decode().split("\0")
    manifest = []
    for name in sorted(set(files) - {""}):
        source = ROOT / name
        if source.is_symlink():
            raise SystemExit(f"unexpected symlink in source snapshot at {name}")
        if source.is_file():
            dest = source
            if work is not None:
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


def region_results(system, logs):
    info, builds = system["regions"], system["linux_builds"]
    receipts = [r for r in system["linux_regions"] if r["target"] == "pel-linux-arm64-region-1"]
    names = ("regiontouch", "regionfill", "regioncopy", "regionarena")
    expected = {"program_machine_code", "program_sized", "vm_machine_code", "region_machine_code",
                "region_made", "region_sized", "region_requires", "region_result", "pel_main_unique", "pel_main_unique_data"}
    require(len(receipts) == len(names) and info["links"] == receipts
            and len(system["linux_regions"]) == len(names) + len(system["mapped"]["apps"]) + len(system["queue"]["apps"]) + len(system["scopemap"]["apps"])
            and f'PEL LINUX REGIONS {len(system["linux_regions"])}' in logs and set(names) <= builds.keys()
            and {"regions-c", "regions-rust"} <= set(system["linux"])
            and info["rust_operations"] >= 2048 and info["arena_operations"] >= 1024, "region receiver, producer or client incomplete")
    for name, receipt in zip(names, receipts):
        require(receipt["verified"] and receipt["target"] == "pel-linux-arm64-region-1"
                and receipt["symbol"] == "pel_" + name and expected <= set(receipt["checked_theorems"])
                and receipt["proofs"] > 0 and receipt["inference_steps"] > 0 and receipt["stack_bytes"] > 0
                and re.fullmatch("[0-9a-f]{64}", receipt["function_sha256"])
                and [Path(link["path"]).name for link in receipt["linked"]] == ["regions-c", "regions-rust"]
                and all(link["platform"] == "linux-arm64" and re.fullmatch("[0-9a-f]{64}", link["sha256"])
                        for link in receipt["linked"]), "incomplete region verification " + name)
    alternate = info["replacement"]
    first, second = alternate["first"], alternate["second"]
    require(first != second and alternate["restored"] == [first, second, first, second, first]
            and alternate["old_stack"] == receipts[0]["stack_bytes"] < alternate["new_stack"]
            and alternate["bodies"] == ["get__pel_u8_body"], "generic replacement or restoration incomplete")
    edits, shared = info["edits"], info["shared"]
    require(len({r["function_sha256"] for r in receipts}) == len(names)
            and len({r["policy_sha256"] for r in receipts}) == len(names)
            and all(r["linked"] == receipts[0]["linked"] for r in receipts)
            and len(shared) == len(names) and shared[0] == 0 and len(set(shared[1:])) == 1
            and 0 < shared[1] < min(r["proofs"] for r in receipts)
            and edits["original"] == {"linux-arm64-region": receipts[0]["function_sha256"]}
            and edits["changed"] != edits["original"] and re.fullmatch("[0-9a-f]{64}", edits["allocator"])
            and info["translations"] >= 480
            and {"immutable", "wide", "missing", "argument", "result", "portable", "timing", "relaxed", "counted",
                 "target"} <= set(info["rejected"])
            and {"missing", "unrelated", "start", "allocator", "body", "target", "model", "contract",
                 "region_machine_code", "caller", "symbol", "wrong-policy", "no-model", "name", "no-symbol",
                 "elf", "stale"} <= set(info["delivery"]), "region model, cache, translation or refusal test incomplete")
    replay = runpy.run_path(str(ROOT / "hol/loopbudget.py"))["check_replay"]
    replay("region cross-check", info["independent"], "all")
    replay("region edits", edits["replay"], "go")
    return dict(functions=len(receipts), shared_proofs=shared[1], rejected_translations=info["translations"],
                rust_operations=info["rust_operations"], arena_operations=info["arena_operations"], linked=sum(len(r["linked"]) for r in receipts))


def atomic_results(system, logs):
    data, receipts, builds = system["atomics"], system["linux_atomics"], system["linux_builds"]
    names = ("atomicfifo", "atomicrefs")
    claims = {"program_machine_code", "program_sized", "pel_main_unique", "lse_finite", "lse_linked",
              "atomic_machine_code", "atomic_made", "atomic_sized", "atomic_requires", "lse_ldar_decode", "lse_casal_decode"}
    require(len(receipts) == 2 and data["links"] == receipts and "PEL LINUX ATOMICS 2" in logs
            and set(names) <= builds.keys() and {"atomic-c", "atomic-rust"} <= set(system["linux"])
            and data["wrapper_bytes"] == 92 and data["messages"] == 65536
            and data["leases"] == 32768 and data["generations"] == 8, "atomic production or contention incomplete")
    clients = ["atomic-host-c", "atomic-host-rust", "atomic-c", "atomic-rust"]
    edits = data["development"]
    target = "arm64-lse-atomic"
    for i, (name, receipt, key) in enumerate(zip(names, receipts, ("fifo", "references"))):
        links = receipt["linked"]
        require(receipt["verified"] and receipt["target"] == "pel-arm64-lse-atomic-1"
                and receipt["symbol"] == "pel_" + name and set(receipt["checked_theorems"]) == claims
                and receipt["proofs"] > 0 and receipt["inference_steps"] > 0 and receipt["shared_model_proofs"] == 0
                and 48 <= receipt["stack_bytes"] <= (240, 144)[i] and receipt["stack_bytes"] % 16 == 0
                and edits[key] == {target: receipt["function_sha256"]}
                and all(re.fullmatch("[0-9a-f]{64}", digest) for digest in
                        (receipt["function_sha256"], receipt["policy_sha256"], builds[name]["receipt_sha256"]))
                and [Path(link["path"]).name for link in links] == clients
                and [link["platform"] for link in links] == ["macos-arm64"] * 2 + ["linux-arm64"] * 2
                and all(re.fullmatch("[0-9a-f]{64}", link["sha256"]) for link in links)
                and len({link["sha256"] for link in links}) == 4 and links == receipts[0]["linked"]
                and f"PEL LINUX CHECKED /atomics-{i} 4" in logs and f"PEL LINUX PRODUCED {name} " in logs,
                "incomplete atomic verification " + name)
    shared = data["shared"]
    require(len(shared) == 2 and shared[0] == 0 and 0 < shared[1] < min(r["proofs"] for r in receipts)
            and receipts[0]["policy_sha256"] != receipts[1]["policy_sha256"]
            and len({edits[x][target] for x in ("fifo", "references", "changed")}) == 3
            and data["translations"] >= 308
            and {"slice", "missing", "narrow", "result", "trust", "partial", "portable", "timing", "relaxed",
                 "free", "counted", "target"} <= set(data["source"])
            and {"missing", "unrelated", "load", "compare", "retry", "body", "target", "model", "contract",
                 "atomic_machine_code", "symbol", "wrong-policy", "wrong-stack", "no-model", "name", "no-symbol",
                 "both", "macos", "linux", "elf", "stale"} <= set(data["rejected"])
            and {"plain-load", "no-acquire", "no-release", "expected", "desired", "address", "width",
                 "return-address", "stack", "branch", "callback"} <= set(data["instructions"])
            and {"lse.lib", "lse.holproof", "lse.uses", "lse.thy", ".extension.seal", "atomic.bin"} <= set(data["repaired"]),
            "atomic policy, translation, mutation or cache checks incomplete")
    require(data["laws"] == {"atomicfifo": ["fifo_machine", "fifo_history", "fifo_order"],
                             "atomicrefs": ["refs_machine", "refs_retired", "refs_last"]}
            and {"fifo_machine:", "refs_machine:"} <= {c.get("rejection") for c in system["commands"]},
            "missing atomic client invariants or their counterexamples")
    histories = data["histories"]
    cases = histories["cases"]
    expected = {"queue": (176, [0, 2, 258]), "replacement": (226, [0]),
                "retirement": (15252, [458752]), "saturation": (114, [524286, 524287])}
    require(cases.keys() == expected.keys() and cases["replacement"]["aba"] > 0
            and all((cases[k]["schedules"], cases[k]["outcomes"]) == v
                    and 0 < cases[k]["max_retries"] <= cases[k]["retries"] for k, v in expected.items())
            and {"stale-success", "failure-write", "lost-retry", "inverted", "wrong-return", "unobserved",
                 "program-order", "wrong-generation", "resurrect", "overflow"} <= set(histories["rejected"]),
            "missing atomic histories")
    replay = runpy.run_path(str(ROOT / "hol/loopbudget.py"))["check_replay"]
    replay("atomic cross-check", data["independent"], "all")
    replay("atomic edits", edits["replay"], "go")
    replay("reference edits", edits["references_replay"], "go")
    return dict(functions=len(names), linked=sum(len(r["linked"]) for r in receipts), shared_model_proofs=shared[1],
                histories=sum(c["schedules"] for c in cases.values()), translations=data["translations"],
                repairs=len(data["repaired"]), messages=data["messages"], generations=data["generations"])


def calls_results(system, logs):
    data = system["calls"]
    names = {"calls_sum_six": {"main", "triple", "together"}, "calls_byte_pair": {"main", "get_byte"},
             "calls_read_next": {"main", "get_word"}, "calls_flag": {"main", "select_one"}}
    needed = {"program_machine_code", "program_sized", "pel_main_unique", "xprogram_machine_code", "xprogram_sized"}
    clients = {f"calls-{arch}{extra}" for arch in ("arm64", "x86_64") for extra in ("", "-rust")}
    links = data["linked"]
    require(set(system["linux"]) >= clients and all(f"PEL LINUX ROSETTA calls-x86_64{extra}" in logs
                for extra in ("", "-rust")) and data["c_cases"] == data["rust_cases"] == 65536
            and sorted(p["platform"] for p in links) == sorted([o+"-"+a for o in ("linux", "macos")
                for a in ("arm64", "x86_64")] * 2) and len({p["sha256"] for p in links}) == 8
            and any(r["name"] == "calls" and r["exports"] == 4 and r["linked"] == 8
                    and r["policy_sha256"] == data["policy_sha256"] for r in system["linux_receivers"]),
            "missing C or Rust calls client or receiver")
    require(names.keys() == data["code"].keys() == data["exports"].keys() == data["bodies"].keys() == data["x86_bytes"].keys(),
            "call exports or bodies differ")
    shares = []
    for name, helpers in sorted(names.items()):
        item = data["exports"][name]
        bodies = data["bodies"][name]
        shares.append(item["shared_model_proofs"])
        require(item["verified"] and item["target"] == "pel-arm64-x86_64-function-1"
                and needed <= set(item["checked_theorems"])
                and item["function_sha256"] == data["code"][name] and item["inference_steps"] > 0
                and type(item["x86_64_stack_bytes"]) is int and 0 < item["x86_64_stack_bytes"] <= 48
                and item["x86_64_stack_bytes"] % 16 == 0 and item["stack_bytes"] <= 288
                and 0 < data["x86_bytes"][name] <= 107 and 0 <= shares[-1] < item["proofs"]
                and bodies.keys() == {"xunit_" + h + "_x64" for h in helpers}
                and all(re.fullmatch("[0-9a-f]{64}", k) for k in [*bodies.values(), item["x86_64_sha256"], item["function_sha256"]]),
                "missing or invalid x86-64 body proof for " + name)
    edits, moved = data["edits"], data["relocation"]
    main = data["exports"]["calls_sum_six"]
    require(shares[0] == 0 and shares[1] > 0 and len(set(shares[1:])) == 1
            and edits["stack"] == main["x86_64_stack_bytes"] and edits["bytes"][0] == data["x86_bytes"]["calls_sum_six"]
            and edits["original"] == {"arm64-function": main["function_sha256"], "x86_64-function": main["x86_64_sha256"]}
            and edits["original"]["x86_64-function"] != edits["replacement"]["x86_64-function"]
            and edits["bytes"][0] != edits["bytes"][1] and data["translations"] >= 550,
            "incomplete call measurement or module reuse")
    first, last = moved["receipts"]["initial"], moved["receipts"]["relinked"]
    require(first["verified"] and last["verified"] and first["policy_sha256"] == last["policy_sha256"]
            and first["x86_64_sha256"] != last["x86_64_sha256"] and first["x86_64_stack_bytes"] == last["x86_64_stack_bytes"]
            and moved["growth"] > 0 and len(moved["before"]) == 2
            and moved["after"] == [moved["before"][0] + moved["growth"], moved["before"][1]]
            and set(moved["repaired"]) == {"xunit_main_x64.holproof", "xunit_late_x64.lib", "xunit_main_x64.uses", "xprogram.bin"},
            "failed call relocation or cache recovery")
    require({"absent", "unrelated", "displacement", "return", "model", "depth", "omitted", "contract", "claim",
             "unreported", "shorter", "deeper"} <= set(moved["delivery"])
            and {"frame", "save", "slot", "fill", "call", "rel32", "sign", "release", "ret", "depth", "entry"}
            <= set(data["instructions"]) and {"disabled", "duplicate", "flag", "wide", "mutable", "narrow", "arity",
                "recursion", "branch", "live", "approval"} <= set(data["rejected"])
            and "linked bytes differ for calls_sum_six" in {r.get("rejection") for r in system["commands"]},
            "missing call rejection test")
    replay = runpy.run_path(str(ROOT / "hol/loopbudget.py"))["check_replay"]
    replay("calls cross-check", data["independent"], "all")
    replay("call edits", edits["replay"], "go")
    return dict(functions=len(names), linked=len(links), bodies=sum(len(v) for v in data["bodies"].values()),
                shared_model_proofs=shares[1], translations=data["translations"], repairs=len(moved["repaired"]))


def compiled_results(system, logs, label, library, functions, before, after, probe, cases, translations, limit, stable=(),
                     *, rust_cases=65536, same_size=False, grows=(), phase=None):
    prefix = phase or library
    legacy = library if phase else label
    phase = phase or label
    data = system[label]
    policy = ROOT / f"hol/clients/{library}.policy"
    entries = json.loads(policy.read_bytes())["exports"]
    names = {library + "_" + n for n in functions}
    modes, edits = data["modes"], data["edits"]
    clients = {f"{prefix}-{mode}{extra}" for mode in (before, after) for extra in ("", "-rust")}
    receivers = [(i, r) for i, r in enumerate(system["linux_receivers"]) if r["name"] == library
                 and r.get("phase", legacy) == phase]
    require(data["policy_sha256"] == sha(policy) and names == entries.keys()
            and modes.keys() == {before, after} and clients <= set(system["linux"])
            and data["c_cases"] == cases and data["rust_cases"] == rust_cases
            and len(receivers) == 2 and all(r["exports"] == len(names) and r["linked"] == 4
                and r["policy_sha256"] == data["policy_sha256"] and f"PEL LINUX CHECKED /libraries-{i} 4" in logs
                for i, r in receivers)
            and sum(r.get("rejection") == "linked bytes differ for " + library + "_"
                    and r.get("phase", legacy) == phase for r in system["commands"]) == 2,
            "missing receiver, client, retained contract or wrong-body rejection for " + library)
    replay = runpy.run_path(str(ROOT / "hol/loopbudget.py"))["check_replay"]
    plan = runpy.run_path(str(ROOT / "hol/codegen.py"))["proof_plan"]
    if prefix != library:
        require([r.get("images") for _, r in receivers] == [[x["sha256"] for x in modes[m]["linked"]]
                                                           for m in (before, after)], "wrong receiver images")
    plans = {n: plan(n, after, n in stable) for n in names}
    sizes, links = {}, set()
    for mode, report in modes.items():
        require(report["exports"].keys() == names == report["proofs"].keys() == report["sizes"].keys()
                and sorted(p["platform"] for p in report["linked"]) == ["linux-arm64"] * 2 + ["macos-arm64"] * 2
                and report["translations"] >= translations, "missing examples for " + library)
        links.update(p["sha256"] for p in report["linked"])
        replay(library + " " + mode, report["independent"], "all")
        for name in names:
            item = report["exports"][name]
            required = entries[name]["theorem_sha256"].keys()
            proofs = report["proofs"][name]
            n = report["sizes"][name]
            require(item["verified"] and item["target"] == "pel-arm64-function-1" and item["stack_bytes"] == entries[name]["stack_bytes"]
                    and required <= set(item["checked_theorems"]) and item["inference_steps"] > 0
                    and item["proofs"] > item["shared_model_proofs"] >= 0
                    and type(n) is int and n > 0 and n % 4 == 0 and proofs.keys() == plans[name]["before" if mode == before else "after"]
                    and all(re.fullmatch("[0-9a-f]{64}", k) for k in [*proofs.values(), item["function_sha256"]]),
                    "missing proof " + name)
        sizes[mode] = sum(report["sizes"].values())
        require(edits[mode] == {"arm64-function": report["exports"][probe]["function_sha256"]},
                "different outputs between proof modes for " + probe)
    a, b = modes[before], modes[after]
    for name in names:
        identical = {unit for unit in plans[name]["before"] if a["proofs"][name][unit] == b["proofs"][name][unit]}
        if name in stable:
            require(identical == plans[name]["before"] and b["sizes"][name] == a["sizes"][name]
                    and b["exports"][name] == a["exports"][name], "unrelated proof changed " + name)
        else:
            same = plans[name]["same"]
            x, y = a["sizes"][name], b["sizes"][name]
            require(identical == same and (y == x if same_size else y > x if name in grows else y < x)
                    and b["exports"][name]["function_sha256"] != a["exports"][name]["function_sha256"],
                    "wrong proof or machine-code changes for " + name)
    require(len(links) == 8 and all(re.fullmatch("[0-9a-f]{64}", k) for k in links)
            and data["switches"].keys() == {"repeat", "undo"} and sizes[after] <= limit
            and edits["bytes"] == [r["sizes"][probe] for r in (a, b)], "incomplete code comparison for " + library)
    replay(label + " edits", edits["replay"], "go")
    work = data[after + "_work"]
    for action, records in ((after, work), *data["switches"].items()):
        require(records.keys() == names, "missing proof work on " + action)
        for name, item in records.items():
            current = plans[name]
            invalidate = set() if action == "repeat" else current["undo" if action == "undo" else "forward"]
            all_units = current["before" if action == "undo" else "after"]
            require(item["regenerated"] == sorted(invalidate) and item["reused"] == sorted(all_units - invalidate)
                    and item["bytes"] > 0, "wrong proof invalidation for " + name)
            if action == "repeat" or name in stable:
                require(item["bytes"] == work[name]["bytes"], "proof byte totals changed for " + name)
    return dict(functions=len(names), linked=len(links), bytes=sizes, translations=sum(m["translations"] for m in (a, b)),
                invalidated=sum(len(item["regenerated"]) for item in work.values()),
                reused=sum(len(item["reused"]) for item in work.values()))


def codegen_results(system, logs):
    return compiled_results(system, logs, "codegen", "branch", ("clip", "affine", "band", "mask", "before", "first_gap"),
                            "basic", "flow", "branch_first_gap", 513 * 32, 837, 264)


def integer_recovery(drivers, trials):
    names = {"main_body", "main_code", "main_face", "main_facts", "main_shape", "program", "vocab_digits"}
    require(trials, "missing guarded predicate trials")
    for trial in trials:
        for label, driver in drivers.items():
            initial = trial.get(label, {})
            restore = trial.get(label + "_restore", {})
            hashes = initial.get("proof_sha256", {})
            reuse = restore.get("proofs", {})
            require(hashes.keys() == names and all(re.fullmatch("[0-9a-f]{64}", v) for v in hashes.values())
                    and hashes["main_body"] == driver["body"] and restore.get("proof_sha256") == hashes
                    and initial.get("code") == restore.get("code") == {"arm64-function": driver["code"]}
                    and initial.get("status") == restore.get("status") == 0
                    and reuse.get("hits") == reuse.get("count") == driver["restored"] == 6
                    and reuse.get("rate") == 1 and reuse.get("searched") == []
                    and restore.get("labels_searched") == restore.get("prover_processes") == 0,
                    "guarded predicate recovery differs for " + label)


def integer_results(system, logs):
    users = {"integerops": ["accum", "high", "join", "stride"], "choices": ["minimum", "priority", "same", "signed_pick"]}
    result = compiled_results(system, logs, "integer", "integer", (*users["integerops"], *users["choices"], "product"),
                              "flow", "selected", "integer_signed_pick", 15 ** 3, 1154, 92, {"integer_product"})
    modes, edits = (system["integer"][k] for k in ("modes", "edits"))
    after = modes["selected"]
    oracle = after["oracle"]
    require(result["bytes"]["flow"] == 224 and oracle["source_sha256"] == sha(ROOT / "hol/clients/integer.s")
            and oracle["bytes"] == result["bytes"]["selected"] == 92
            and oracle["image_sha256"] == "0a317504dcf30a6f02ad18296c2c034dbcf9bdea1b32122014cc6751c61ffaeb"
            and not modes["flow"]["rules"] and edits["rules"].keys() == after["rules"].keys() == users.keys()
            and edits["reuse"].keys() == {"same", "accum"}, "integer assembly or coverage differs")
    for name, row in after["rules"].items():
        repair = edits["rules"][name]
        hashes = [row["sha256"], repair["damaged_sha256"], repair["restored_sha256"]]
        require(row["users"] == ["integer_" + n for n in users[name]] and row["bytes"] == repair["bytes"] > 1024
                and all(re.fullmatch("[0-9a-f]{64}", k) for k in hashes)
                and hashes[0] == repair["sha256"] == hashes[2] and hashes[0] != hashes[1],
                "missing shared proof or cache recovery for " + name)
    for name, code in edits["reuse"].items():
        require(code == {"arm64-function": after["exports"]["integer_" + name]["function_sha256"]},
                "different compiled output on proof reuse " + name)
    boundary = edits["boundary"]
    require(boundary["limit"] == 3 and boundary["limit"] * 4 == edits["bytes"][1]
            and boundary["below"] == edits["selected"] and boundary["at_limit"] == edits["flow"]
            and boundary["body"] != boundary["baseline"]
            and all(re.fullmatch("[0-9a-f]{64}", boundary[k]) for k in ("body", "baseline")),
            "proof strategy did not track selected code size")
    drivers = edits["guards"]
    require(drivers.keys() == {"inside", "outside"} and all(
        re.fullmatch("[0-9a-f]{64}", v[k]) for v in drivers.values() for k in ("body", "code"))
            and {k: v["bytes"] for k, v in drivers.items()} == {"inside": 128, "outside": 152}
            and all(drivers["inside"][k] != drivers["outside"][k] for k in ("body", "code")),
            "incomplete guarded predicates or proof reuse")
    if "features" in system:
        integer_recovery(drivers, system["features"].get("integer", {}).get("trials"))
    else:
        require(system.get("schema") == "pel-integer-checks-1" and all(v["restored"] == 7 for v in drivers.values()),
                "incomplete historical predicate evidence")
    replay = runpy.run_path(str(ROOT / "hol/loopbudget.py"))["check_replay"]
    replay("integer driver rules", system["integer"]["drivers"], "all")
    return dict(result, rule_bytes=sum(r["bytes"] for r in after["rules"].values()), assembly=oracle["image_sha256"])


def loop_results(system, logs):
    stable = {"loop_width", "loop_mismatch"}
    result = compiled_results(system, logs, "loop", "loop", ("cap", "invert", "mismatch", "suffix", "width", "zip_add"),
                              "integer", "rotated", "loop_zip_add", 514 * 8, 758, 216, stable,
                              rust_cases=16384, same_size=True)
    data = system["loop"]
    before, after = (data["modes"][k] for k in ("integer", "rotated"))
    selected = before["exports"].keys() - stable
    require(all(record["loops"].keys() == record["exports"].keys() for record in (before, after))
            and len(data["edits"]["images"]) == 2
            and all(before["loops"][k] == after["loops"][k] for k in stable), "wrong loop records")
    plain, rotated = data["edits"]["images"]
    for driver, mode in ((plain, before), (rotated, after)):
        target = mode["loops"]["loop_zip_add"]
        require(driver["bytes"] == target["bytes"] and driver["bound"] in (None, target["bound"])
                and re.fullmatch("[0-9a-f]{64}", driver["body"]), "different driver image or bound")
    require(plain["body"] != rotated["body"], "loop proof was not updated")
    checks = runpy.run_path(str(ROOT / "hol/loopcheck.py"))
    for name in stable:
        checks["decode"](before["loops"][name], before["exports"][name]["function_sha256"], before["sizes"][name])
    profiles = checks["compare_images"](data["modes"], selected)
    require(profiles == data["profiles"], "incorrect loop costs")
    exits = data["exits"]
    entries = exits["functions"]
    costs = checks["exit_profiles"](entries)
    replay = runpy.run_path(str(ROOT / "hol/loopbudget.py"))["check_replay"]
    replay("early exits", exits["independent"], "all")
    require(exits["translations"] >= 3117 and costs == exits["profiles"]
            and all(entries[name]["integer"]["source"] == sha(ROOT / "examples" / folder / (name + ".pel"))
                    for name, folder in checks["EXIT_FUNCTIONS"].items()), "invalid exit evidence")
    return dict(result, profiles=profiles, exits=costs)


def compose_results(system, logs):
    names = ("blend", "difference", "longest", "pair_scale", "remaining", "row_at")
    result = compiled_results(system, logs, "compose", "compose", names, "loop", "inlined", "compose_blend",
                              15 ** 3, 939, 140, {"compose_longest"})
    data = system["compose"]
    before, after = (data["modes"][k] for k in ("loop", "inlined"))
    edits = data["edits"]
    require(after["translations"] >= 1078 and before["locks"].keys() == before["exports"].keys()
            and before["locks"] == after["locks"]
            and all(len(pair) == 2 and all(re.fullmatch("[0-9a-f]{64}", x) for x in pair)
                    for pair in before["locks"].values()), "wrong approval records")
    selected = before["exports"].keys() - {"compose_longest"}
    require({"symbol is outside text: compose_blend", "linked bytes differ for compose_blend"} <= {
                cmd.get("rejection") for cmd in system["commands"] if cmd["name"] == "replay"}
            and {"wrong entry combined_entry_face.thy", "wrong entry program.thy"} <= {
                cmd["name"] for cmd in system["commands"]
                if cmd.get("rejection") == "combined_entry: implementation contract differs from main"}
            and edits["changed"].keys() == {"arm64-function"}
            and re.fullmatch("[0-9a-f]{64}", edits["changed"]["arm64-function"])
            and edits["changed"] not in (edits["loop"], edits["inlined"])
            and {"main_body", "plus_body", "times_body", "pair_scale_face", "combined_entry_face"} <= set(edits["same"])
            and not ({"pair_scale_body", "combined_entry_body", "program"} & set(edits["same"])),
            "incomplete composition checks")
    replay = runpy.run_path(str(ROOT / "hol/codegen.py"), init_globals={"require": require})
    lengths = replay["composition_images"](data["modes"])
    require(lengths == data["instructions"] and lengths.keys() == selected
            and result["bytes"]["loop"] == 860 and result["invalidated"] == 35 and result["reused"] == 102,
            "wrong composition costs")
    return dict(result, instructions=lengths)


def stores_results(system, logs):
    writes = ("emit16", "emit32", "emit64", "header", "send16", "send32", "send64")
    result = compiled_results(system, logs, "stores", "stores", (*writes, "gap", "two"),
                              "packed", "stores", "stores_emit16", 514 * 16, 1360, 168,
                              {"stores_gap", "stores_two"}, rust_cases=32768)
    modes, edits = (system["stores"][k] for k in ("modes", "edits"))
    before, after = modes["packed"], modes["stores"]
    oracle = after["oracle"]
    require(result["bytes"]["packed"] == 664 and oracle["source_sha256"] == sha(ROOT / "hol/clients/stores.s")
            and oracle["bytes"] == result["bytes"]["stores"] == 168
            and oracle["image_sha256"] == "95ae545e9e3fa5fdbfd52dbcce4ea0ba8a9a52f4d4d7cbb7acb97b422b7d60e0"
            and not before["rules"] and after["rules"].keys() == {"packed", "stores"}
            and edits["reused"] == {"arm64-function": after["exports"]["stores_send64"]["function_sha256"]},
            "wide stores differ from reference assembly")
    users = ["stores_" + n for n in writes]
    updates, reads, stores = after["updates"], after["rules"]["packed"], after["rules"]["stores"]
    require(updates == before["updates"] and updates["users"] == sorted(after["exports"])
            and reads["users"] == users
            and all(row["bytes"] > 1024 and re.fullmatch("[0-9a-f]{64}", row["sha256"]) for row in (updates, reads))
            and len({row["sha256"] for row in (updates, reads, stores)}) == 3,
            "incomplete slice or register proofs")
    transfer_rules(system, stores, edits["rule"], users, "link without store rules")
    return result


def transfer_rules(system, row, repair, users, command):
    require(row["users"] == users and row["bytes"] == repair["bytes"] > 1024
            and all(re.fullmatch("[0-9a-f]{64}", repair[key]) for key in ("sha256", "damaged_sha256"))
            and row["sha256"] == repair["sha256"] == repair["recovered_sha256"] == repair["restored_sha256"]
            and row["sha256"] != repair["damaged_sha256"]
            and sum(r.get("name") == command and r["status"] == 1
                    and r.get("rejection") == "main_body.lib was proved against a library that is missing or different"
                    for r in system["commands"]) == 1, "missing byte dependency or incomplete cache recovery")


def packed_results(system, logs):
    loads = ("leading16", "little16", "little32", "little64", "network32", "network64")
    result = compiled_results(system, logs, "packed", "packed", (*loads, "gapped", "split"),
                              "inline", "packed", "packed_little16", 514 * 16, 999, 144,
                              {"packed_gapped", "packed_split"}, rust_cases=32768)
    modes, edits = (system["packed"][k] for k in ("modes", "edits"))
    after = modes["packed"]
    oracle = after["oracle"]
    require(result["bytes"]["inline"] == 532 and oracle["source_sha256"] == sha(ROOT / "hol/clients/packed.s")
            and oracle["bytes"] == result["bytes"]["packed"] == 144
            and oracle["image_sha256"] == "26b9eda3fbd4d0a4ccc8fbbce7d1cdcc2a24b328e5cf6845f9c4d4d8eb289ab3"
            and not modes["inline"]["rules"] and after["rules"].keys() == {"packed"}
            and edits["reused"] == {"arm64-function": after["exports"]["packed_network64"]["function_sha256"]},
            "byte assembly or coverage differs")
    transfer_rules(system, after["rules"]["packed"], edits["rule"], ["packed_" + n for n in loads],
                   "link without byte rules")
    return result


def ranges_results(system, logs):
    functions = {f"{op}{width}": f"{target}__pel_u{width}"
                 for op, target in (("from", "copy_from"), ("within", "copy_within"), ("fill", "fill_range"))
                 for width in (8, 64)}
    result = compiled_results(system, logs, "ranges", "ranges", functions, "stores", "ranges", "ranges_from64",
                              8871, 1281, 416, {"ranges_fill8"}, rust_cases=32768)
    data = system["ranges"]
    before, after = (data["modes"][k] for k in ("stores", "ranges"))
    edits = data["edits"]
    expected = {"ranges_" + key: ("main" if key == "fill8" else value) for key, value in functions.items()}
    require(before["entries"] == dict.fromkeys(expected, "main") and after["entries"] == expected
            and before["approvals"] == after["approvals"] and before["approvals"].keys() == expected.keys()
            and all(len(v) == 2 and all(re.fullmatch("[0-9a-f]{64}", k) for k in v) for v in before["approvals"].values())
            and before["rejections"] == []
            and after["rejections"] == ["slot", "ownership", "width", "instance", "writes", "spec"]
            and result["bytes"] == {"stores": 676, "ranges": 416}
            and result["invalidated"] == 5 and result["reused"] == 73
            and edits["changed"] == edits["stores"]
            and edits["sibling"] == {"arm64-function": after["exports"]["ranges_from8"]["function_sha256"]}
            and set(edits["same"]) == {"main_code", "main_shape", "vocab_digits",
                                       *(f"copy_from__pel_u64_{n}" for n in ("face", "shape", "code", "body", "facts"))}
            and all(x["stack_bytes"] == 96 for m in (before, after) for x in m["exports"].values()),
            "unexpected specialization, approval or link proof for ranges")
    failures = {
        "wrong buffer alias": "the same slice is passed as both & and &mut",
        "wrong buffer overflow": "the requires of copy_within__pel_u8 at this call",
        "wrong buffer failure": "the ensures of main at this return",
        "wrong range instance": "linked type instances differ from calls",
        **{"wrong range " + k: "slice layout differs from its concrete types" for k in ("slot", "ownership", "width")},
        **{"wrong range " + k: "forwarded entry does not preserve the contract" for k in ("spec", "writes")},
        **{"shorter step count ranges_within" + k: "arith cannot prove this" for k in ("8", "64")},
    }
    refusals = [row for row in system["commands"] if row.get("name") in failures]
    require(len(refusals) == len(failures) and all(x.get("status", 0) > 0 for x in refusals)
            and {x["name"]: x.get("rejection") for x in refusals} == failures,
            "incomplete negative checks for ranges")
    expected_steps = {
        "copy_within": (2, "((3 + 9) + (9 * (r 4)))"),
        "copy_from": (1, "((2 + 7) + (7 * (r 6)))"),
        "fill_range": (1, "((2 + 5) + (5 * (r 3)))"),
    }
    require(before["bounds"] == after["bounds"] and after["bounds"].keys() == expected.keys()
            and before["rejected_steps"] == []
            and after["rejected_steps"] == ["ranges_within64", "ranges_within8"],
            "missing checks of the cost of a branch")
    for symbol, info in after["bounds"].items():
        leaf = functions[symbol.removeprefix("ranges_")]
        loops, limit = expected_steps[leaf.split("__pel_")[0]]
        require(info == dict(theorem="pel_" + leaf + "_steps", loops=loops, bound=limit, shown=limit),
                "incorrect range step theorem")
    buf = data["buffers"]
    policy = ROOT / "hol/clients/rangebuf.policy"
    entries = json.loads(policy.read_bytes())["exports"]
    receivers = [(i, r) for i, r in enumerate(system["linux_receivers"]) if r["name"] == "rangebuf"]
    require(buf["policy_sha256"] == sha(policy) and len(receivers) == 1 and buf["translations"] >= 1305
            and {"rangebuf-host", "rangebuf-host-rust"} <= set(system["linux"])
            and sorted(x["platform"] for x in buf["linked"]) == ["linux-arm64"] * 2 + ["macos-arm64"] * 2
            and len({x["sha256"] for x in buf["linked"] if re.fullmatch("[0-9a-f]{64}", x["sha256"])}) == 4
            and buf["c_cases"] == 5985 and buf["rust_cases"] == 16384
            and buf["rejections"] == ["alias", "overflow", "failure"]
            and buf["functions"].keys() == entries.keys() == buf["exports"].keys()
            and all(r["exports"] == 4 and r["linked"] == 4 and r["policy_sha256"] == buf["policy_sha256"]
                    and f"PEL LINUX CHECKED /libraries-{i} 4" in logs for i, r in receivers),
            "missing buffer proof, client or negative case")
    runpy.run_path(str(ROOT / "hol/loopbudget.py"))["check_replay"]("buffer operations", buf["independent"], "all")
    for name, info in buf["functions"].items():
        width = "64" if name.endswith("64") else "8"
        modules = ["main", "copy_within__pel_u" + width, "fill_range__pel_u" + width]
        proof = info["proofs"]
        checked = buf["exports"][name]
        require(type(info["bytes"]) is int and info["bytes"] > 0 and info["bytes"] % 4 == 0
                and {m + "_body" for m in modules} == {n for n in proof if n.endswith("_body")}
                and {"program", *(m + "_" + part for m in modules for part in ("facts", "face", "code", "shape"))} <= proof.keys()
                and checked["verified"] and checked["target"] == "pel-arm64-function-1"
                and checked["stack_bytes"] == entries[name]["stack_bytes"]
                and checked["inference_steps"] > 0 and checked["proofs"] > checked["shared_model_proofs"] >= 0
                and {"pel_main_unique", "pel_main_unique_s", "program_machine_code", "program_sized"} <= entries[name]["theorem_sha256"].keys()
                and entries[name]["theorem_sha256"].keys() <= set(checked["checked_theorems"])
                and all(re.fullmatch("[0-9a-f]{64}", k) for k in [*proof.values(), checked["function_sha256"]]),
                "incomplete conditional update " + name)
    return dict(result, buffers=len(entries), buffer_translations=buf["translations"])


def bulk_results(system, logs):
    funcs = ("from8", "from64", "within8", "within64", "fill8", "fill64")
    changed = {"ranges_from8", "ranges_fill8", "ranges_within8"}
    stable = {"ranges_" + x for x in funcs} - changed
    name = "ranges_from8"
    result = compiled_results(system, logs, "bulk", "ranges", funcs, "ranges", "bulk", name,
                              8871, 1281, 484, stable, rust_cases=32768, grows={name, "ranges_within8"}, phase="bulk")
    data = system["bulk"]
    before, after = (data["modes"][k] for k in ("ranges", "bulk"))
    for mode in (before, after):
        approvals = mode["approvals"]
        require(approvals.keys() == stable | changed and all(
            len(pair) == 2 and all(re.fullmatch("[0-9a-f]{64}", k) for k in pair) for pair in approvals.values()),
            "missing copy approvals")
    require(all(before["approvals"][x] == after["approvals"][x] for x in stable)
            and all(a != b for x in changed for a, b in zip(before["approvals"][x], after["approvals"][x]))
            and result["bytes"] == {"ranges": 416, "bulk": 484}
            and result["invalidated"] == 15 and result["reused"] == 63, "unexpected loop approval or proof work")
    edits = data["edits"]
    leaf = "copy_from__pel_u8"
    require(edits["sibling"] == {"arm64-function": after["exports"]["ranges_from64"]["function_sha256"]}
            and edits["changed"].keys() == {"arm64-function"}
            and re.fullmatch("[0-9a-f]{64}", edits["changed"]["arm64-function"])
            and edits["changed"] not in (edits["ranges"], edits["bulk"])
            and set(edits["same"]) == {"main_code", "main_shape", "vocab_digits",
                                       *(leaf + "_" + n for n in ("face", "shape", "code", "body", "facts", "steps"))},
            "unrelated copy changed or wrong contract reused")
    rule = edits["rule"]
    require(rule["bytes"] > 0 and rule["direct"].keys() == {"arm64-function"}
            and re.fullmatch("[0-9a-f]{64}", rule["direct"]["arm64-function"])
            and rule["direct"] != edits["bulk"]
            and all(re.fullmatch("[0-9a-f]{64}", rule[key]) for key in ("sha256", "damaged_sha256"))
            and rule["sha256"] == rule["recovered_sha256"] == rule["restored_sha256"] != rule["damaged_sha256"],
            "missing or damaged copy rule reused")
    image = after["image"]
    check = runpy.run_path(str(ROOT / "hol/bulkcheck.py"))["checked_image"]
    policy = json.loads((ROOT / "hol/clients/ranges.policy").read_bytes())["exports"][name]
    require(policy["parameters"] == ["&[u8]", "usize", "&mut [u8]", "usize", "usize"], "changed copy signature")
    costs = check(image, after["exports"][name]["function_sha256"], after["sizes"][name], (0, 2, 3, 5, 6))
    require(costs == image["costs"] and costs["stride"] == 8 and costs["per_element"] == 2 and costs["cycle"] == 12
            and costs["tail_allowance"] == 70 and costs["entry"] == 1 and costs["exit"] == 4,
            "incorrect copy cost derived from final bytes")
    for mode, limit in ((before, "((2 + 7) + (7 * (r 6)))"), (after, image["bound"])):
        require(mode["steps"] == dict(theorem="pel_" + leaf + "_steps", loops=1, bound=limit, shown=limit),
                "incorrect copy step theorem")
    reasons = {**dict.fromkeys(("exit", "cut", "branch"), "the next state needs"),
               **dict.fromkeys(("read", "write", "advance", "tail"), "loop invariant after the body"),
               "missing": "bulk_limit_8", "budget": "arith cannot prove this"}
    wanted = {"copy " + k + " " + leaf + ("_steps" if k == "budget" else "_body"): v for k, v in reasons.items()}
    fill = after["fill"]
    target = "ranges_fill8"
    driver = "fill_range__pel_u8"
    params = json.loads((ROOT / "hol/clients/ranges.policy").read_bytes())["exports"][target]["parameters"]
    require(params == ["&mut [u8]", "usize", "usize", "usize"], "changed fill signature")
    metrics = check(fill, after["exports"][target]["function_sha256"], after["sizes"][target],
                    (0, 2, 3, 4), fill=True)
    require(metrics == fill["costs"] == dict(stride=8, per_element=2, cycle=9, tail_allowance=49, entry=5, exit=4),
            "incorrect fill cost derived from final bytes")
    for mode, limit in ((before, "((2 + 5) + (5 * (r 3)))"), (after, fill["bound"])):
        require(mode["fill_steps"] == dict(theorem="pel_" + driver + "_steps", loops=1, bound=limit, shown=limit),
                "incorrect fill step theorem")
    changes = edits["fill"]
    for label, mode in (("ranges", before), ("bulk", after)):
        require(changes[label] == {"arm64-function": mode["exports"][target]["function_sha256"]},
                "different fill entry on edit")
    variants = changes["direct"]
    require(variants.keys() == {"offset", "interval", "zero", "repeat"}
            and all(re.fullmatch("[0-9a-f]{64}", x) for x in variants.values())
            and len(set(variants.values())) == len(variants)
            and variants["offset"] == changes["bulk"]["arm64-function"]
            and changes["changed"].keys() == {"arm64-function"}
            and re.fullmatch("[0-9a-f]{64}", changes["changed"]["arm64-function"])
            and changes["changed"] not in (changes["bulk"], changes["ranges"])
            and changes["shared"] == changes["restored"] != changes["damaged"]
            and all(re.fullmatch("[0-9a-f]{64}", changes[k]) for k in ("shared", "damaged")),
            "missing fill rule or stale entry on edit")
    runpy.run_path(str(ROOT / "hol/loopbudget.py"))["check_replay"]("fill edits", changes["replay"], "all")
    fill_errors = {**dict.fromkeys(("exit", "branch"), "the next state needs"),
                   **dict.fromkeys(("cut", "broadcast"), "the loop invariant on entry"),
                   **dict.fromkeys(("write", "advance", "tail", "scalar"), "loop invariant after the body"),
                   "missing": "bulk_repeat_value", "budget": "arith cannot prove this", "mask": "does not give a state"}
    wanted.update({"fill " + k + " " + driver + ("_steps" if k == "budget" else "_body"): v
                   for k, v in fill_errors.items()})
    within = after["within"]
    name = "ranges_within8"
    params = json.loads((ROOT / "hol/clients/ranges.policy").read_bytes())["exports"][name]["parameters"]
    require(params == ["&mut [u8]", "usize", "usize", "usize"], "changed two-way copy signature")
    movement = check(within, after["exports"][name]["function_sha256"], after["sizes"][name],
                     (0, 2, 3, 4), within=True)
    require(movement == within["costs"] == dict(
        entry=3, cycle=12, exit=5, stride=8, per_element=2, tail_allowance=70,
        forward=dict(entry=1, cycle=12, exit=4, stride=8), backward=dict(entry=1, cycle=12, exit=5)),
        "incorrect two-way copy or costs")
    leaf = "copy_within__pel_u8"
    for mode, bound in ((before, "((3 + 9) + (9 * (r 4)))"), (after, within["bound"])):
        require(mode["within_steps"] == dict(theorem="pel_" + leaf + "_steps", loops=2, bound=bound, shown=bound),
                "incorrect two-way copy step theorem")
    paired = edits["within"]
    for label, mode in (("ranges", before), ("bulk", after)):
        require(paired[label] == {"arm64-function": mode["exports"][name]["function_sha256"]},
                "different two-way copy on edit")
    variants = paired["direct"]
    require(variants.keys() == {"same", "offset", "rotated"} and len(set(variants.values())) == 3
            and all(re.fullmatch("[0-9a-f]{64}", digest) for digest in variants.values())
            and variants["same"] == paired["bulk"]["arm64-function"]
            and paired["shared"] == paired["restored"] and re.fullmatch("[0-9a-f]{64}", paired["shared"]),
            "missing two-way proof reuse or recovery")
    runpy.run_path(str(ROOT / "hol/loopbudget.py"))["check_replay"]("two-way edits", paired["replay"], "all")
    within_errors = {**dict.fromkeys(("back_exit", "back_guard", "front_exit", "front_guard",
                                     "back_word", "back_byte"), "the next state needs"),
                     **dict.fromkeys(("back_read", "back_write", "front_read", "front_write", "front_word",
                                     "front_byte", "missing"), "loop invariant after the body"),
                     "direction": "loop invariant on entry", "budget": "arith cannot prove this"}
    wanted.update({"within " + k + " " + leaf + ("_steps" if k == "budget" else "_body"): v
                   for k, v in within_errors.items()})
    require(within["rejections"] == within_errors, "incomplete direction counterexamples")
    refused = [r for r in system["commands"] if r["name"] in wanted and r.get("phase") == "bulk"]
    require(image["rejections"] == reasons and fill["rejections"] == fill_errors and len(refused) == len(wanted)
            and all(x["status"] > 0 for x in refused) and {x["name"]: x.get("rejection") for x in refused} == wanted,
            "incomplete copy counterexamples")
    return dict(result, **costs, fill=metrics, within=movement, rejections=len(refused))


def homes_results(system, logs):
    data = system["homes"]
    hexdigest = "[0-9a-f]{64}"
    modes = data["modes"]
    stored = {"default": ("reserve.policy", {"reserve_append8"}),
              "registers": ("reserve-registers.policy", {"reserve_append8", "reserve_insert8"})}
    require(modes.keys() == stored.keys(), "missing register home modes")
    for mode, (policy, names) in stored.items():
        result = modes[mode]
        entries = json.loads((ROOT / "hol/clients" / policy).read_bytes())["exports"]
        require(result["policy_sha256"] == sha(ROOT / "hol/clients" / policy)
                and result["code"].keys() == result["functions"].keys() == result["stack"].keys() == names
                and all(re.fullmatch(hexdigest, v) for v in result["code"].values())
                and all(result["stack"][k] == entries[k]["stack_bytes"] for k in names)
                and all(type(f["bytes"]) is int and f["bytes"] > 0 and f["bytes"] % 4 == 0 and f["proofs"]
                        and all(re.fullmatch(hexdigest, v) for v in f["proofs"].values()) for f in result["functions"].values()),
                "incomplete register home build " + mode)
    before, after = modes["default"], modes["registers"]
    require(after["functions"]["reserve_append8"]["bytes"] < before["functions"]["reserve_append8"]["bytes"]
            and after["code"]["reserve_append8"] != before["code"]["reserve_append8"], "register homes did not change the code")
    runpy.run_path(str(ROOT / "hol/loopbudget.py"))["check_replay"]("register homes", data["independent"], "all")
    units = {name: dict(proofs=info["proofs"], image=[info["bytes"], after["code"][name]])
             for name, info in after["functions"].items()}
    expected = hashlib.sha256(json.dumps(units, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
    require(data["proof_sets"] == {"go": expected, "py": expected}, "unbound register home proofs")
    chosen, leaf, counts = data["chosen"], data["leaf"], data["instructions"]
    require(leaf == "copy_from__pel_u8" and data["homes"] and set(data["homes"]) <= set(range(19, 29))
            and chosen + "_body" in after["functions"]["reserve_append8"]["proofs"]
            and leaf + "_body" in after["functions"]["reserve_insert8"]["proofs"]
            and 0 < counts[chosen]["registers"] < counts[chosen]["default"]
            and counts[chosen]["default_fused"] > counts[chosen]["registers_fused"]
            and counts[leaf]["registers"] > 0 and counts[leaf]["wide"] == 2, "missing register homes, fusion or wide copy")
    reasons = {**dict.fromkeys(("frame_save", "frame_restore", "fused_temp"), "the postcondition does not follow at the return"),
               "unsaved": "the saved registers are not shown to be kept",
               "fused_flip": "the measure of the loop is not shown to go down",
               **dict.fromkeys(("guard", "remaining", "tail_load", "tail_copy"), "a condition is not provable at q + "),
               "tail_store": "the value of an 8-byte store at q + "}
    rejections = data["rejections"]
    require(rejections.keys() == reasons.keys()
            and all(rejections[k]["unit"] == (chosen if k.startswith(("frame", "unsaved", "fused")) else leaf) + "_body"
                    and rejections[k]["reason"].startswith(reasons[k]) for k in reasons), "incomplete register home counterexamples")
    wanted = {f"homes {k} {v['unit']}": v["reason"] for k, v in rejections.items()}
    refused = [c for c in system["commands"] if c.get("phase") == "homes" and c.get("rejection")]
    require({c["name"]: c["rejection"] for c in refused} == wanted and len(refused) == len(wanted)
            and all(c["status"] == 1 for c in refused), "register home counterexamples were not refused")
    runpy.run_path(str(ROOT / "hol/loopbudget.py"))["check_replay"]("valid fused branch", data["equivalent"], "all")
    accepted = [c["name"] for c in system["commands"] if c.get("phase") == "homes" and c["status"] == 0]
    for command in ("homes fused_valid " + chosen + "_code", "homes fused_valid " + chosen + "_body", "replay homes fused_valid"):
        require(accepted.count(command) == 1, "missing positive control for fused branch")
    return dict(exports=len(after["code"]), homes=data["homes"], rejections=len(wanted), equivalent=data["equivalent"],
                instructions={mode: counts[chosen][mode] for mode in ("default", "registers")})


def handoff_results(system, logs):
    data = system["handoff"]
    hexdigest = "[0-9a-f]{64}"
    stored = ROOT / "hol/clients/handoff.policy"
    entries = json.loads(stored.read_bytes())["exports"]
    owners = {"handoff_" + e for e in ("push_all8", "push_all64", "append8", "append64", "start8", "start64")}
    functions = data["functions"]
    require(data["policy_sha256"] == sha(stored) and len(entries) == 17
            and data["code"].keys() == functions.keys() == data["exports"].keys() == entries.keys()
            and all(re.fullmatch(hexdigest, v) for v in data["code"].values())
            and {k for k, f in functions.items() if f["owner"]} == owners == {k for k, v in entries.items() if v.get("owners")}
            and all(type(f["bytes"]) is int and f["bytes"] > 0 and f["bytes"] % 4 == 0 and f["proofs"]
                    and all(re.fullmatch(hexdigest, v) for v in f["proofs"].values()) for f in functions.values()),
            "incomplete handoff build")
    sizes = {}
    for name, entry in entries.items():
        info = functions[name]
        bodies = info.get("bodies", {})
        require(bodies.keys() == {k for k in info["proofs"] if k.endswith("_body")}
                and all(type(v) is int and v > 0 and sizes.setdefault(info["proofs"][k], v) == v for k, v in bodies.items()),
                "different handoff body sizes for " + name)
        checked = data["exports"][name]
        approved = (json.dumps(entry, indent=2, ensure_ascii=False) + "\n").encode()
        output = "pel_main_unique_" + entry["output"] + ("_kept" if name in owners else "")
        require(checked["verified"] is True and checked["target"] == entry["format"] == "pel-arm64-function-1"
                and checked["policy_sha256"] == hashlib.sha256(approved).hexdigest()
                and checked["function_sha256"] == data["code"][name]
                and checked["stack_bytes"] == entry["stack_bytes"] and checked["inference_steps"] > 0
                and checked["proofs"] > checked["shared_model_proofs"] >= 0
                and {"program", "main_body", "main_code", "main_face", "main_facts", "main_shape"} <= functions[name]["proofs"].keys()
                and {"pel_main_unique", output, "program_machine_code", "program_sized"} <= entry["theorem_sha256"].keys()
                and sorted(checked["checked_theorems"]) == sorted(entry["theorem_sha256"]),
                "inconsistent handoff receipt for " + name)
    receivers = [(i, r) for i, r in enumerate(system["linux_receivers"]) if r["name"] == "handoff"]
    images = [x["sha256"] for x in data["linked"]]
    require(data["c_cases"] == 1523 and data["rust_cases"] == 65536 and data["translations"] >= 4504
            and {"handoff-host", "handoff-host-rust"} <= set(system["linux"])
            and sorted(x["platform"] for x in data["linked"]) == ["linux-arm64"] * 2 + ["macos-arm64"] * 2
            and len(set(images)) == 4 and all(re.fullmatch(hexdigest, image) for image in images)
            and len(receivers) == 1 and all(r["phase"] == "handoff" and r["policy_sha256"] == data["policy_sha256"]
                and r["exports"] == len(entries) and r["linked"] == 4 and r["images"] == images
                and f"PEL LINUX CHECKED /libraries-{i} 4" in logs.splitlines() for i, r in receivers)
            and re.fullmatch(hexdigest, data["altered"]) and data["altered"] != data["code"]["handoff_push_all8"],
            "incomplete handoff clients")
    runpy.run_path(str(ROOT / "hol/loopbudget.py"))["check_replay"]("handoff", data["independent"], "all")
    units = {name: dict(proofs=info["proofs"], bodies=info["bodies"], image=[info["bytes"], data["code"][name]])
             for name, info in functions.items()}
    expected = hashlib.sha256(json.dumps(units, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
    require(data["proof_sets"] == {"go": expected, "py": expected}, "unbound handoff proofs")
    reasons = {"policy_owner_dropped": ("handoff policy_owner_dropped", "missing checked theorem pel_main_unique_pel__own_b"),
               "policy_owner_length": ("handoff policy_owner_length", "owner records differ from policy"),
               "policy_owner_element": ("handoff policy_owner_element", "owner records differ from policy"),
               "policy_owner_renamed": ("handoff policy_owner_renamed", "missing checked theorem pel_main_unique_pel__own_b"),
               "header_order": ("replay", "library artifact differs: handoff.h"),
               "lock_owner": ("handoff lock", "owner record differs from approval"),
               "report_spare": ("handoff spare", "function output is not uniquely determined"),
               "callee_growth": ("handoff callee_growth main_body", "condition: r 2 + r 4 <= r 1 ==> k1 0 = r 2 + r 4"),
               "callee_bound": ("handoff callee_bound main_body", "condition: k1 0 <= r 3")}
    rejections = data["rejections"]
    require(rejections.keys() == reasons.keys() and all(rejections[k]["reason"] == v for k, (_, v) in reasons.items()),
            "incomplete handoff counterexamples")
    for key, caller, unit in (("callee_growth", "push_all8", "push_all__pel_u8_face"),
                              ("callee_bound", "copy8", "push_all8_face")):
        require(rejections[key] == dict(caller=caller, replacement=unit, unit="main_body", reason=reasons[key][1])
                and unit in functions["handoff_" + caller]["proofs"], "wrong handoff callee")
    wanted = {**dict(reasons.values()), "altered handoff image": "program_machine differs from "}
    original = bytes.fromhex(data["images"]["original"])
    require(len(original) == functions["handoff_push_all8"]["bytes"]
            and hashlib.sha256(original).hexdigest() == data["code"]["handoff_push_all8"], "unbound handoff image")
    mutants = runpy.run_path(str(ROOT / "hol/handoffcheck.py"))["counterexamples"](original)
    require(data["images"]["rejected"] == {name: hashlib.sha256(image).hexdigest() for name, image in mutants.items()},
            "different handoff counterexamples")
    wanted.update({"handoff " + name: "program_machine differs from " for name in mutants})
    refused = [c for c in system["commands"] if c.get("phase") == "handoff" and c.get("rejection")]
    require({c["name"]: c["rejection"] for c in refused} == wanted and len(refused) == len(wanted)
            and all(c["status"] == 1 for c in refused), "handoff counterexamples were not refused")
    cases = (ROOT / "examples/handoff_bad/expected.tsv").read_text().splitlines()
    require(data["refused"] == len(cases) >= 27, "handoff programs were not refused")
    edits = data["edits"]
    for label in ("contract_replay", "replay"):
        runpy.run_path(str(ROOT / "hol/loopbudget.py"))["check_replay"]("handoff " + label, edits[label], "all")
    require(edits["changes"] == {"contract": ["main_body", "main_face", "main_facts"],
                                 "callee": ["program", "push_all__pel_u8_body", "push_all__pel_u8_code"]}
            and edits["rejected"] == {"caller": "loop invariant is not shown again", "result": "postcondition does not follow",
                                      "callee_element": "loop invariant is not shown again"}
            and edits["lend"] == {"arm64-function": data["code"]["handoff_copy8"]}
            and edits["callee"].keys() == edits["lend"].keys()
            and re.fullmatch(hexdigest, edits["callee"]["arm64-function"])
            and edits["lend"] != edits["callee"], "incomplete handoff edit loop")
    return dict(exports=len(functions), owners=len(owners), rejections=len(wanted), refused=data["refused"],
                c_cases=data["c_cases"], rust_cases=data["rust_cases"])


def resize_results(system, logs):
    errors = {"expired": "after owner a was resized", "moved": "after owner a was moved",
              "pool": "owner a belongs to s", "rebind": "cannot rebind a"}
    errors.update(retire=errors["expired"], loan=errors["expired"], condition="the ensures of main at a return",
                  failure="the ensures of main at a return")
    errors.update({"local_" + k: "resize requires the standard copy_from module" for k in ("pel", "peli", "steps", "hints")})
    return owned_results(system, logs, "resize", ("adjust", "tail", "relocate", "append", "observe"),
                         2938, 6930, errors, "buffer_", {"tail"}, {"adjust", "append", "observe"},
                         "adjust", "tail", 204)


def vector_results(system, logs):
    errors = dict.fromkeys(("past_read", "past_write", "past_slice", "pool_read", "pool_write",
                            "pool_after_borrow", "parent_read", "truncated", "reshaped", "qoverflow"), "this assert")
    errors.update(past_call="the requires of observe", expired="after owner b was consumed",
                  wrong_kind="type annotation does not match", consumed="capacity needs a live buffer owner",
                  leak_capacity="capacity needs a live buffer owner", child="while it holds allocation p")
    return owned_results(system, logs, "vector", ("push", "truncate", "reserve", "relocate", "extend"),
                         2672, 8855, errors, "owned_", {"push", "truncate", "reserve"}, {"relocate", "extend"},
                         "relocate", "reserve", 228, ("spare", "empty"))


def same_proofs(edited, built):
    return edited.keys() == built.keys() and all(
        re.fullmatch("[0-9a-f]{64}", v) and (k.endswith("_body") or v == built[k]) for k, v in edited.items())


def sequence_results(system, logs):
    errors = dict.fromkeys(("past_read", "past_join", "past_write", "past_slice", "full_read", "overflow"),
                           "this assert needs a proof of the bounds of b")
    errors.update(dict.fromkeys(("borrow", "backedge", "exclusive"), "cannot update b while part p is live"))
    errors.update(spare="non-overlap of s and the live borrow b", nested_borrow="cannot update b while part t is live",
                  child="while it holds allocation c", moved="cannot use b after owner b was moved",
                  released="cannot use b after owner b was freed", expired="cannot use b after owner b was consumed",
                  join="inconsistent ownership of b across branches", back_move="loop must preserve ownership of b",
                  back_free="loop must preserve ownership of b", element="type annotation does not match the value",
                  loan="p needs a mutable buffer owner")
    ops = ("append", "fill", "strip", "replace")
    result = owned_library_results(system, logs, "sequence", ops, 1780, 8855, errors, "buffer_", set(ops), set(), False)
    return append_results(system, "sequence", "buffer_append", "strip", "strip64", result)


def reserve_results(system, logs):
    errors = dict.fromkeys(("part", "mutable", "backedge"), "cannot update b while part p is live")
    errors.update(dict.fromkeys(("length", "spare"), "this assert needs a proof of the bounds of s and the bounds of b"))
    errors.update(nested="cannot update b while part t is live", child="while it holds allocation c",
                  moved="cannot use b after owner b was moved", released="cannot use b after owner b was freed",
                  join="inconsistent ownership of b across branches", loan="p needs a mutable buffer owner",
                  pool="s needs a mutable buffer owner", exclusive="non-overlap of s and the live borrow b")
    errors.update({"local_" + k: "try_reserve requires the standard copy_from module" for k in ("pel", "peli", "steps", "hints")})
    ops = ("append", "extend", "insert", "reserve")
    result = owned_library_results(system, logs, "reserve", ops, 2426, 8855, errors, "buffer_",
                                   {"append", "extend"}, {"reserve"}, False, {"append": "append_growing"})
    return append_results(system, "reserve", "append_growing", "relocate", "reserve64", result)


def batch_results(system, logs):
    errors = dict.fromkeys(("part", "mutable", "alias", "backedge"), "cannot update b while part p is live")
    errors.update(dict.fromkeys(("self", "self_range"), "cannot extend b from itself"))
    errors.update(start="cannot copy owner", count="cannot copy owner", moved="cannot use b after owner b was moved",
                  released="cannot use b after owner b was freed", join="inconsistent ownership of b across branches",
                  pool="s needs a mutable buffer owner", unnamed="expected a named slice",
                  empty="this assert needs a proof of the bounds of b", overlap="the same slice is passed as both & and &mut",
                  width="a slice whose elements are a different size")
    for entry, method in (("join8", "try_extend"), ("gather64", "try_extend_from")):
        errors.update({entry + "_local_" + k: method + " requires the standard copy_from module"
                       for k in ("pel", "peli", "steps", "hints")})
    ops = ("join", "push_all", "gather", "window", "grow_batch", "replace_tail")
    result = owned_library_results(system, logs, "batch", ops, 3880, 16384, errors, "buf_",
                                   {"push_all", "window"}, {"replace_tail"}, False)
    sibling = system["batch"].get("sibling")
    require(isinstance(sibling, dict), "missing sibling buffer verification")
    ops = ("prefix", "suffix", "on_failure")
    result["sibling"] = owned_library_results(dict(system, sibling=sibling), logs, "sibling", ops,
                                                2180, 16384, {}, "append_", set(), set(), False, phase="batch")
    check = runpy.run_path(str(ROOT / "hol/loopbudget.py"))["check_replay"]
    check("sibling operations", sibling["independent"], "all")
    return append_results(system, "batch", "buf_join", "gather", "gather64", result, entry="join8")


def within_results(system, logs):
    errors = dict.fromkeys(("part", "mutable", "backedge"), "cannot update b while part p is live")
    errors.update(dict.fromkeys(("self", "self_range"), "cannot extend b from itself"))
    errors.update(start="cannot copy owner", count="cannot copy owner", moved="cannot use b after owner b was moved",
                  released="cannot use b after owner b was freed", join="inconsistent ownership of b across branches",
                  pool="s needs a mutable buffer owner", empty="this assert needs a proof of the bounds of b")
    for entry in ("extend_range8", "grow_range64"):
        errors.update({entry + "_local_" + k: "try_extend_within requires the standard copy_within module"
                       for k in ("pel", "peli", "steps", "hints")})
    ops = ("extend_range", "copy_range", "grow_range", "replace_range", "repeat_prefix")
    result = owned_library_results(system, logs, "within", ops, 3646, 16384, errors, "buf_",
                                   set(), {"replace_range"}, False, copy="copy_within")
    return append_results(system, "within", "buf_extend_range", "grow", "grow_range64", result, entry="extend_range8")


def append_results(system, label, routine, paired, companion, result, entry="append8"):
    r = system[label]
    altered = [c for c in system["commands"] if c["name"] == f"altered {label} image"]
    require(len(altered) == 1 and altered[0].get("phase") == label and altered[0].get("status") == 1
            and altered[0].get("rejection") == "program_machine differs from "
            and re.fullmatch("[0-9a-f]{64}", r["altered"])
            and r["altered"] not in {v["function_sha256"] for v in r["exports"].values()},
            "missing rejection of an altered library image")
    edits = r["edits"]
    trial, = system["features"][label]["trials"]
    check = runpy.run_path(str(ROOT / "hol/loopbudget.py"))["check_replay"]
    check(label + " operations", r["independent"], "all")
    for k in ("contract_replay", "bounded_replay", "replay", paired + "_replay"):
        check(label + " " + k, edits[k], "all" if k in ("contract_replay", "bounded_replay") else "go")
        require(trial[k]["replay"] == edits[k], "wrong replay of " + k)
    rejected = ("wrong", "count", "element", "offset")
    for key, export, repeats in [
        ("append", label + "_" + entry, ("repeat", "restore", "undo", *("fixed_" + k for k in rejected))),
        (paired, label + "_" + companion, (paired + "_repeat",)),
    ]:
        base = trial[key]
        require(base["status"] == 0 and same_proofs(base["proof_sha256"], r["functions"][export]["proofs"])
                and edits[key] == base["code"] == {"arm64-function": r["exports"][export]["function_sha256"]},
                "wrong append input or output for " + key)
        for repeat in repeats:
            row = trial[repeat]
            require(row["status"] == 0 and row["prover_processes"] == 0
                    and row["proofs"]["count"] == row["proofs"]["hits"] > 0
                    and all(row[k] == base[k] for k in ("proof_sha256", "sources", "code")),
                    "inconsistent proof recovery in " + repeat)
    expected = dict(contract=["main_body", "main_face", "main_facts"],
                    bounded=[routine + "__pel_u8_body", routine + "__pel_u8_code", "program"])
    append = trial["append"]
    require(edits["changes"] == expected and trial["contract"]["code"] == edits["append"]
            and trial["bounded"]["code"] == edits["bounded"] != edits["append"]
            and edits["bounded"].keys() == {"arm64-function"}
            and re.fullmatch("[0-9a-f]{64}", edits["bounded"]["arm64-function"])
            and "program" in trial["contract"]["rebindings"]["kept"], "incorrect changes to append code")
    sources = append["sources"]
    changes = set()
    for k in (*expected, *rejected):
        row = trial[k]
        path = "main.pel" if k in ("wrong", "contract") else routine + ".pel"
        changed = row["sources"]
        require(changed.keys() == sources.keys() and {f for f in sources if sources[f] != changed[f]} == {path}
                and re.fullmatch("[0-9a-f]{64}", changed[path]) and changed[path] not in changes,
                "wrong append edit in " + k)
        changes.add(changed[path])
        if k in rejected:
            require(row["status"] == 1 and "code" not in row and "proof_sha256" not in row,
                    "stale append proof after " + k)
        else:
            old, new = append["proof_sha256"], row["proof_sha256"]
            require(row["status"] == 0 and old.keys() == new.keys()
                    and sorted(f for f in old if old[f] != new[f]) == expected[k]
                    and all(re.fullmatch("[0-9a-f]{64}", h) for h in new.values()), "wrong append dependencies in " + k)
    return result


def owned_library_results(system, logs, label, operations, translations, c_cases, errors, prefix, local, guarded, steps,
                          routines=None, copy="copy_from", phase=None):
    r = system[label]
    policy = ROOT / "hol/clients" / (label + ".policy")
    entries = json.loads(policy.read_bytes())["exports"]
    receivers = [(i, h) for i, h in enumerate(system["linux_receivers"]) if h["name"] == label and h.get("phase") == (phase or label)]
    names = {f"{label}_{op}{width}" for op in operations for width in (8, 64)}
    require(len(receivers) == 1 and r["policy_sha256"] == sha(policy)
            and names == r["functions"].keys() == r["exports"].keys() == entries.keys()
            and r["translations"] >= translations and r["c_cases"] == c_cases and r["rust_cases"] == 16384
            and {label + "-host", label + "-host-rust"} <= set(system["linux"])
            and sorted(x["platform"] for x in r["linked"]) == ["linux-arm64"] * 2 + ["macos-arm64"] * 2
            and len({x["sha256"] for x in r["linked"] if re.fullmatch("[0-9a-f]{64}", x["sha256"])}) == 4
            and all(h["policy_sha256"] == r["policy_sha256"] and h["exports"] == len(names) and h["linked"] == 4
                    and h["images"] == [x["sha256"] for x in r["linked"]]
                    and f"PEL LINUX CHECKED /libraries-{i} 4" in logs.splitlines() for i, h in receivers),
            "incomplete " + label + " verification or execution")
    total = 0
    for name in sorted(names):
        op, width = re.fullmatch(label + r"_([a-z]+(?:_[a-z]+)*)(8|64)", name).groups()
        modules = {"main"}
        routine = (routines or {}).get(op, prefix + op)
        if op != "observe":
            modules.add(routine + "__pel_u" + width)
        if op not in local:
            modules.add(copy + "__pel_u" + width)
        entry, info, checked = entries[name], r["functions"][name], r["exports"][name]
        approved = (json.dumps(entry, indent=2, ensure_ascii=False) + "\n").encode()
        proofs = info["proofs"]
        tactics = {(routine if op in local else copy) + "__pel_u" + width + "_steps"} if steps else set()
        require(type(info["bytes"]) is int and info["bytes"] > 0 and info["bytes"] % 4 == 0
                and info["guarded"] is (op in guarded)
                and proofs.keys() == {"program", "vocab_digits", *tactics,
                                      *(m + "_" + part for m in modules for part in ("body", "code", "face", "facts", "shape"))}
                and entry["output"] == "s" and entry["parameters"][0] == "&mut [u" + width + "]"
                and checked["policy_sha256"] == hashlib.sha256(approved).hexdigest()
                and checked["verified"] is True and checked["target"] == "pel-arm64-function-1"
                and checked["stack_bytes"] == entry["stack_bytes"] and checked["inference_steps"] > 0
                and checked["proofs"] > checked["shared_model_proofs"] >= 0
                and {"pel_main_unique", "pel_main_unique_s", "program_machine_code", "program_sized"} <= entry["theorem_sha256"].keys()
                and entry["theorem_sha256"].keys() <= set(checked["checked_theorems"])
                and all(re.fullmatch("[0-9a-f]{64}", k) for k in [*proofs.values(), checked["function_sha256"]]),
                "incomplete proof for " + name)
        total += info["bytes"]
    if label in {"batch", "sibling", "within"} or "proof_sets" in r:
        units = {name: dict(proofs=info["proofs"], image=[info["bytes"], r["exports"][name]["function_sha256"]])
                 for name, info in r["functions"].items()}
        expected = hashlib.sha256(json.dumps(units, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
        require(r.get("proof_sets") == {"go": expected, "py": expected}, "unbound independent proofs for " + label)
    refusal = "wrong " + label + " "
    refused = [c for c in system["commands"] if c.get("phase") == label and c["name"].startswith(refusal)]
    require(r["rejections"] == errors and len(refused) == len(errors)
            and {c["name"][len(refusal):]: c.get("rejection") for c in refused if c.get("status") == 1} == errors,
            "missing rejection of an invalid " + label)
    return dict(exports=len(entries), translations=r["translations"], rejections=len(errors), bytes=total)


def owned_results(system, logs, label, operations, translations, c_cases, errors, prefix, local, guarded,
                  movement, single, max_bytes, bad_lengths=()):
    result = owned_library_results(system, logs, label, operations, translations, c_cases, errors,
                                   prefix, local, guarded, True)
    r = system[label]
    check = runpy.run_path(str(ROOT / "hol/loopbudget.py"))["check_replay"]
    edits = r["edits"]
    check(label + " operations", r["independent"], "all")
    check(label + " contract", edits["contract_replay"], "all")
    check(label + " recovery", edits["replay"], "go")
    check("separation logic", edits["separation_replay"], "go")
    check("default " + label, edits["default_replay"], "go")
    trial = system["features"][label]["trials"][0]
    moved = label + "_" + movement + "8"
    direct = label + "_" + single + "64"
    module = prefix + single + "__pel_u64"
    require(edits["sizes"]["default"] == r["functions"][direct]["bytes"]
            and type(edits["sizes"]["tail"]) is int and 0 < edits["sizes"]["tail"] <= max_bytes
            and edits["sizes"]["tail"] % 4 == 0
            and trial["tail"]["code"] == edits["separation"] == trial["tail_repeat"]["code"]
            and trial["default"]["code"] == edits["tail"] == trial["default_repeat"]["code"]
            and trial["tail"]["sources"] == trial["default"]["sources"]
            and trial["contract_replay"]["replay"] == edits["contract_replay"]
            and all(trial[name]["replay"] == edits[name] for name in ("separation_replay", "default_replay", "replay"))
            and all(trial[key]["code"] == edits["move"] for key in ("move", "repeat", "contract", "restore", "recover"))
            and trial["wrong"]["status"] == 1 and "program" in trial["contract"]["rebindings"]["kept"],
            "inconsistent edit and library evidence")
    for initial, repeats in (("move", ("repeat", "restore", "recover", *("fixed_" + k for k in bad_lengths))), ("tail", ("tail_repeat",)),
                             ("default", ("default_repeat",))):
        base = trial[initial]
        for key in repeats:
            row = trial[key]
            require(row["prover_processes"] == 0 and row["proofs"]["count"] == row["proofs"]["hits"] > 0
                    and all(row[k] == base[k] for k in ("proof_sha256", "sources", "code")),
                    "inconsistent proof recovery at " + key)
    for key in bad_lengths:
        original, row = trial["move"]["sources"], trial[key]
        changed = row["sources"]
        require(original.keys() == changed.keys() and {k for k in original if original[k] != changed[k]}
                == {prefix + movement + ".pel"} and row["status"] == 1 and "code" not in row and "proof_sha256" not in row,
                "wrong length edit or stale proof in " + key)
    require(len({trial[k]["sources"][prefix + movement + ".pel"] for k in bad_lengths}) == len(bad_lengths),
            "duplicate invalid lengths")
    for key in ("contract", "wrong"):
        original, sources = trial["move"]["sources"], trial[key]["sources"]
        require(original.keys() == sources.keys() and {k for k in original if original[k] != sources[k]} == {"main.pel"},
                "unexpected " + label + " source change")
    require(trial["wrong"]["sources"] != trial["contract"]["sources"] and "code" not in trial["wrong"]
            and "proof_sha256" not in trial["wrong"], "invalid " + label + " produced outputs")
    before, after = (trial[key]["proof_sha256"] for key in ("move", "contract"))
    tail, default = (trial[key]["proof_sha256"] for key in ("tail", "default"))
    require(before.keys() == after.keys() == r["functions"][moved]["proofs"].keys() - {"copy_from__pel_u8_steps"}
            and {k for k in before if before[k] != after[k]} == {"main_body", "main_face", "main_facts"}
            and tail.keys() == default.keys() - {module + "_steps"}
            and default == r["functions"][direct]["proofs"]
            and all(tail[k] == default[k] for k in ("main_face", module + "_face"))
            and all(re.fullmatch("[0-9a-f]{64}", digest) for proofs in (before, after, tail) for digest in proofs.values()),
            "inconsistent proof changes across " + label + " variants")
    expected = {k for k in before if before[k] == after[k]}
    require(edits["same"] == sorted(expected)
            and edits["move"] == {"arm64-function": r["exports"][moved]["function_sha256"]}
            and edits["tail"] == {"arm64-function": r["exports"][direct]["function_sha256"]},
            "different " + label + " outputs or proof reuse")
    return result


def stream_results(system):
    programs = dict(frame="readframe", stats="readstats", pair="readpair", tally="readtally",
                    copy="copyio", cat="catio", up="upio", count="wcio", lines="linecount",
                    head="head", pump="pump", errio="errio")
    required = {"program_contract", "program_sized", "program_traces", "linux_made", "linux_sized",
                "pel_main_unique", "pel_main_unique_out"}
    images = set()
    for key, name in programs.items():
        receipt = system["readers"][key]
        built = system["linux_builds"].get(name + ".linux", {})
        payload = (json.dumps(receipt, ensure_ascii=False, indent=2) + "\n").encode()
        require(receipt in system["linux_services"] and receipt["verified"]
                and receipt["target"] == "pel-linux-arm64-stream-2"
                and required <= set(receipt["checked_theorems"]) and receipt["inference_steps"] > 0
                and built.get("receipt_sha256") == hashlib.sha256(payload).hexdigest(),
                "missing or inconsistent stream verification for " + name)
        images.add(receipt["elf_sha256"])
    require(len(images) == len(programs), "expected distinct stream images")


def systems_result(system, logs, tools):
    phases = ["library", "registers", "portability", "conversions", "signed", "loops", "buffers", "wordbuf", "slices",
              "paired", "packet", "ownership", "abstraction", "streams", "packages", "modules", "storage", "actors", "services", "files", "loans", "allocations", "generics", "owners", "layouts", "readers", "utilities", "endpoints", "regions", "calls", "atomics", "codegen", "integer", "loop", "compose", "packed", "stores", "ranges", "bulk", "resize", "vector", "sequence", "reserve", "batch", "within", "homes", "handoff", "fields", "arenas", "vectors", "vecuse", "partitions", "units", "windows", "nested", "variants", "lean", "guidance", "spans", "mutable", "lanes", "returns", "slots", "remap", "narrow", "samples", "decisions", "forwarding", "transfers", "grouped", "equations", "views", "fieldviews", "outcomes", "scoped", "dispatch", "heap", "gvec", "utext", "collections", "propagate", "tableview", "wordvalues", "placement", "cursors", "guards", "extents", "ownedslots", "results", "trycollect", "limitlib", "stackgate", "pairlib", "lendlib", "rangelib", "stackargs", "bloblib", "windowsafe", "fifo", "mapped", "queue", "scopemap"]
    require(all(f"Passed {name} in " in logs and name in system for name in phases), "incomplete systems phases")
    reports = system["linux_receivers"]
    cases = set(system["linux"])
    require(len(cases) == len(system["linux"]) >= 1697 and len(reports) >= 47 and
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
    require(set(loans["assertions"]["code"]) == {"branch", "nested", "loop", "named"}
            and all(re.fullmatch("[0-9a-f]{64}", h) for h in loans["assertions"]["code"].values())
            and re.fullmatch(r"checked: ([1-9][0-9]* traces, [1-9][0-9]* inferences, [1-9][0-9]* bytes) by check\.go; \1 by check\.py; unchecked: 0",
                             loans["assertions"]["independent"])
            and sorted(c["name"] for c in system["commands"] if c["name"].startswith("build guarded_")
                       and c.get("rejection") == "this is asserted here and does not follow")
            == ["build guarded_branch"] * 2 + ["build guarded_loop"] + ["build guarded_named"] * 4 + ["build guarded_nested"]
            and loans["assertions"]["code"]["named"] == loans["assertions"]["code"]["branch"]
            and sorted(c["rejection"] for c in system["commands"] if c["name"] == "build guarded_named"
                       and c.get("rejection") and c["rejection"] != "this is asserted here and does not follow")
            == ["needs a condition on entry values"] * 2 + ["under accepts only assertions", "under needs a named implication"],
            "incomplete guarded assertion checks")
    arena = system["allocations"]
    require(len(arena["linked"]) == 8 and arena["c_triples"] == 42768 and arena["rust_cases"] == 65536
            and arena["rejected_translations"] >= 600 and len(arena["valid"]) >= 4
            and {"escape", "failed", "missing", "past", "conflict", "readonly", "corrupt"} <= set(arena["rejected"])
            and {"scratch-arm64", "scratch-arm64-rust", "scratch-x86_64", "scratch-x86_64-rust"} <= cases
            and any(r["name"] == "scratch" and r["exports"] == 4 and r["linked"] == 8
                    and r["policy_sha256"] == arena["policy_sha256"] for r in reports),
            "incomplete scoped allocation checks")
    owned = system["owners"]
    require(len(owned["linked"]) == 8 and owned["c_cases"] == 68782 and owned["rust_cases"] == 65536
            and owned["refill_cases"] == 1169294 and len(owned["contracts"]) == 5
            and owned["joins"]["replay"]["verified"] and owned["joins"]["combined"][:2] == owned["joins"]["separate"][:2]
            and owned["joins"]["combined"][2] != owned["joins"]["separate"][2]
            and owned["rejected_translations"] > 0 and len(owned["rejected"]) >= 35
            and {"double", "wrong", "branch", "held", "backedge", "stale", "copy", "descendant", "nested_length"}
            <= set(owned["rejected"])
            and {"both", "early", "child", "empty", "predicate", "wide"} <= set(owned["valid"])
            and {"wide", "predicate", "both"} <= owned["proofs"].keys()
            and all(p["verified"] and {"program_machine_code", "xprogram_machine_code"} <= set(p["checked_theorems"])
                    for p in owned["proofs"].values()) and len(owned["restored"]) == 4
            and {"owned-arm64", "owned-arm64-rust", "owned-x86_64", "owned-x86_64-rust"} <= cases
            and {"invalid loop wide branch", "invalid retire"} <= {c["name"] for c in system["commands"] if "rejection" in c}
            and any(r["name"] == "owned" and r["exports"] == 5 and r["linked"] == 8
                    and r["policy_sha256"] == owned["policy_sha256"] for r in reports),
            "incomplete ownership or storage reuse checks")
    layouts = system["layouts"]
    require(len(layouts["linked"]) == 8 and len(layouts["contracts"]) == 6
            and layouts["c_cases"] == layouts["rust_cases"] == 65536 and layouts["rejected_translations"] > 0
            and layouts["metadata"]["compared"] >= 74 and layouts["metadata"]["rejected"] >= 10
            and len(layouts["rejected"]) >= 14 and {"align", "bounds", "index", "limit", "borrow", "duplicate"}
            <= set(layouts["rejected"]) and layouts["valid"] >= 5
            and {"overlap", "owner", "choice"} <= layouts["proofs"].keys()
            and all(p["verified"] and {"program_machine_code", "xprogram_machine_code"} <= set(p["checked_theorems"])
                    for p in layouts["proofs"].values()) and layouts["edits"]["replay"]["verified"]
            and layouts["edits"]["original"].keys() == {"arm64-function", "x86_64-function"}
            and all(v != layouts["edits"]["changed"][k] for k, v in layouts["edits"]["original"].items())
            and {"records-arm64", "records-arm64-rust", "records-x86_64", "records-x86_64-rust"} <= cases
            and {"stale endian contract", "stale size contract", "invalid endian policy"}
            <= {c["name"] for c in system["commands"] if "rejection" in c}
            and any(r["name"] == "records" and r["exports"] == 6 and r["linked"] == 8
                    and r["policy_sha256"] == layouts["policy_sha256"] for r in reports),
            "incomplete memory layout checks")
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
    calls = calls_results(system, logs)
    regions = region_results(system, logs)
    atomics = atomic_results(system, logs)
    codegen = codegen_results(system, logs)
    integer = integer_results(system, logs)
    loops_checked = loop_results(system, logs)
    composed = compose_results(system, logs)
    packed_reads = packed_results(system, logs)
    packed_writes = stores_results(system, logs)
    ranges = ranges_results(system, logs)
    bulk = bulk_results(system, logs)
    resized = resize_results(system, logs)
    vector = vector_results(system, logs)
    sequence = sequence_results(system, logs)
    reserve = reserve_results(system, logs)
    batch = batch_results(system, logs)
    within = within_results(system, logs)
    homes = homes_results(system, logs)
    handoff = handoff_results(system, logs)
    fields = runpy.run_path(str(ROOT / "hol/fieldcheck.py"))["release_fields"](ROOT, system, logs)
    arenas = runpy.run_path(str(ROOT / "hol/arenacheck.py"))["release_arenas"](ROOT, system, logs)
    vectors = runpy.run_path(str(ROOT / "hol/veccheck.py"))["release_vectors"](ROOT, system, logs)
    partitions = runpy.run_path(str(ROOT / "hol/modulecheck.py"))["release_partitions"](ROOT, system, logs)
    units = runpy.run_path(str(ROOT / "hol/unitcheck.py"))["release_units"](ROOT, system, logs)
    windows = runpy.run_path(str(ROOT / "hol/readcheck.py"))["release_windows"](ROOT, system, logs)
    nested = runpy.run_path(str(ROOT / "hol/nestedcheck.py"))["release_nested"](ROOT, system, logs)
    lean = runpy.run_path(str(ROOT / "hol/leancheck.py"))["release_lean"](ROOT, system, logs)
    guidance = runpy.run_path(str(ROOT / "hol/guidancecheck.py"))["release_guidance"](ROOT, system, logs)
    spans = runpy.run_path(str(ROOT / "hol/windowcheck.py"))["release_spans"](ROOT, system, logs)
    mutable = runpy.run_path(str(ROOT / "hol/mutablecheck.py"))["release_mutable"](ROOT, system, logs)
    remap = runpy.run_path(str(ROOT / "hol/mapcheck.py"))["release_remap"](ROOT, system, logs)
    narrow = runpy.run_path(str(ROOT / "hol/conversioncheck.py"))["release_conversions"](ROOT, system, logs)
    forwarding = runpy.run_path(str(ROOT / "hol/forwardcheck.py"))["release_forwarding"](ROOT, system, logs)
    grouped = runpy.run_path(str(ROOT / "hol/groupcheck.py"))["release_grouped"](ROOT, system, logs)
    views = runpy.run_path(str(ROOT / "hol/viewcheck.py"))["release_views"](ROOT, system, logs)
    fieldviews = runpy.run_path(str(ROOT / "hol/fieldviewcheck.py"))["release_fieldviews"](ROOT, system, logs)
    outcomes = runpy.run_path(str(ROOT / "hol/outcomecheck.py"))["release_outcomes"](ROOT, system, logs)
    scoped = runpy.run_path(str(ROOT / "hol/scopedcheck.py"))["release_scoped"](ROOT, system, logs)
    dispatch = runpy.run_path(str(ROOT / "hol/dispatchcheck.py"))["release_dispatch"](ROOT, system, logs)
    heap = runpy.run_path(str(ROOT / "hol/heapcheck.py"))["release_heap"](ROOT, system, logs)
    gvec = runpy.run_path(str(ROOT / "hol/gveccheck.py"))["release_gvec"](ROOT, system, logs)
    utext = runpy.run_path(str(ROOT / "hol/utextcheck.py"))["release_utext"](ROOT, system, logs)
    collections = runpy.run_path(str(ROOT / "hol/collectionscheck.py"))["release_collections"](ROOT, system, logs)
    propagate = runpy.run_path(str(ROOT / "hol/propagatecheck.py"))["release_propagate"](ROOT, system, logs)
    tableview = runpy.run_path(str(ROOT / "hol/tableviewcheck.py"))["release_tableview"](ROOT, system, logs)
    wordvalues = runpy.run_path(str(ROOT / "hol/wordvaluescheck.py"))["release_wordvalues"](ROOT, system, logs)
    placement = runpy.run_path(str(ROOT / "hol/placementcheck.py"))["release_placement"](ROOT, system, logs)
    cursors = runpy.run_path(str(ROOT / "hol/cursorscheck.py"))["release_cursors"](ROOT, system, logs)
    guards = runpy.run_path(str(ROOT / "hol/guardscheck.py"))["release_guards"](ROOT, system, logs)
    extents = runpy.run_path(str(ROOT / "hol/extentscheck.py"))["release_extents"](ROOT, system, logs)
    ownedslots = runpy.run_path(str(ROOT / "hol/ownedslotscheck.py"))["release_ownedslots"](ROOT, system, logs)
    scalar_results = runpy.run_path(str(ROOT / "hol/resultscheck.py"))["release_results"](ROOT, system, logs)
    trycollect = runpy.run_path(str(ROOT / "hol/trycollectcheck.py"))["release_trycollect"](ROOT, system, logs)
    limitlib = runpy.run_path(str(ROOT / "hol/limitcheck.py"))["release_limitlib"](ROOT, system, logs)
    rangelib = runpy.run_path(str(ROOT / "hol/rangecheck.py"))["release_rangelib"](ROOT, system, logs)
    lendlib = runpy.run_path(str(ROOT / "hol/lendcheck.py"))["release_lendlib"](ROOT, system, logs)
    pairlib = runpy.run_path(str(ROOT / "hol/paircheck.py"))["release_pairlib"](ROOT, system, logs)
    stackgate = runpy.run_path(str(ROOT / "hol/stackgatecheck.py"))["release_stackgate"](ROOT, system, logs)
    stackargs = runpy.run_path(str(ROOT / "hol/stackargscheck.py"))["release_stackargs"](ROOT, system, logs)
    bloblib = runpy.run_path(str(ROOT / "hol/bloblibcheck.py"))["release_bloblib"](ROOT, system, logs)
    fifo = runpy.run_path(str(ROOT / "hol/fifocheck.py"))["release_fifo"](ROOT, system, logs)
    windowsafe = runpy.run_path(str(ROOT / "hol/windowsafecheck.py"))["release_windowsafe"](ROOT, system, logs)
    mapped = runpy.run_path(str(ROOT / "hol/mappedcheck.py"))["release_mapped"](ROOT, system, logs)
    scopemap = runpy.run_path(str(ROOT / "hol/scopecheck.py"))["release_scopemap"](ROOT, system, logs)
    queue = runpy.run_path(str(ROOT / "hol/queuecheck.py"))["release_queue"](ROOT, system, logs)
    equations = runpy.run_path(str(ROOT / "hol/equationcheck.py"))["release_equations"](ROOT, system, logs)
    transfers = runpy.run_path(str(ROOT / "hol/transfercheck.py"))["release_transfers"](ROOT, system, logs)
    decisions = runpy.run_path(str(ROOT / "hol/decisioncheck.py"))["release_decisions"](ROOT, system, logs)
    samples = runpy.run_path(str(ROOT / "hol/samplecheck.py"))["release_samples"](ROOT, system, logs)
    slots = runpy.run_path(str(ROOT / "hol/slotcheck.py"))["release_slots"](ROOT, system, logs)
    return_facts = runpy.run_path(str(ROOT / "hol/returncheck.py"))["release_returns"](ROOT, system, logs)
    scans = runpy.run_path(str(ROOT / "hol/lanecheck.py"))["release_lanes"](ROOT, system, logs)
    variants = runpy.run_path(str(ROOT / "hol/variantcheck.py"))["release_variants"](ROOT, system, logs)
    command_checks = runpy.run_path(str(ROOT / "hol/commandcheck.py"), init_globals={"require": require})
    utilities = command_checks["release_utilities"](system, logs, ROOT, tools)
    endpoints = command_checks["release_endpoints"](system, logs, ROOT, tools)
    readers = system["readers"]
    stream_results(system)
    require(all(f"copyio-{size}" in cases for size in (0, 1, 2, 255, 256, 4095, 4096))
            and all(f"catio-{size}" in cases for size in (0, 1, 4095, 4096, 4097, 262144, 300001))
            and all(f"pump-{size}" in cases for size in (0, 1, 4095, 4096, 4097, 262144, 300001, "open", "fault", "output"))
            and all(f"errio-{size}" in cases for size in (0, 1, 4096, 4097, 300001, "open", "fault", "output"))
            and all(f"upio-{size}" in cases for size in (0, 1, 4095, 4096, 4097, 300001, "text"))
            and all(f"wcio-{size}" in cases for size in (0, 1, 9, 10, 4095, 4096, 4097, 300001))
            and all(f"linecount-{size}" in cases for size in (0, 1, 2, 4095, 4096, 4097, 8192, 300001))
            and all(f"head-{size}" in cases for size in (0, 1, 2, 4095, 4096, 4097, 8192, 300001, "step-1", "step-4096", "text", "ten", "eleven"))
            and readers["executions"] == sum(name.startswith(("readframe-", "readstats-", "readpair-", "readtally-", "copyio-", "catio-", "upio-", "wcio-", "linecount-", "head-", "pump-", "errio-")) for name in cases) >= 705
            and all(f"readtally-{mode}-{n}" in cases for mode in ("eof", "open") for n in range(256))
            and all(tag + "-" + kind in cases for tag in ("readframe", "readstats", "readpair", "readtally")
                    for kind in ("eof", "short", "partial", "wait", "fault", "output"))
            and {"moved", "closed", "twice", "copy", "alias", "branch", "buffer", "eof", "shadow", "signature",
                 "attempts", "bytes", "counter", "loop_close", "discard_output"}
            <= set(readers["rejected"])
            and {"missing", "unrelated", "header", "start", "body", "target", "model", "contract", "program_traces",
                 "stream-v1", "stream-command"}
            <= set(readers["delivery"]) and readers["translations"] >= 1540
            and set(readers["observations"]) == {"order", "count", "events", "size", "direction"}
            and readers["independent"].endswith("unchecked: 0") and " by check.py" in readers["independent"]
            and readers["edits"]["original"] != readers["edits"]["changed"]
            and readers["edits"]["original"]["linux-arm64-stream"] == readers["frame"]["elf_sha256"]
            and readers["edits"]["stats"]["linux-arm64-stream"] == readers["stats"]["elf_sha256"]
            and readers["edits"]["replay"].endswith("unchecked: 0"), "Linux stream proof, delivery or execution incomplete")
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
            and "upcase-batch" in cases, "Linux rebuild or receipt comparison incomplete")
    exports = sum(r["exports"] for r in reports)
    linked = sum(r["linked"] for r in reports)
    require(exports >= 231 and linked >= 182 and system["storage"]["protocol_export"] == "journal_get"
            and system["actors"]["protocol_export"] == "mail_seal", "missing linked operation proofs")
    return dict(phases=phases, linux_executions=len(cases), linux_receivers=len(reports),
                linux_builds=builds, verified_services=len(services), verified_program_apps=len(programs),
                roundtrip_bytes=modules["bytes_per_stream"], file_executions=file["executions"], file_proofs=disk["proofs"],
                file_inferences=disk["inference_steps"], file_byte_cuts=file["byte_cuts"],
                calls=calls, regions=regions, atomics=atomics, codegen=codegen, integer=integer, loop=loops_checked, compose=composed, packed=packed_reads,
                stores=packed_writes, ranges=ranges, bulk=bulk, resize=resized, vector=vector, sequence=sequence, reserve=reserve, batch=batch, within=within, homes=homes, handoff=handoff, fields=fields, arenas=arenas, vectors=vectors, units=units, partitions=partitions, windows=windows, nested=nested, variants=variants, lean=lean, guidance=guidance, spans=spans, mutable=mutable, lanes=scans, returns=return_facts, slots=slots, remap=remap, narrow=narrow, samples=samples, decisions=decisions, forwarding=forwarding, transfers=transfers, grouped=grouped, equations=equations, views=views, fieldviews=fieldviews, outcomes=outcomes, scoped=scoped, dispatch=dispatch, heap=heap, gvec=gvec, utext=utext, collections=collections, propagate=propagate, tableview=tableview, wordvalues=wordvalues, placement=placement, cursors=cursors, guards=guards, extents=extents, ownedslots=ownedslots, results=scalar_results, trycollect=trycollect, limitlib=limitlib, stackgate=stackgate, pairlib=pairlib, lendlib=lendlib, rangelib=rangelib, stackargs=stackargs, bloblib=bloblib, windowsafe=windowsafe, fifo=fifo, mapped=mapped, queue=queue, scopemap=scopemap,
                command_executions=utilities, endpoint_executions=endpoints,
                stream_executions=readers["executions"], rejected_stream_translations=readers["translations"],
                exports=exports, linked=linked, rejection_checks=sum("rejection" in r for r in system["commands"]),
                recovery_cuts=system["storage"]["interruption_points"],
                schedules_per_host=system["actors"]["exhaustive_schedules_per_host"])


STEP_TOOLS = {"hol/toolbench.py": ("toolbench",)}


def shared_source(listing):
    rows = (line.split("  ", 1) for line in listing.splitlines())
    return "".join(f"{'-' if name in STEP_TOOLS else digest}  {name}\n" for digest, name in rows)


def step_tools(listing, name):
    rows = (line.rstrip("\n").split("  ", 1) for line in listing.splitlines())
    return sorted((path, digest) for digest, path in rows if name in STEP_TOOLS.get(path, ()))


def ledger_key(parts):
    return hashlib.sha256(json.dumps(parts, sort_keys=True, default=str).encode()).hexdigest()


def artifact_key(root):
    rows = []
    for path in (root, *sorted(root.rglob("*"))):
        require(not path.is_symlink() and (path.is_file() or path.is_dir()), f"invalid release artifact at {path}")
        rows.append((str(path.relative_to(root)), path.stat().st_mode, sha(path) if path.is_file() else None))
    return ledger_key(rows)


def stage_reports(out, work, name):
    if name == "proofs":
        return (work / "build/cpu.thy",)
    if name == "milestones":
        return tuple(out / (part + ".json") for part in ("producers", "trial", "revisions", "batch"))
    if name == "systems":
        return (out / "systems.json",)
    if name.startswith("access-"):
        return (out / name,)
    if name == "runreport":
        return (out / "runtime",)
    if name in ("runbench", "runcontrol"):
        return (work / "build" / name,)
    if name in ("modulebench", "snapshotbench", "toolbench") or name.startswith("confirm-"):
        return (work / "build" / name / "result.json",)
    return ()


def move_reports(step, out, work, name, new):
    old_paths = stage_reports(out, work, name)
    new_paths = stage_reports(out, work, new)
    for old, path in zip(old_paths, new_paths, strict=True):
        digest = step["artifacts"].pop(str(old))
        require(artifact_key(path) == digest, f"the report for {name} changed while moving it")
        step["artifacts"][str(path)] = digest


def snapshot_validator(work, files, name):
    path = work / "hol" / name
    require(path.resolve() == path and path.is_file() and
            f"{sha(path)}  hol/{name}" in files.splitlines(), f"changed snapshot validator {name}")
    return runpy.run_path(str(path))


def entries(*roots):
    return {str(root): sorted(x.name for x in root.iterdir()) if root.is_dir() else [] for root in roots}


def discard(path):
    if path.is_dir() and not path.is_symlink():
        shutil.rmtree(path)
    else:
        path.unlink()


def free_gb(path):
    return round(shutil.disk_usage(path).free / 1e9, 2)


def sizes(root):
    if not root.is_dir():
        return {}
    rows = {}
    for item in root.iterdir():
        r = subprocess.run(["du", "-sk", item], capture_output=True, text=True)
        if r.returncode == 0:
            rows[item.name] = int(r.stdout.split()[0]) // 1024
    return dict(sorted(rows.items(), key=lambda kv: -kv[1])[:12])


def run_suites(workers, run, commands):
    if workers == 1:
        return [run(*command) for command in commands]
    with ThreadPoolExecutor(max_workers=workers) as pool:
        pending = [pool.submit(run, *command) for command in commands]
        return [task.result() for task in pending]


def confirm_feature(checks, data, repeat):
    evaluate = checks["evaluate"]
    first = evaluate(data)
    if not first["timing_only"] or len(data["trials"]) != 1 or not repeat:
        return data, first
    label = data["label"]
    extra = repeat(label, data["jobs"])
    require(extra.get("strict") is True and extra.get("quick") is False and extra.get("passed") is True
            and "control" not in extra and len(extra.get("trials", ())) == 2
            and all(k in data and extra.get(k) == data[k] for k in ("schema", "label", "jobs", "tools", "replay_tools")),
            "incompatible feature confirmation " + label)
    for row in extra["trials"]:
        check = evaluate(dict(extra, trials=[row]))
        require(check["passed"] or check["timing_only"],
                f"{label} confirmation failed " + ", ".join(check["failures"]))
    measured = dict(data, trials=data["trials"] + extra["trials"],
                    confirmation=dict(first=first["failures"], additional=2))
    return measured, evaluate(measured)


def check_features(work, out, features, tools, replay_tools, *, confirm=None):
    checks = runpy.run_path(str(work / "hol/loopbudget.py"))
    series = {}
    budget_path = work / "hol/features.json"
    config = json.loads(budget_path.read_bytes())
    require(features.keys() == config["features"].keys(), "incomplete feature measurements")
    pending, failures = [], []
    for label, data in features.items():
        require(data["label"] == label and data["tools"] == tools and data["replay_tools"] == replay_tools,
                f"unexpected feature or tools in {label}")
        name = "feature-" + label
        actual = out / f"{name}.json"
        actual.write_text(json.dumps(data, indent=2, allow_nan=False) + "\n")
        series[name] = name
        initial = checks["evaluate"](data)
        if initial["passed"]:
            continue
        if initial["timing_only"] and len(data["trials"]) == 1 and confirm:
            pending.append((label, data, actual))
        else:
            failures.append(f"{label} performance regression " + ", ".join(initial["failures"]))
    require(not failures, "\n".join(failures))
    for label, data, actual in pending:
        measured, verdict = confirm_feature(checks, data, confirm)
        actual.write_text(json.dumps(measured, indent=2, allow_nan=False) + "\n")
        require(verdict["passed"], f"{label} performance regression " + ", ".join(verdict["failures"]))
    return series


def performance(work, out, scale, features):
    compare = runpy.run_path(str(work / "hol/loopbudget.py"))["compare_files"]
    series = {"devloop": "loop-final", **features}
    budget_path = work / "hol/features.json"
    if scale:
        series.update(scale="scale", toolbench="tools-m84")
    reports = {name: compare(work / "experiments/devloop" / f"{ref}.json", out / f"{name}.json")
               for name, ref in series.items()}
    path = out / "performance.json"
    path.write_text(json.dumps(reports, indent=2, allow_nan=False) + "\n")
    return dict(sha256=sha(path), feature_budget=sha(budget_path),
                stages={key: len(rep["stages"]) for key, rep in reports.items()})


def native_performance(run, work, out, restored, tools, replay, wait_idle=0, *, reported=False):
    pause = ("--wait-idle", str(wait_idle)) if wait_idle else ()
    driver = restored / "share/pel/hol"
    binaries = restored / "bin"
    limits = work / "hol/runbench.json"
    stage = work / "build/runbench"
    controls = work / "build/runcontrol"
    saved = out / "runtime"
    helpers = ("runbench.py", "runcontrol.py", "runbudget.py", "runreport.py", "runreport.html", "runpair.py",
               "measure.py", "loopbudget.py", "benchwork.py", "runbench.json")
    require(all(sha(work / "hol" / name) == sha(driver / name) for name in helpers),
            "installed native benchmark differs from the snapshot")

    def preserve(src, dest):
        dest.mkdir(exist_ok=True)
        for path in (src / "result.json", src / "samples.jsonl", *src.glob("*.asm")):
            if path.is_file():
                shutil.copyfile(path, dest / path.name)

    try:
        run("runbench", sys.executable, "-I", "-B", driver / "runbench.py", stage, "--bin", binaries, "--budget", "--compact", *pause)
        data = json.loads((stage / "result.json").read_bytes())
        assess = runpy.run_path(str(work / "hol/runbudget.py"))
        assess["check_live"](data, stage, binaries)
        require("scratch" in data, "runtime build caches were not isolated")
        verdict = assess["evaluate"](data, json.loads(limits.read_bytes()))
        require(data["passed"] is True and verdict["passed"] and data["budget"] == dict(verdict, sha256=sha(limits))
                and {k: data["host"]["tools"][k] for k in tools} == tools and data["host"]["checkers"] == replay
                and len(data["summary"]["jobs"]) >= 38 and len(data["images"]["pel"]["functions"]) >= 12,
                "incomplete runtime, cost or proof measurements")
        run("runcontrol", sys.executable, "-I", "-B", driver / "runcontrol.py", stage, controls, *pause)
    except BaseException as exc:
        if not reported and not (isinstance(exc, SystemExit) and exc.code == 75):
            preserve(stage, saved)
            if controls.is_dir():
                preserve(controls, saved / "controls")
        raise
    if not reported:
        preserve(stage, saved)
        preserve(controls, saved / "controls")
        for name in (*data["harness"], "c", "rust"):
            shutil.copyfile(stage / (name + ".o"), saved / (name + ".o"))
        for name in data["images"]:
            shutil.copy(stage / ("bin-" + name), saved / ("bin-" + name))
        for name in data["receipts"]:
            shutil.copytree(stage / (name + ".kit"), saved / (name + ".kit"))
    require(sha(saved / "result.json") == sha(stage / "result.json") and
            sha(saved / "controls/result.json") == sha(controls / "result.json"), "native results changed")
    control = json.loads((saved / "controls/result.json").read_bytes())
    if wait_idle:
        require(all(r.get("idle", {}).get("limit") == wait_idle for r in (data, control)), "missing idle check")
    ratios = runpy.run_path(str(work / "hol/runcontrol.py"))["validate"](saved, saved / "controls", control)
    run("runreport", sys.executable, "-I", "-B", driver / "runreport.py", saved, saved / "index.html")
    return dict(evidence_sha256=sha(saved / "result.json"), budget=sha(limits), overall=verdict["overall"],
                scratch=data["scratch"],
                warnings=verdict["warnings"], controls=ratios, jobs=len(data["summary"]["jobs"]),
                idle_seconds=sum(r.get("idle", {}).get("paused", 0) for r in (data, control)),
                samples=sum(len(x["rows"]) for x in data["samples"]), builds=data["summary"]["builds"],
                replay=data["crosscheck"]["replay"], wrong_stack_refused=data["supplied"]["wrong_stack_refused"],
                wrong_body_refused=data["supplied"]["wrong_body_refused"],
                code_bytes={k: image["kernels_bytes"] for k, image in data["images"].items()})


ACCESS_SUITES = {"inline", "packed", "stores", "ranges", "bulk", "resize", "vector", "sequence", "reserve", "batch"}


def access_performance(run, work, out, restored, tools, replay, wait_idle):
    src = work / "benchmarks/access"
    installed = restored / "share/pel/benchmarks/access"
    inputs = lambda p: {f.name: sha(f) for f in p.iterdir() if f.is_file() and f.suffix in {".json", ".py", ".h", ".c", ".rs"}}
    require(inputs(src) == inputs(installed), "different installed access benchmark")
    checks = runpy.run_path(str(src / "budget.py"))
    results = {}
    for family in checks["report"]["suites"]():
        driver = "layouts.py" if "layouts" in checks["report"]["inputs"](family)[0] else "compare.py"

        def trial(name):
            destination = out / name
            run(name, sys.executable, "-I", "-B", installed / driver, destination, "--suite", family,
                "--bin", restored / "bin", "--wait-idle", str(wait_idle))
            data, verdict = checks["assess"](destination, src / ("budget-" + family + ".json"))
            require(data["host"]["checkers"] == replay
                    and all(data["host"]["tools"][k] == v for k, v in tools.items())
                    and data.get("idle", {}).get("limit", 0) == wait_idle, "incompatible access run")
            return destination, data, verdict

        name = "access-" + family
        noisy = out / (name + "-noisy")
        if not noisy.exists():
            destination, data, verdict = trial(name)
            if not verdict["passed"]:
                print(f"Time budget exceeded for {name}: {', '.join(verdict['failures'])}. Running two fresh trials.", flush=True)
                destination.rename(noisy)
                (out / (name + ".log")).rename(out / (name + "-noisy.log"))
                getattr(run, "retire", lambda *names: None)(name, name + "-noisy")
        if noisy.exists():
            for again in (name + "-confirm", name):
                destination, data, verdict = trial(again)
                require(verdict["passed"], again + " exceeded budget " + ", ".join(verdict["failures"]))
        results[family] = checks["release_summary"](destination, data, verdict)
    require(set(results) == ACCESS_SUITES, "missing access performance checks")
    return results


def timed_stage(name):
    return name in ("budget", "devloop", "modulebench", "snapshotbench", "toolbench", "scale", "editcheck") or name.startswith("confirm-")


def measured_step(name):
    return timed_stage(name) or name in ("runbench", "runcontrol") or name.startswith("access-")


def timing_window(name, limit, ledger, result, record):
    if limit is None or not measured_step(name):
        return
    done = sum(step["run"] == ledger["runs"] and measured_step(label)
               for label, step in ledger["steps"].items())
    if done < limit:
        return
    result.update(passed=False, paused_before=name)
    record()
    print(f"Paused before {name}. Continue with --resume and the same output and work directories.", flush=True)
    raise SystemExit(75)


def restore_load(work, name, step, wait_idle, result):
    if wait_idle and timed_stage(name):
        idle = step.get("idle")
        require(isinstance(idle, dict) and idle.get("limit") == wait_idle, f"missing load check for {name}")
        runpy.run_path(str(work / "hol/runbudget.py"))["check_pauses"](idle, [name])
        result.setdefault("development_idle", {})[name] = idle


def resume_files(out, work, ledger, files):
    roots = (out, work, work / "build")
    require(ledger["keep"] is not None, "the earlier run stopped before its first step ended; start a new release")
    require(set(ledger["keep"]) == set(map(str, roots)) and all(p.resolve() == p for p in roots),
            "the release directories changed")
    require(not (out / "SHA256SUMS").exists(), "this release has already finished")
    previous = (out / "source.sha256").read_text()
    require(shared_source(previous) == shared_source(files), "the source changed since the release started")
    if ledger["relocated"]:
        path = Path(ledger["relocated"])
        require(path.resolve().parent == work and path.name.startswith("pel-unpack-"), "the unpack directory changed")
    retry = []
    stale = set()
    for family in ACCESS_SUITES:
        retired = f"access-{family}-noisy"
        require((out / retired).is_dir() == (retired in ledger["steps"]), f"inconsistent trial record for {family}")
    if "runreport" not in ledger["steps"]:
        stale.add(out / "runtime")
    for name, step in ledger["steps"].items():
        log = out / (name + ".log")
        require(log.is_file() and sha(log) == step["log"], f"the log for {name} changed")
        for report in stage_reports(out, work, name):
            require(str(report) in step["artifacts"], f"missing report identity for {name}")
        for path, digest in step["artifacts"].items():
            require(artifact_key(Path(path)) == digest, f"an artifact for {name} changed at {path}")
        if step_tools(previous, name) != step_tools(files, name):
            retry.append(name)
            stale.update((log, out / (name + ".json"), work / "build" / name))
    saved = None
    for root, label in zip(roots, ("output", "work", "build"), strict=True):
        for item in sorted(root.iterdir()) if root.is_dir() else []:
            if item == work / "ledger.json" or item == saved:
                continue
            if item.name in ledger["keep"][str(root)] and item not in stale:
                continue
            if saved is None:
                saved = Path(tempfile.mkdtemp(prefix="stopped-", dir=work))
            folder = saved / label
            folder.mkdir(exist_ok=True)
            shutil.move(item, folder / item.name)
    if saved:
        print(f"Preserved unfinished files in {saved}", flush=True)
    require(snapshot(work) == files, "the source changed while restoring the release")
    for name in retry:
        del ledger["steps"][name]
    ledger["keep"] = entries(*roots)
    return retry


def check_space(work, steps, need_gb):
    if need_gb is None:
        need_gb = 4 if {"proofs", "milestones", "systems"}.issubset(steps) else 24
    require(need_gb >= 0, "requested disk space must be nonnegative")
    line = int(os.environ.get("PEL_DISK_GB", "15"))
    free = free_gb(work.parent)
    require(free >= line + need_gb,
            f"{free} GB of disk space is free. This release needs {need_gb} GB above the {line} GB stop line")
    return line


def release(out, work, kernel, serial, client_toolchain=None, scale=False, wait_idle=0, resume=False, need_gb=None,
            timing_steps=None):
    with tempfile.TemporaryDirectory(prefix="pel-scratch-") as scratch:
        check_release(out, work, kernel, Path(scratch).resolve(), serial, client_toolchain, scale, wait_idle, resume,
                      need_gb, timing_steps)


def check_release(out, work, kernel, scratch, serial, client_toolchain, scale, wait_idle, resume, need_gb,
                  timing_steps=None):
    book = work / "ledger.json"
    watched = (out, work, work / "build")
    require(resume == book.is_file(), "nothing to resume in the work directory" if resume else "the work directory already holds a release")
    ledger = json.loads(book.read_text()) if resume else dict(steps={}, keep=None, runs=0, relocated=None)
    stop_line = check_space(work, ledger["steps"], need_gb)
    work.mkdir(exist_ok=True)
    files = snapshot(None if resume else work)
    if not resume:
        out.mkdir(parents=True)
    env = {k: v for k, v in os.environ.items() if not k.startswith("PEL_")}
    env.update(PEL_LINUX_KERNEL=str(kernel), PEL_REQUIRE_LINUX="1", CARGO_TARGET_DIR=str(work / "target"), TMPDIR=str(scratch))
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
    result = dict(source_sha256=hashlib.sha256(files.encode()).hexdigest(), kernel_sha256=sha(kernel),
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
    base = ledger_key(dict(source=hashlib.sha256(shared_source(files).encode()).hexdigest(), kernel=result["kernel_sha256"], host=result["host"],
                           toolchains=versions, serial=serial, scale=scale, wait_idle=wait_idle, client=client_toolchain,
                           parallel=parallel, workers=workers, out=out, work=work))
    require(ledger.setdefault("base", base) == base, "the tools, the host or the options changed since the release started")
    if resume:
        result["retried"] = resume_files(out, work, ledger, files)
    (out / "source.sha256").write_text(files)
    ledger["runs"] += 1
    result["runs"] = ledger["runs"]
    result["reused"] = []
    for name, step in ledger["steps"].items():
        if name.startswith("access-") and name.endswith("-noisy"):
            stages[name] = step["seconds"]
            result["reused"].append(name)
    result["disk"] = dict(stop_line_gb=stop_line, start_free_gb=free_gb(work), lowest_free_gb=free_gb(work), after={})
    active = [0]

    def record():
        result["wall_seconds"] = round(time.monotonic() - clock, 2)
        partial = out / "result.tmp"
        partial.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
        partial.replace(out / "result.json")

    def keep():
        tmp = work / "ledger.tmp"
        tmp.write_text(json.dumps(ledger, indent=1, sort_keys=True) + "\n")
        tmp.replace(book)

    def watch():
        while True:
            time.sleep(20)
            with lock:
                result["disk"]["lowest_free_gb"] = min(result["disk"]["lowest_free_gb"], free_gb(work))

    threading.Thread(target=watch, daemon=True).start()

    def run(name, *command, artifacts=()):
        artifacts = (*artifacts, *stage_reports(out, work, name))
        key = ledger_key(dict(base=base, name=name, command=command, tools=step_tools(files, name)))
        path = out / (name + ".log")
        with lock:
            done = ledger["steps"].get(name)
        if done and done["key"] == key and path.is_file() and sha(path) == done["log"]:
            with lock:
                restore_load(work, name, done, wait_idle, result)
                stages[name] = done["seconds"]
                result["reused"].append(name)
                record()
            print(f"Reused {name} from run {done['run']} ({done['seconds']} seconds)", flush=True)
            return path.read_text(errors="replace")
        require(name not in ledger["steps"], f"{name} ran before with other inputs; start a new release")
        timing_window(name, timing_steps, ledger, result, record)
        if path.exists():
            path.unlink()
        with lock:
            active[0] += 1
        try:
            text = fresh(name, path, command)
            checked = {str(item): artifact_key(item) for item in artifacts}
        except BaseException:
            with lock:
                active[0] -= 1
                result["disk"]["at_failure"] = dict(step=name, free_gb=free_gb(work), build_mb=sizes(work / "build"),
                                                    scratch_mb=sizes(scratch))
                record()
            raise
        with lock:
            active[0] -= 1
            ledger["steps"][name] = dict(key=key, seconds=stages[name], log=sha(path), run=ledger["runs"], artifacts=checked)
            if wait_idle and timed_stage(name):
                ledger["steps"][name]["idle"] = result["development_idle"][name]
            result["disk"]["after"][name] = free_gb(work)
            if active[0] == 0 and "at_failure" not in result["disk"]:
                ledger["keep"] = entries(*watched)
                for item in list(scratch.iterdir()):
                    discard(item)
                keep()
            record()
        return text

    def retire(name, new):
        with lock:
            move_reports(ledger["steps"][name], out, work, name, new)
            ledger["steps"][new] = ledger["steps"].pop(name)
            stages[new] = stages.pop(name)
            if active[0] == 0:
                ledger["keep"] = entries(*watched)
            keep()
            record()

    run.retire = retire

    def fresh(name, path, command):
        if wait_idle and timed_stage(name):
            idle = runpy.run_path(str(work / "hol/runbench.py"))["Idle"](wait_idle)
            try:
                idle.before(name)
            finally:
                with lock:
                    result.setdefault("development_idle", {})[name] = idle.record({})["idle"]
                    record()
        print(f"Starting {name}", flush=True)
        start = time.monotonic()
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

    if resume:
        keep()
    record()
    rust = run("rust", "cargo", "test", "--release", "--workspace", "--locked")
    result["rust_tests"] = sum(map(int, re.findall(r"test result: ok\. (\d+) passed", rust)))
    require(result["rust_tests"] > 0, "no Rust tests ran")
    binaries = ("pel", "pel-cpu", "pel-prover", "pel-check", "pel-verify", "linux-arm64/pel-verify")
    run("tools", "sh", "hol/tools.sh", artifacts=[work / "target/release" / name for name in binaries])
    env.update(PEL_NOBUILD="1", PEL_GA_RESULTS=str(out))
    run("install", "sh", "hol/install.sh", tools, artifacts=[tools])
    run("manifest", "sh", "-ec", 'cd "$1" && shasum -a 256 -c SHA256SUMS', "check", tools)
    archive = out / "pel-tools-macos-arm64.tar.gz"
    if not archive.exists():
        archive_tools(tools, archive)
    if ledger["relocated"] is None or not Path(ledger["relocated"]).is_dir():
        require("unpack" not in ledger["steps"], "the unpacked tools are gone; start a new release")
        ledger["relocated"] = tempfile.mkdtemp(prefix="pel-unpack-", dir=work)
    relocated = Path(ledger["relocated"])
    restored = relocated / "pel-tools"
    run("unpack", "tar", "-xzf", archive, "-C", relocated, artifacts=[archive, restored])
    run("relocated", "sh", "-ec", 'cd "$1" && shasum -a 256 -c SHA256SUMS && bin/pel --version', "check", restored)
    require((restored / "SHA256SUMS").read_bytes() == (tools / "SHA256SUMS").read_bytes(),
            "archive manifest differs")
    linux = out / "pel-tools-linux-arm64"
    run("linux-install", "sh", "hol/install.sh", "--linux-arm64", linux, artifacts=[linux])
    require(sha(linux / "bin/pel-verify") == sha(tools / "share/pel/linux-arm64/pel-verify"),
            "Linux verifier differs across installations")
    linux_archive = out / "pel-tools-linux-arm64.tar.gz"
    if not linux_archive.exists():
        archive_tools(linux, linux_archive)
    native = relocated / linux.name
    run("linux-unpack", "tar", "-xzf", linux_archive, "-C", relocated, artifacts=[linux_archive, native])
    run("linux-manifest", "sh", "-ec", 'cd "$1" && shasum -a 256 -c SHA256SUMS', "check", native)
    require((native / "SHA256SUMS").read_bytes() == (linux / "SHA256SUMS").read_bytes(),
            "Linux archive manifest differs")
    proof, ga, logs = run_suites(workers, run, [
        ("proofs", "sh", "hol/verify.sh", "--separate-budget"),
        ("milestones", sys.executable, "-I", "-B", "hol/ga.py", "all"),
        ("systems", sys.executable, "-I", "-B", restored / "share/pel/hol/systems.py",
         "--bin", restored / "bin", "--workers", "2" if parallel else "1", "--receiver",
         "--producer", native, *client_options, "--cache", work / "build/systems-cache", "--report", out / "systems.json"),
    ])
    tools_used = {name: sha(restored / "bin" / name) for name in ("pel", "pel-prover", "pel-check", "pel-verify")}
    replay_used = {name: sha(restored / "share/pel/hol" / name) for name in ("check.py", "checkall.py", "guard.py")}

    system = json.loads((out / "systems.json").read_text())

    pause = ("--wait-idle", str(wait_idle)) if wait_idle else ()

    def confirm(label, jobs):
        print(f"Time budget exceeded for {label}. Running two fresh trials.", flush=True)
        name = "confirm-" + label
        trial = work / "build" / name
        run(name, sys.executable, "-I", "-B", restored / "share/pel/hol/devloop.py", trial,
            "--bin", restored / "bin", "--feature", label, "--jobs", str(jobs), "--repeat", "2", "--compact", *pause)
        raw = trial / "result.json"
        shutil.copyfile(raw, out / (name + ".json"))
        result.setdefault("feature_confirmations", {})[label] = dict(sha256=sha(raw), additional=2)
        return json.loads(raw.read_bytes())

    series = check_features(work, out, system["features"], tools_used, replay_used, confirm=confirm)
    validate_systems = snapshot_validator(work, files, "release.py")["systems_result"]
    result["systems"] = validate_systems(system, logs, tools_used)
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
    snapshot_validator(work, files, "receiver.py")["audit"](
        batch, json.loads((out / "trial.json").read_text()), json.loads((out / "revisions.json").read_text()))
    record()
    budget = run("budget", sys.executable, "-I", "-B", "hol/budget.py")
    require("budget: within hol/budget.json" in budget, "missing measured build and edit costs")
    loop_dir = work / "build/devloop"
    cache_dir = work / "build/cachecheck"

    check_output = runpy.run_path(str(work / "hol/benchwork.py"))["check_output"]

    def measured(name, path, *options):
        driver = work / "hol" if name == "scale" else restored / "share/pel/hol"
        expected = tools_used.copy()
        if name == "scale":
            del expected["pel-verify"]
        try:
            controls = pause if timed_stage(name) else ()
            run(name, sys.executable, "-I", "-B", driver / f"{name}.py", path, "--bin", restored / "bin", *options,
                *controls, artifacts=[path / "result.json"])
        finally:
            if (path / "result.json").is_file():
                shutil.copyfile(path / "result.json", out / f"{name}.json")
        data = json.loads((out / f"{name}.json").read_text())
        require(data["passed"] and data["tools"] == expected, f"{name} did not test the installed tools")
        check_output(name, path, data, wait_idle if timed_stage(name) else 0)
        return data

    loop = measured("devloop", loop_dir, "--repeat", "3", "--budget", "--compact")
    require(loop["replay_tools"] == replay_used and loop["strict"] and not loop["quick"]
            and loop["budget"]["passed"] and loop["budget"]["sha256"] == sha(work / "hol/devloop.json")
            and len(loop["trials"]) == 3 and all(t["verify"]["steps"] > 0 for t in loop["trials"]),
            "development loop regression check is incomplete")
    result["devloop"] = dict(trials=len(loop["trials"]), budget=loop["budget"]["sha256"], median=loop["median"])
    modules = work / "benchmarks/modules"
    module_dir = work / "build/modulebench"
    try:
        run("modulebench", sys.executable, "-I", "-B", modules / "compare.py", module_dir,
            "--bin", restored / "bin", "--jobs", "4", "--rounds", "3", "--replay", "all")
    finally:
        if (module_dir / "result.json").is_file():
            shutil.copyfile(module_dir / "result.json", out / "modulebench.json")
    measurement = json.loads((out / "modulebench.json").read_bytes())
    require(measurement["tools"] == tools_used and measurement["replay_tools"] == replay_used,
            "module benchmark did not test the installed tools")
    result["modulebench"] = runpy.run_path(str(modules / "budget.py"))["assess"](measurement)
    record()
    editor = work / "benchmarks/editloop"
    snapshots = work / "build/snapshotbench"
    try:
        run("snapshotbench", sys.executable, "-I", "-B", editor / "defaults.py", snapshots,
            "--before", restored / "bin", "--after", restored / "bin", "--jobs", "4", *pause)
    finally:
        if (snapshots / "result.json").is_file():
            shutil.copyfile(snapshots / "result.json", out / "snapshotbench.json")
    evidence = json.loads((out / "snapshotbench.json").read_bytes())
    result["snapshotbench"] = runpy.run_path(str(editor / "budget.py"))["assess"](evidence, tools_used)
    record()
    checksums = measured("cachecheck", cache_dir, "--compact")
    require(checksums["replay_tools"] == replay_used and len(checksums["diagnostics"]) >= 6
            and set(checksums["proof_options"]) == {"PEL_COMPUTE", "PEL_COUNT", "PEL_ARITH_MEMO", "PEL_MEMO_MB"}
            and all(option[4:].lower() + "_changed" in checksums["rows"] for option in checksums["proof_options"])
            and len(checksums["instruction_proposals"]) >= 5 and checksums["rows"]["native"]["prover_processes"] == 0
            and len(checksums["generated"]) >= 7 and checksums["rows"]["repair_generated"]["prover_processes"] == 0
            and all(checksums["rows"][name]["proofs"]["hits"] == checksums["rows"][name]["auxiliary"]["hits"] == 0
                    and checksums["rows"][name]["labels_searched"] > 0 and checksums["rows"][name]["labels_replayed"] == 0
                    and checksums["rows"][name]["proof_sha256"] == checksums["rows"]["seed"]["proof_sha256"]
                    for name in ("fresh", "fresh_repeat"))
            and len(checksums["declarations"]) >= 9
            and {"compatible_declaration", "changed_definition"} <= set(checksums["declarations"])
            and checksums["rows"]["check_replacement"]["status"] == 0
            and checksums["rows"]["changed_definition"]["status"] == 1
            and checksums["relocated_groups"]["changed"] == ["program_pack0"] and checksums["relocated_groups"]["delta"] != 0
            and checksums["relocated_groups"]["stable"] and all(k not in checksums["rows"]["shift"]["proofs"]["searched"]
                    for k in checksums["relocated_groups"]["stable"])
            and checksums["image_reads"] == dict(changed=["chunk"], stable=["tail"], rejected=["wrong_join", "large_byte", "nested"])
            and all(checksums["rows"][label + "_" + mode]["status"] == int(label != "bound")
                    for label in ("bound", "foreign", "stale") for mode in ("go", "py"))
            and checksums["rows"]["unshift"]["prover_processes"] == 0
            and checksums["model_writers"] >= 2 and checksums["writers"] >= 2
            and checksums["bounded"]["bytes"] <= checksums["quota_mib"] * 1024 * 1024
            and checksums["trimmed"]["bytes"] <= checksums["quota_mib"] * 1024 * 1024 < checksums["unbounded"]["bytes"]
            and checksums["rows"]["lower_quota"]["prover_processes"] == 0
            and checksums["bounded"]["entries"] < checksums["unbounded"]["entries"]
            and set(checksums["reflection"]) == {"0", "3"} and checksums["supplied"]
            and all(checksums["rows"][key]["replay"].endswith("unchecked: 0") for key in
                    ("moved_replay", "split_replay", "shift_replay", "replay", "restored_replay", "reflect_replay")),
            "proof cache regression check is incomplete")
    result["cachecheck"] = {k: v for k, v in checksums.items() if k not in ("tools", "rows")}
    result["cachecheck"]["steps"] = len(checksums["rows"])
    result["runtime"] = native_performance(run, work, out, restored, tools_used, replay_used, wait_idle,
                                           reported="runreport" in ledger["steps"])
    record()
    if scale:
        result["access"] = access_performance(run, work, out, restored, tools_used, replay_used, wait_idle)
        record()
        edits = measured("editcheck", work / "build/editcheck", "--budget")
        verdict = runpy.run_path(str(work / "hol/editbudget.py"))["assess"](edits, json.loads((work / "hol/edit.json").read_bytes()))
        verdict["sha256"] = sha(work / "hol/edit.json")
        require(edits["replay_tools"] == replay_used and edits["budget"] == verdict and verdict["passed"]
                and not edits["keep_work"] and edits["scratch"]["retained_bytes"] < edits["scratch"]["distinct_bytes"],
                "edit feedback regression check is incomplete")
        result["editcheck"] = dict(budget=verdict["sha256"], checks=verdict["checks"], scratch=edits["scratch"])
        record()
        bench_dir = work / "build/toolbench"
        try:
            run("toolbench", sys.executable, "-I", "-B", "hol/toolbench.py", bench_dir,
                "--profile", "iterate", "--jobs", "4", "--budget", "--compact", *pause)
        finally:
            if (bench_dir / "result.json").is_file():
                shutil.copyfile(bench_dir / "result.json", out / "toolbench.json")
        rebuild = json.loads((out / "toolbench.json").read_text())
        check_output("toolbench", bench_dir, rebuild, wait_idle)
        require(rebuild["passed"] and rebuild["budget"]["passed"] and rebuild["budget"]["profile"] == "iterate"
                and rebuild["budget"]["sha256"] == sha(work / "hol/toolbench.json"),
                "toolchain regression check is incomplete")
        result["toolbench"] = dict(budget=rebuild["budget"]["sha256"], median=rebuild["median"]["iterate"],
                                   target_bytes=rebuild["budget"]["target_bytes"])
        large = measured("scale", work / "build/scale", "--jobs", "4", "--budget", "--compact")
        require(large["schema"] == "pel-scale-3" and large["strict"] and large["replay_tools"] == replay_used
                and large["functions"] >= 205
                and large["budget"]["passed"] and large["budget"]["sha256"] == sha(work / "hol/scale.json"),
                "scale regression check is incomplete")
        result["scale"] = {k: large[k] for k in ("functions", "seconds", "replay", "edit_replay", "changed_groups", "shift_replay", "shifted_groups", "images")}
        result["scale"]["budget"] = large["budget"]["sha256"]
    result["performance"] = performance(work, out, scale, series)
    run("demo", sys.executable, "-I", "-B", "hol/demo.py", tools, out / "demo")
    run("restored-manifest", "sh", "-ec", 'cd "$1" && shasum -a 256 -c SHA256SUMS', "check", restored)
    copy = relocated / "repacked.tar.gz"
    if copy.exists():
        copy.unlink()
    archive_tools(restored, copy)
    require(sha(copy) == sha(archive), "archive is not reproducible after relocation")
    result["archive_sha256"] = sha(archive)
    linux_copy = relocated / "linux-repacked.tar.gz"
    if linux_copy.exists():
        linux_copy.unlink()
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
    parser.add_argument("--work", type=Path, help="keep the working files here, so a stopped release can be resumed")
    parser.add_argument("--resume", action="store_true", help="continue a stopped release in the same output and work directories")
    parser.add_argument("--timing-steps", type=int, help="pause before exceeding this many new timed stages, exit 75 (requires --work)")
    parser.add_argument("--need-gb", type=int, help="free GB above the stop line (default 24, or 4 after all three suites pass)")
    parser.add_argument("--wait-idle", type=int, default=0, help="seconds to wait for lower CPU activity per native benchmark or timed development stage")
    args = parser.parse_args()
    if args.wait_idle < 0:
        parser.error("idle seconds must be nonnegative")
    if args.timing_steps is not None and (not args.work or args.timing_steps < 0):
        parser.error("--timing-steps needs --work and a nonnegative count")
    if args.resume:
        if not args.work or not args.work.is_dir() or not args.output.is_dir():
            parser.error("--resume needs the output and --work directories of the stopped release")
    elif args.output.exists() or args.output.is_symlink() or args.work and args.work.exists():
        parser.error("choose a new directory for the local release")
    if not args.kernel or not Path(args.kernel).is_file():
        parser.error("set PEL_LINUX_KERNEL to a local ARM64 Linux Image")
    if args.work:
        release(args.output.resolve(), args.work.resolve(), Path(args.kernel).resolve(), args.serial, args.client_toolchain,
                args.scale, args.wait_idle, args.resume, args.need_gb, args.timing_steps)
        return
    with tempfile.TemporaryDirectory(prefix="pel-release-") as tmp:
        release(args.output.resolve(), Path(tmp).resolve(), Path(args.kernel).resolve(), args.serial, args.client_toolchain,
                args.scale, args.wait_idle, need_gb=args.need_gb)


if __name__ == "__main__":
    main()
