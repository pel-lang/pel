import argparse
from collections import Counter
import hashlib
import json
import math
from pathlib import Path
import re
import runpy
from statistics import median, quantiles

HERE = Path(__file__).resolve().parent
suite = runpy.run_path(str(HERE.parent / "benchmarks/native/suite.py"))
check_replay = runpy.run_path(str(HERE / "loopbudget.py"))["check_replay"]
LANES = suite["LANES"]
COSTS = ("wall_s", "cpu_s", "peak_mib")


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def positive(x):
    return type(x) in (float, int) and math.isfinite(x) and x > 0


def digest(s):
    return isinstance(s, str) and re.fullmatch(r"[0-9a-f]{64}", s)


def check_idle(result, rounds, builds=0, replay=False):
    if "idle" not in result:
        return
    stages = [f"build-{i}" for i in range(builds)] + (["replay"] if replay else [])
    stages.extend(f"round-{i+1}" for i in range(rounds))
    check_pauses(result["idle"], stages)


def check_pauses(record, stages):
    groups = record["groups"]
    require(isinstance(groups, dict) and groups.keys() == set(stages), "missing idle groups")
    require(type(record["limit"]) is int and record["limit"] > 0 and type(record["paused"]) is int
            and 0 <= record["paused"] <= record["limit"], "wrong idle limit")
    paused = 0
    for name, readings in groups.items():
        require(isinstance(readings, list) and readings and all(type(x) in (int, float) and math.isfinite(x)
                for x in readings) and 0 <= readings[-1] <= 0.25 and all(x > 0.25 for x in readings[:-1]),
                "invalid CPU samples for " + name)
        paused += len(readings) - 1
    require(paused == record["paused"], "wrong idle pause count")


def check_config(r):
    require(r["schema"] == "pel-native-1", "unexpected runtime evidence")
    c = r["config"]
    short = c["quick"]
    require(type(short) is bool and c["rounds"] == (3 if short else suite["ROUNDS"])
            and c["seed"] == suite["SEED"] and c["target_ms"] == (4 if short else suite["CLOCK_MS"])
            and c["builds"] == (1 if short else suite["BUILDS"])
            and c["proof_jobs"] == c["library_jobs"] == 2, "invalid run parameters")
    check_idle(r, c["rounds"], 1 + c["builds"], not short)
    if "round_load" in r:
        loads = r["round_load"]
        require(len(loads) == c["rounds"] and all(len(row) == 3 and all(
            type(v) in (int, float) and math.isfinite(v) and v >= 0 for v in row) for row in loads),
                "missing or invalid round load")
    h = r["host"]
    require(h["system"] == "Darwin" and h["machine"] == "arm64" and h["cpu"]
            and tuple(h["cflags"]) == suite["CFLAGS"] and tuple(h["rustflags"]) == suite["RFLAGS"]
            and all(digest(v) for v in h["tools"].values())
            and {"pel", "pel-verify", "pel-prover", "pel-check", "clang", "rustc", "llvm-objdump"} <= h["tools"].keys(),
            "missing or different tool configuration")
    require(set(r["harness"]) == {"driver", "floor", "missing"} and all(digest(x) for x in r["harness"].values())
            and set(r["images"]) == set(r["builds"]) == set(LANES)
            and set(r["origins"]) == set(r["receipts"]) == {"pel", "hand"}
            and len({image["dispatcher_bytes"] for image in r["images"].values()}) == 1
            and all(image["dispatcher_bytes"] > 0 for image in r["images"].values())
            and len({image["functions"]["floor"]["sha256"] for image in r["images"].values()}) == 1,
            "incomplete runtime lanes or harness")
    require(r["contracts"].keys() == {"bench_" + k for k in suite["CASES"]} and all(digest(v) for v in r["contracts"].values()),
            "incomplete benchmark contracts")
    if not short:
        check_supplied(r)
        check_replay("benchmark functions", r["crosscheck"]["replay"], "all")
        check_build(r["crosscheck"]["cost"])
        traces = int(r["crosscheck"]["replay"].split()[1])
        require(traces >= sum(r["builds"][lane]["first"]["project_proofs"]["regenerated"] for lane in ("pel", "hand")),
                "missing project proofs in replay")


def check_image(r, lane):
    image = r["images"][lane]
    names = set(suite["names"](lane))
    code = image["functions"]
    require(set(code) == names | {"floor"} and digest(image["sha256"]) and digest(image["listing_sha256"])
            and image["file_bytes"] >= image["text_bytes"] >= image["kernels_bytes"] > 0
            and image["kernels_bytes"] == sum(code[n]["bytes"] for n in names)
            and image["checks"] == dict(kernels=len(names), scalars=65536, lengths=514),
            "missing function, size or boundary checks for " + lane)
    for name, stats in code.items():
        require(digest(stats["sha256"]) and 0 < stats["bytes"] == 4 * stats["instructions"]
                and type(stats["instructions"]) is int and all(type(v) is int and v > 0 for v in stats["opcodes"].values())
                and stats["instructions"] == sum(stats["opcodes"].values())
                and all(type(stats[k]) is int and 0 <= stats[k] <= stats["instructions"]
                        for k in ("branches", "calls", "loads", "stores", "stack_accesses", "fp_simd")),
                "inconsistent instructions for " + name)
    if lane not in ("hand", "pel"):
        return
    receipt = r["receipts"][lane]
    require(receipt["verified"] is True and receipt["format"] == "pel-library-1" and receipt["abi"] == "arm64-registers-1" and receipt["name"] == "bench"
            and receipt["policy_sha256"] == r["inputs"]["files"][lane + ".policy"]
            and receipt["linked"] == [dict(path="bin-" + lane, sha256=image["sha256"], platform="macos-arm64")]
            and set(receipt["exports"]) == set(receipt["body_sha256"]) == {"bench_" + k for k in names}
            and receipt["files_sha256"]["macos-arm64/libbench.a"] == r["builds"][lane]["first"]["object_sha256"]
            and (lane != "pel" or receipt["files_sha256"]["bench.h"] == r["inputs"]["files"]["bench.h"])
            and set(r["origins"][lane]) == names, "incomplete independent replay for " + lane)
    for name in names:
        sym = "bench_" + name
        claim = receipt["exports"][sym]
        origin = r["origins"][lane][name]
        require(claim["verified"] is True and claim["target"] == "pel-arm64-function-1"
                and {"pel_main_unique", "program_sized", "program_machine_code"} <= set(claim["checked_theorems"])
                and 0 < claim["proofs"] <= claim["inference_steps"] and 0 <= claim["shared_model_proofs"] < claim["proofs"]
                and digest(claim["policy_sha256"]) and origin["given"] == (["main"] if lane == "hand" else [])
                and origin["proof_bytes"] > 0 and not code[name]["external"]
                and origin["bytes"] == code[name]["bytes"]
                and origin["code"] == code[name]["sha256"] == claim["function_sha256"] == receipt["body_sha256"][sym]
                and origin["stack"] == code[name]["stack_bound"] == claim["stack_bytes"] >= 0,
                "wrong machine code, proof origin or replay for " + lane + "/" + name)
        if lane == "hand":
            require(claim["policy_sha256"] == r["receipts"]["pel"]["exports"][sym]["policy_sha256"],
                    "different public policies for " + name)


def check_build(row):
    require(type(row["status"]) is int and row["status"] == 0 and all(positive(row[k]) for k in COSTS)
            and row["sample_interval_s"] == 0.02 and type(row["samples"]) is int and row["samples"] >= 0
            and min(row["group_rss_mib"], row["maxrss_mib"], row["user_s"], row["system_s"]) >= 0
            and abs(row["cpu_s"] - row["user_s"] - row["system_s"]) <= 0.000002
            and row["peak_mib"] == max(row["maxrss_mib"], row["group_rss_mib"]), "invalid build costs")


def build_summary(r, lane, *, proved=None):
    rows = r["builds"][lane]
    stages = {"first": [rows["first"]], "first_link": [rows["first_link"]], "clean": rows["clean"], "link": rows["link"]}
    if proved is None:
        proved = lane in ("pel", "hand")
    if proved:
        stages.update(unchanged=rows["unchanged"], replay=[rows["replay"]])
    result = {}
    for stage, items in stages.items():
        require(len(items) == (r["config"]["builds"] if stage in ("clean", "link", "unchanged") else 1),
                "incomplete build timings " + lane)
        for row in items:
            check_build(row)
            if stage in ("first", "clean", "unchanged"):
                require(digest(row["object_sha256"]) and row["object_sha256"] == rows["first"]["object_sha256"]
                        and row["object_bytes"] == rows["first"]["object_bytes"] > 0, "object changed " + lane)
                if proved:
                    if "staged_approvals" in row:
                        expected = dict.fromkeys(row["exports_s"], "retained" if stage == "unchanged" else "new")
                        require(row["staged_approvals"] == expected, "unexpected staged approval reuse " + lane)
                    counts = row["project_proofs"]
                    require(counts.keys() == {"regenerated", "reused"}
                            and all(type(k) is int and k >= 0 for k in counts.values())
                            and all(positive(t) for t in row["exports_s"].values())
                            and counts["regenerated"] + counts["reused"] == rows["first"]["project_proofs"]["regenerated"]
                            and counts["regenerated" if stage == "unchanged" else "reused"] == 0
                            and max(counts.values()) > 0 and row["exports_s"].keys() == r["receipts"][lane]["exports"].keys(),
                            "unexpected proof cache reuse " + lane)
        result[stage] = {k: median(item[k] for item in items) for k in COSTS}
    return result


def check_row(row, job, ms):
    name, size, pattern = job
    scalar = name in {"madd", "smax", "floor", "sum_six", "read32"}
    calls = 256 if scalar else 2 if name == "reverse" else 1
    logical = size * calls
    if name == "read32":
        logical = 240 * 4
    if name in ("find_byte", "common_prefix"):
        logical = {"first": 1, "middle": size // 2 + 1}.get(pattern, size)
    buffers = 0 if not size else (size + 128 + (pattern == "unaligned")) * (
        2 if name in ("copy", "upper", "common_prefix") else 1)
    require(all(type(row[k]) is int and row[k] > 0 for k in ("cpu_ns", "wall_ns", "groups", "calls", "rss_start", "rss_ready", "rss_peak"))
            and all(type(row[k]) is int for k in ("logical_bytes", "buffer_bytes"))
            and row["cpu_ns"] < row["wall_ns"] * 1.1
            and row["wall_ns"] >= ms * 1000000 and row["rss_peak"] >= row["rss_ready"] >= row["rss_start"]
            and row["groups"] * calls == row["calls"] and row["logical_bytes"] == row["groups"] * logical
            and row["buffer_bytes"] == buffers and re.fullmatch("[a-f0-9]{16}", row["fingerprint"]),
            "invalid elapsed time, memory or work for " + name)


def summary(rows):
    wall = [v["wall_ns"] / v["calls"] for v in rows]
    cpu = [v["cpu_ns"] / v["calls"] for v in rows]
    ns = median(wall)
    quantile = quantiles(wall, n=10, method="inclusive")
    byte_count = rows[0]["logical_bytes"] / rows[0]["calls"]
    return dict(ns=ns, cpu_ns=median(cpu), p10_ns=quantile[0], p90_ns=quantile[-1],
                mad_ns=median(abs(v - ns) for v in wall), calls_per_s=1e9 / ns,
                gib_per_s=byte_count * 1e9 / ns / (1 << 30) if byte_count else None,
                rss_mib=median(v["rss_peak"] for v in rows) / (1 << 20),
                max_rss_mib=max(v["rss_peak"] for v in rows) / (1 << 20),
                buffer_bytes=rows[0]["buffer_bytes"], logical_bytes=byte_count,
                groups=sum(v["groups"] for v in rows), samples=len(rows))


def summarize(r):
    check_config(r)
    builds = {}
    for lane in LANES:
        check_image(r, lane)
        builds[lane] = build_summary(r, lane)
    config = r["config"]
    order = list(suite["schedule"](config["rounds"], config["quick"]))
    require(len(r["samples"]) == len(order), "incomplete runtime trials")
    sets = {}
    for item, (index, job, seed, lanes) in zip(r["samples"], order):
        key = suite["identifier"](job)
        require(item["job"] == key and item["seed"] == seed and item["index"] == index
                and item["order"] == lanes and item["rows"].keys() == set(lanes), "invalid trial order " + key)
        cells = sets.setdefault(key, {})
        for lane, row in item["rows"].items():
            check_row(row, job, config["target_ms"])
            cells.setdefault(lane, []).append(row)
        require(len({v["fingerprint"] for v in item["rows"].values()}) == 1, "different results for " + key)
    jobs = {}
    for key, cells in sets.items():
        rows = {}
        for lane, records in cells.items():
            stats = summary(records)
            for other in ("c", "rust", "pel"):
                stats["time_over_" + other] = median(
                    (a["wall_ns"] / a["calls"]) / (b["wall_ns"] / b["calls"])
                    for a, b in zip(records, cells[other]))
            rows[lane] = stats
        jobs[key] = rows
    return dict(builds=builds, jobs=dict(sorted(jobs.items())))


def signature(r):
    facts = dict(config=r["config"], inputs=r["inputs"], contracts=r["contracts"], harness=r["harness"],
                 native_tools={k: r["host"]["tools"][k] for k in ("clang", "rustc", "llvm-objdump")},
                 references={k: r["builds"][k]["first"]["object_sha256"] for k in ("c", "rust")},
                 assembly={k: r["images"][k]["listing_sha256"] for k in ("c", "rust", "hand")},
                 platform={k: r["host"][k] for k in ("cpu", "machine", "system", "cc", "rustc", "cflags", "rustflags", "sdk")},
                 results=[sample["rows"]["c"]["fingerprint"] for sample in r["samples"]])
    return hashlib.sha256(json.dumps(facts, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def normalized(cell):
    return math.sqrt(cell["time_over_c"] * cell["time_over_rust"])


def noise(jobs, limit):
    return [lane + "/" + key + "/noise" for key, rows in jobs.items()
            for lane, stats in rows.items() if stats["mad_ns"] / stats["ns"] > limit]


def capture(r):
    require(not r["config"]["quick"] and r["passed"] is True, "a complete comparison is required")
    computed = summarize(r)
    require(computed == r["summary"], "summary differs from raw measurements")
    warnings = noise(computed["jobs"], DEFAULT_LIMITS["noise"])
    require(not warnings, "unstable reference, repeat in a quiet environment: " + ", ".join(warnings))
    reference = {}
    for job, rows in computed["jobs"].items():
        reference[job] = {lane: dict(ns=c["ns"], cpu_ns=c["cpu_ns"], relative=normalized(c),
                                     rss_mib=c["max_rss_mib"]) for lane, c in rows.items()}
    sizes = {lane: {name: dict(bytes=stats["bytes"], stack=stats.get("stack_bound"))
                    for name, stats in image["functions"].items()} for lane, image in r["images"].items()}
    return dict(signature=signature(r), sizes=sizes, jobs=reference, builds=computed["builds"],
                crosscheck={k: r["crosscheck"]["cost"][k] for k in COSTS})


def geomean(values):
    return math.exp(sum(map(math.log, values)) / len(values))


def evaluate(r, config):
    require(config["schema"] == "pel-native-budget-1" and not r["config"]["quick"], "invalid benchmark budget")
    ref = config["reference"]
    require(signature(r) == ref["signature"], "benchmark inputs, host, reference tools or results differ")
    require(summarize(r) == r["summary"], "raw measurements differ from the benchmark summary")
    failures, ratios = [], {}
    limits = config["limits"]
    warnings = noise(r["summary"]["jobs"], limits["noise"])

    def check(note, kind, measured, original):
        require(positive(original), "missing reference for " + note)
        factor, slack = limits[kind]
        if measured > original * factor + slack:
            failures.append(note)

    def costs(key, row, previous):
        for k in COSTS:
            check(key + "/" + k, k, row[k], previous[k])

    costs("crosscheck", r["crosscheck"]["cost"], ref["crosscheck"])
    for lane, image in r["images"].items():
        base = ref["sizes"][lane]
        require(base.keys() == image["functions"].keys(), "function set changed " + lane)
        check(lane + "/total_bytes", "total_bytes", image["kernels_bytes"],
              sum(s["bytes"] for name, s in base.items() if name != "floor"))
        for name, actual in image["functions"].items():
            note = lane + "/" + name
            check(note + "/bytes", "bytes", actual["bytes"], base[name]["bytes"])
            if lane in ("pel", "hand") and name != "floor" and actual["stack_bound"] > base[name]["stack"]:
                failures.append(note + "/stack")
        for stage, actual in r["summary"]["builds"][lane].items():
            costs(lane + "/" + stage, actual, ref["builds"][lane][stage])
    require(ref["jobs"].keys() == r["summary"]["jobs"].keys(), "measurement coverage changed")
    for key, rows in r["summary"]["jobs"].items():
        require(ref["jobs"][key].keys() == rows.keys(), "missing comparison " + key)
        for lane, stats in rows.items():
            base = ref["jobs"][key][lane]
            note = lane + "/" + key
            check(note + "/rss", "rss_mib", stats["max_rss_mib"], base["rss_mib"])
            if lane not in ("pel", "hand") or key.startswith("floor/"):
                continue
            wall_ratio = stats["ns"] / base["ns"]
            relative = normalized(stats) / base["relative"]
            ratios.setdefault(lane, {}).setdefault(key.split("/")[0], []).append((wall_ratio, relative))
            for metric in ("ns", "cpu_ns"):
                check(note + "/" + metric, "time_ns", stats[metric], base[metric])
            factor, slack = limits["paired_ns"]
            if all(stats[k] > base[k] * factor + slack for k in ("ns", "cpu_ns")) and relative > limits["paired_ratio"]:
                failures.append(note + "/paired")
    overall = {}
    for lane, functions in ratios.items():
        ratios_by_function = [[geomean(list(column)) for column in zip(*rows)] for rows in functions.values()]
        wall, relative = (geomean(list(col)) for col in zip(*ratios_by_function))
        overall[lane] = dict(wall_ratio=wall, relative_ratio=relative)
        if wall > limits["suite_time"] or min(wall, relative) > limits["suite_paired"]:
            failures.append(lane + "/suite")
    return dict(passed=not failures, failures=failures, warnings=warnings, overall=overall)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def transfer(word):
    if word & 0x7c000000 == 0x14000000:
        op, shift, bits = ("bl" if word >> 31 else "b"), 0, 26
    elif word & 0xff000010 == 0x54000000:
        condition = "eq ne hs lo mi pl vs vc hi ls ge lt gt le al nv".split()[word & 15]
        op, shift, bits = "b." + condition, 5, 19
    elif word & 0x7e000000 in (0x34000000, 0x36000000):
        test = bool(word & 0x02000000)
        op = ("tb" if test else "cb") + ("nz" if word & 0x01000000 else "z")
        shift, bits = 5, 14 if test else 19
    elif word & 0xfffffc1f in (0xd61f0000, 0xd63f0000):
        return ("blr" if word & 0x00200000 else "br"), None
    else:
        return None, None
    encoded = word >> shift & ((1 << bits) - 1)
    signed = encoded - (1 << bits) if encoded >> (bits - 1) else encoded
    return op, signed * 4


def check_transfer(word, op, operands, offset, size, external, loops):
    name, step = transfer(word)
    branch = op in ("b", "br", "cbz", "cbnz", "tbz", "tbnz") or op.startswith("b.")
    call = op in ("bl", "blr")
    require(name == (op if branch or call else None), f"incorrect branch opcode at {offset}")
    if step is not None:
        target = offset + step
        label = operands.rsplit(",", 1)[-1].strip()
        if 0 <= target < size:
            require(label == f"+0x{target:x}", f"incorrect internal branch target at {offset}")
            if branch and target <= offset:
                loops.append([target, offset, 1 + (offset - target) // 4])
        else:
            require(re.fullmatch(r"[\w.$]+", label), f"missing external branch target at {offset}")
            external.add(label)
    return branch, call


def check_listing(path, image, prefix="bench_"):
    require(sha(path) == image["listing_sha256"], "different listing " + path.name)
    listings = {}
    for block in path.read_text().strip().split("\n\n"):
        header, *body = block.splitlines()
        key = "bench_" if header == "bench_floor:" else prefix
        match = re.fullmatch(re.escape(key) + r"(\w+):", header)
        require(match and match[1] not in listings, "duplicate or invalid assembly listing")
        name = match[1]
        code = bytearray()
        histogram = Counter()
        external, loops = set(), []
        vectors = stack = loads = stores = branches = calls = 0
        for line in body:
            entry = re.fullmatch(r"([0-9a-f]+)  ([0-9a-f]{8})  (\S+)(?:\s+.*)?", line)
            require(entry and int(entry[1], 16) == len(code), "missing instruction " + name)
            code.extend(int(entry[2], 16).to_bytes(4, "little"))
            opcode = entry[3]
            histogram[opcode] += 1
            operands = line[entry.end(3):]
            vectors += bool(re.search(r"(?:^|[\s{\[,])(?:v|q|d|s|h|b)[0-9]+\b", operands))
            stack += "[sp" in operands
            loads += opcode.startswith("ld")
            stores += opcode.startswith("st")
            branch, call = check_transfer(int(entry[2], 16), opcode, operands, len(code) - 4, 4 * len(body),
                                          external, loops)
            calls += call
            branches += branch
        f = image["functions"][name]
        require(hashlib.sha256(code).hexdigest() == f["sha256"] and len(code) == f["bytes"]
                and histogram == f["opcodes"] and f["instructions"] == len(body)
                and vectors == f["fp_simd"] and stack == f["stack_accesses"]
                and loads == f["loads"] and stores == f["stores"]
                and calls == f["calls"] and branches == f["branches"] and loops == f["back_edges"]
                and sorted(external) == f["external"], "incorrect instruction bytes or counts " + name)
        listings[name] = "\n".join(body)
    require(listings.keys() == image["functions"].keys(), "missing function in assembly listing")
    return listings


def check_sources(r):
    bench = runpy.run_path(str(HERE / "runbench.py"))
    require(r["inputs"] == bench["inputs"]() and r["contracts"] == bench["contracts"](), "source or contract drift")
    for lane in ("pel", "hand"):
        policy = json.loads((bench["NATIVE"] / (lane + ".policy")).read_bytes())
        for sym, spec in policy["exports"].items():
            claim = r["receipts"][lane]["exports"][sym]
            raw = (json.dumps(spec, indent=2) + "\n").encode()
            require(hashlib.sha256(raw).hexdigest() == claim["policy_sha256"]
                    and set(spec["theorem_sha256"]) == set(claim["checked_theorems"])
                    and spec["stack_bytes"] == claim["stack_bytes"], "wrong retained claim " + sym)


def check_supplied(r):
    check_build(r["supplied"]["cost"])
    check_build(r["supplied"]["replay"])
    require(r["supplied"]["wrong_stack_refused"] is True and r["supplied"]["wrong_body_refused"] is True
            and set(r["supplied"]["reports"]) == set(suite["HAND"]), "missing supplied code checks")
    for name, report in r["supplied"]["reports"].items():
        original = r["origins"]["hand"][name]
        require(report["given"] == original["given"] == ["main"] and report["code"] == original["code"]
                and report["stack"] == original["stack"] == 0 and report["bytes"] == original["bytes"],
                "supplied leaf changed under forced driver")


def check_scratch(stats, root):
    require(all(type(v) is int and v >= 0 for v in stats.values())
            and 0 < stats["distinct_files"] <= stats["files"]
            and 0 < stats["distinct_bytes"] <= stats["apparent_bytes"]
            and stats["retained_bytes"] < stats["distinct_bytes"] and stats["retained_files"] < stats["files"]
            and not any(root.glob("scratch-*.noindex")), "incomplete native cache cleanup")
    for key in ("pel-cache", "hand-cache", "pel", "hand", "supplied-driver", "supplied-driver.kit"):
        folder = root / key
        if folder.exists():
            require(folder.is_dir() and not folder.is_symlink()
                    and all(not file.is_symlink() and (file.is_dir() or file.suffix in {".log", ".tsv"})
                            for file in folder.rglob("*")), "retained native build files")


def check_live(r, root, tools):
    if "scratch" in r:
        check_scratch(r["scratch"], root)
    require("round_load" in r, "missing round load")
    check_sources(r)
    require(r["host"]["checkers"] == {key: sha(HERE / key) for key in ("check.py", "checkall.py", "guard.py")},
            "different independent replay tools")
    for name in ("pel", "pel-verify", "pel-prover", "pel-check"):
        require(r["host"]["tools"][name] == sha(tools / name), "unexpected installed tool " + name)
    for name, expected in r["harness"].items():
        require(sha(root / (name + ".o")) == expected, "driver object changed")
    for lane, image in r["images"].items():
        require(sha(root / ("bin-" + lane)) == image["sha256"], "linked image changed " + lane)
        check_listing(root / ("bin-" + lane + ".asm"), image)
        if lane in r["receipts"]:
            for file, expected in r["receipts"][lane]["files_sha256"].items():
                require(sha(root / (lane + ".kit") / file) == expected, "verified export changed " + lane)
        else:
            require(sha(root / (lane + ".o")) == r["builds"][lane]["first"]["object_sha256"],
                    "native object changed " + lane)
    with (root / "samples.jsonl").open() as stream:
        require([json.loads(line) for line in stream] == r["samples"], "independent timing log differs")
    if not r["config"]["quick"]:
        check_supplied(r)
        require((root / "logs/checkall.log").read_text().strip().splitlines()[-1] == r["crosscheck"]["replay"],
                "different independent replay summary")


DEFAULT_LIMITS = dict(wall_s=[1.65, 0.35], cpu_s=[1.35, 0.20], peak_mib=[1.30, 24], time_ns=[1.6, 0.7],
                      paired_ns=[1.20, 0.30], paired_ratio=1.12, noise=0.12, rss_mib=[1.15, 1.0],
                      bytes=[1.12, 4], total_bytes=[1.055, 16], suite_time=1.25, suite_paired=1.10)


def main():
    cli = argparse.ArgumentParser(description="Audit saved native measurements or derive a new local performance budget.")
    cli.add_argument("measurements", type=Path)
    group = cli.add_mutually_exclusive_group(required=True)
    group.add_argument("--capture", type=Path, help="new file retaining the full reference and default thresholds")
    group.add_argument("--budget", type=Path, nargs="?", const=HERE / "runbench.json")
    args = cli.parse_args()
    root = args.measurements
    path = root / "result.json"
    r = json.loads(path.read_bytes())
    check_sources(r)
    for lane, record in r["images"].items():
        check_listing(root / ("bin-" + lane + ".asm"), record)
    if args.capture:
        config = dict(schema="pel-native-budget-1", limits=DEFAULT_LIMITS, reference=capture(r), evidence_sha256=sha(path))
        with args.capture.open("x") as output:
            json.dump(config, output, indent=2, allow_nan=False)
            output.write("\n")
        print("Captured", args.capture, config["reference"]["signature"])
    else:
        verdict = evaluate(r, json.loads(args.budget.read_bytes()))
        print(json.dumps(verdict, indent=2))
        require(verdict["passed"] and r["passed"] is True, "runtime budget failed")


if __name__ == "__main__":
    main()
