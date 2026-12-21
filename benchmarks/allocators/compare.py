import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import re
import runpy
import statistics
import sys
from types import SimpleNamespace


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
HOL = ROOT / "hol"
BASE = runpy.run_path(str(HOL / "runbench.py"))
BUDGET = runpy.run_path(str(HOL / "runbudget.py"))
WORK = runpy.run_path(str(HOL / "benchwork.py"))
TRACE = runpy.run_path(str(HERE / "workload.py"))
machine, require, sha, command = (BASE[k] for k in ("machine", "require", "sha", "command"))
LANES = ("c", "rust", "previous", "pel")
PROVED = ("previous", "pel")
CASES = tuple(TRACE["CASES"])
SCHEMA = "pel-allocators-1"


def settings(quick):
    return dict(quick=quick, rounds=1 if quick else 8, builds=1 if quick else 3, target_ms=8 if quick else 65)


def library(lane):
    return "heap" if lane == "previous" else "extents"


def names(lane):
    suffix = "" if lane == "previous" else "8"
    return ("allocate" + suffix, "release" + suffix, "resize8")


def selected(lane):
    lib = library(lane)
    policy = json.loads((HOL / "clients" / (lib + ".policy")).read_bytes())
    policy["exports"] = {lib + "_" + name: policy["exports"][lib + "_" + name] for name in names(lane)}
    return policy


def sources(lane):
    source = ROOT / "examples" / ("blockheap" if lane == "previous" else "extents")
    manifest = json.loads((source / "pel.lib.json").read_bytes())
    manifest["exports"] = list(names(lane))
    files = {"pel.lib.json": (json.dumps(manifest, indent=2) + "\n").encode()}
    for name in ("pel.toml", *(f + ".pel" for f in names(lane))):
        files[name] = (source / name).read_bytes()
    packages = ["freearea", "firstfit", "blocks"]
    if lane == "pel":
        packages.append("granules")
    for name in packages:
        path = source.parent / name
        for k in ["pel.pkg.json", *json.loads((path / "pel.pkg.json").read_bytes())["files"]]:
            files["../" + name + "/" + k] = (path / k).read_bytes()
    return files


def inputs():
    files = [HERE / k for k in ("compare.py", "workload.py", "alloc.h", "entries.c", "driver.c", "kernels.c", "kernels.rs")]
    files.extend(HOL / k for k in ("runbench.py", "benchwork.py", "runbudget.py", "measure.py", "checkall.py"))
    files.extend(HERE.parent / "native" / k for k in ("machine.py", "suite.py"))
    files.extend(HOL / "clients" / (library(k) + ".policy") for k in PROVED)
    return dict(files={str(f.relative_to(ROOT)): sha(f) for f in files},
                sources={lane: {k: hashlib.sha256(v).hexdigest() for k, v in sources(lane).items()} for lane in PROVED})


def inspect(objdump, image, linkmap, path, lane, replay):
    sections, exports, symbols = machine["symbols"](linkmap)
    instructions = machine["disassemble"](objdump, image)
    prefix = library(lane) + "_"
    offsets = {}
    for line in linkmap.read_text().splitlines():
        if line.startswith("# Dead Stripped"):
            break
        m = re.fullmatch(r"0x([0-9a-fA-F]+)\s+0x([0-9a-fA-F]+)\s+\[\s*\d+\]\s+_" + prefix + r"(\w+)", line)
        if m and m[3] in names(lane):
            require(m[3] not in offsets, "duplicate entry")
            offsets[m[3]] = int(m[1], 16), int(m[2], 16)
    listing, records = [], {}
    for name in names(lane):
        at, size = offsets[name]
        require(size > 0 and not size % 4 and symbols[at] == prefix + name, "ambiguous entry")
        item, lines = machine["analyze"](instructions, symbols, at, size)
        if replay:
            claim = replay["exports"][prefix + name]
            require(item["sha256"] == claim["function_sha256"] and claim["verified"] and not item["external"],
                    "the measured entry differs from independently replayed code")
            item["stack_bound"] = claim["stack_bytes"]
        listing.extend([prefix + name + ":", *lines, ""])
        records[name] = item
    path.write_text("\n".join(listing))
    return dict(functions=records, file_bytes=image.stat().st_size, text_bytes=sections["__text"],
                dispatcher_bytes=exports["execute"][1], kernels_bytes=sum(k["bytes"] for k in records.values()),
                listing_sha256=sha(path), sha256=sha(image))


class Allocator(BASE["Build"]):
    lanes = LANES
    proved_lanes = PROVED
    kernels = HERE / "kernels"

    def __init__(self, args, scratch, data):
        super().__init__(SimpleNamespace(output=scratch, bin=args.bin), data)
        self.output = args.output

    def prepare(self):
        for lane in PROVED:
            BASE["write"](self.policy(lane), selected(lane))
        harness = self.result["harness"] = {}
        for obj, unit, flags in (("driver", "driver", ()), ("direct", "entries", ("-DPER_ELEMENT",)),
                                 ("grouped", "entries", ())):
            dest = self.out / (obj + ".o")
            command(self.cc, *self.sdk, *BASE["CFLAGS"], *flags, "-c", HERE / (unit + ".c"), "-o", dest)
            harness[obj] = sha(dest)

    def policy(self, lane):
        return self.out / (lane + ".policy")

    def options(self, lane):
        return dict(PEL_OPT="guided", PEL_FACTS="auto")

    def build(self, lane, destination, index):
        self.library = library(lane)
        self.drivers = ("driver", "direct" if lane == "previous" else "grouped")
        super().build(lane, destination, index)

    def sources(self, lane, app):
        app.mkdir()
        result = {}
        for name, content in sources(lane).items():
            path = app / name
            path.parent.mkdir(exist_ok=True)
            if path.exists():
                require(path.read_bytes() == content, "different dependency in same build")
            else:
                path.write_bytes(content)
            result[name] = sha(path)
        return result

    def reports(self, lane, app, kit, receipt):
        return BASE["project_reports"](app, lane, receipt, library=library(lane), names=names(lane))

    def inspect(self, lane, image, linkmap, receipt):
        self.images[lane] = inspect(self.objdump, image, linkmap, self.output / (lane + ".asm"), lane, receipt)


def sample(build, case, lane, passes, state):
    exe = build.out / ("bin-" + lane)
    row = [int(s) for s in command(exe, build.out / case, str(passes)).split()]
    wall, cpu, rss, check, total = row
    require(check == state["check"] and total == passes * state["digest"] & TRACE["MASK"], "trace mismatch")
    return dict(passes=passes, wall_ns=wall, cpu_ns=cpu, rss=rss, check=check, total=total)


def model(scenarios, case, lane):
    return scenarios[case]["direct" if lane == "previous" else "grouped"]


def measure(build, data, idle):
    cfg = data["config"]
    scenarios = data["scenarios"] = TRACE["scenarios"]()
    pilots = data["pilots"] = {}
    for case in CASES:
        (build.out / case).write_bytes(TRACE["encode"](case))
        pilots[case] = {}
        for lane in LANES:
            idle.before(f"calibrate/{case}/{lane}")
            pilots[case][lane] = sample(build, case, lane, 3, model(scenarios, case, lane))
    runs = data["rounds"] = []
    for i in range(cfg["rounds"]):
        batch = []
        for j in range(len(CASES)):
            case = CASES[(j + i) % len(CASES)]
            for k in range(len(LANES)):
                lane = LANES[(k + i + j) % len(LANES)]
                idle.before(f"{i}/{case}/{lane}")
                prev = pilots[case][lane]
                count = max(1, math.ceil(cfg["target_ms"] * 3000000 / prev["wall_ns"]))
                batch.append(dict(case=case, lane=lane, **sample(build, case, lane, count, model(scenarios, case, lane))))
        runs.append(batch)
        print("Round", i + 1, "completed", flush=True)


def summarize(data):
    reports, ratios = {}, {k: [] for k in LANES if k != "pel"}
    for case in CASES:
        group = reports[case] = {}
        states = data["scenarios"][case]
        for lane in LANES:
            readings = [r for batch in data["rounds"] for r in batch if r["case"] == case and r["lane"] == lane]
            calls = model(data["scenarios"], case, lane)["calls"]
            wall, cpu = [statistics.median(r[k] / r["passes"] for r in readings) for k in ("wall_ns", "cpu_ns")]
            group[lane] = dict(wall_ns=wall, cpu_ns=cpu, ns_per_op=wall / calls, ops_per_second=calls * 1e9 / wall,
                               peak_rss=max(r["rss"] for r in readings))
        if case != "pressure":
            require(states["direct"]["failed"] == states["grouped"]["failed"] == 0 and
                    all(states["direct"][key] == states["grouped"][key]
                        for key in ("calls", "success", "resized", "released", "preserved", "peak_live", "final_live")),
                    "different work on equal-completion workloads")
            for lane in ratios:
                ratios[lane].append(group["pel"]["wall_ns"] / group[lane]["wall_ns"])
    timings = {}
    for lane, builds in data["builds"].items():
        stages = {"clean": builds["clean"], "link": builds["link"]}
        if lane in PROVED:
            stages.update(unchanged=builds["unchanged"], replay=[builds["replay"]])
        timings[lane] = {stage: {k: statistics.median(row[k] for row in rows)
                                 for k in ("wall_s", "cpu_s", "peak_mib")} for stage, rows in stages.items()}
    return dict(workloads=reports, equal_completion={k: statistics.geometric_mean(v) for k, v in ratios.items()},
                builds=timings)


def validate_build(output, data):
    require(tuple(data["host"]["cflags"]) == BASE["CFLAGS"] and tuple(data["host"]["rustflags"]) == BASE["RFLAGS"]
            and data["host"]["system"] == "Darwin" and data["host"]["machine"] == "arm64",
            "unrecognized measurement host or settings")
    require(set(data["builds"]) == set(data["images"]) == set(LANES)
            and set(data["origins"]) == set(data["receipts"]) == set(PROVED)
            and len({im["dispatcher_bytes"] for im in data["images"].values()}) == 1, "missing implementation")
    if not data["config"]["quick"]:
        BASE["check_replay"]("allocator benchmarks", data["crosscheck"]["replay"], "all")
    for lane in LANES:
        image = data["images"][lane]
        BUDGET["build_summary"](data, lane, proved=lane in PROVED)
        require(set(image["functions"]) == set(names(lane))
                and image["kernels_bytes"] == sum(v["bytes"] for v in image["functions"].values()),
                "different machine scope")
        BUDGET["check_listing"](output / (lane + ".asm"), image, library(lane) + "_")
        if lane not in PROVED:
            continue
        policy, receipt = selected(lane), data["receipts"][lane]
        expected = hashlib.sha256((json.dumps(policy, allow_nan=False, indent=2) + "\n").encode()).hexdigest()
        require(receipt["verified"] is True and receipt["policy_sha256"] == expected
                and receipt["exports"].keys() == policy["exports"].keys()
                and receipt["linked"] == [dict(path="bin-" + lane, platform="macos-arm64", sha256=image["sha256"])],
                "independent replay does not cover this image")
        for name, machine_code in image["functions"].items():
            export = library(lane) + "_" + name
            origin, entry, rule = data["origins"][lane][name], receipt["exports"][export], policy["exports"][export]
            require(not origin["given"] and not machine_code["external"] and entry["verified"] is True
                    and machine_code["sha256"] == origin["code"] == entry["function_sha256"] == receipt["body_sha256"][export]
                    and entry["stack_bytes"] == origin["stack"] == rule["stack_bytes"] == machine_code["stack_bound"]
                    and origin["bytes"] == machine_code["bytes"] and origin["proof_bytes"] > 0
                    and set(entry["checked_theorems"]) == rule["theorem_sha256"].keys(),
                    "wrong implementation for " + export)


def validate(output, data):
    cfg = data["config"]
    require(data["schema"] == SCHEMA and data["inputs"] == inputs() and type(cfg["quick"]) is bool and
            cfg == settings(cfg["quick"]) and data["scenarios"] == TRACE["scenarios"](), "different reproduction inputs")
    validate_build(output, data)
    require(len(data["rounds"]) == cfg["rounds"] and set(data["pilots"]) == set(CASES), "incomplete samples")
    for i, batch in enumerate(data["rounds"]):
        require(len(batch) == len(CASES) * len(LANES), "wrong batch length")
        for index, row in enumerate(batch):
            j, k = divmod(index, len(LANES))
            case, lane = CASES[(j + i) % len(CASES)], LANES[(k + i + j) % len(LANES)]
            state = model(data["scenarios"], case, lane)
            pilot = data["pilots"][case][lane]
            for sample_row in (row, pilot):
                require(all(type(sample_row[t]) is int and sample_row[t] > 0
                            for t in ("wall_ns", "cpu_ns", "rss", "passes")), "invalid measurement")
                require(sample_row["check"] == state["check"] and
                        sample_row["total"] == sample_row["passes"] * state["digest"] & TRACE["MASK"],
                        "wrong execution outcome")
            require(row["case"] == case and row["lane"] == lane and pilot["passes"] == 3 and
                    row["passes"] == max(1, math.ceil(cfg["target_ms"] * 3000000 / pilot["wall_ns"])),
                    "inconsistent trace or sampling order")
    require(data["summary"] == summarize(data), "wrong measurement summary")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("--bin", type=Path, required=True)
    parser.add_argument("--quick", action="store_true")
    parser.add_argument("--keep-work", action="store_true")
    args, idle = WORK["options"](parser)
    args.bin, args.output = args.bin.resolve(), args.output.resolve()
    require(sys.platform == "darwin" and os.uname().machine == "arm64", "requires ARM64 macOS")
    args.output.mkdir(parents=True)
    cfg = settings(args.quick)
    data = dict(schema=SCHEMA, passed=False, inputs=inputs(), config=cfg)
    path = args.output / "result.json"
    with BASE["partial_result"](path, data, idle):
        with WORK["workspace"](args.output, data, not args.keep_work) as scratch:
            build = Allocator(args, scratch, data)
            build.run(cfg["builds"], args.quick, idle)
            measure(build, data, idle)
        idle.record(data)
        data["summary"] = summarize(data)
        validate(args.output, data)
        data["passed"] = True
        BASE["write"](path, data)
        print(data["summary"]["equal_completion"], flush=True)


if __name__ == "__main__":
    main()
