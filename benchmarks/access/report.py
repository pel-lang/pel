import argparse
import hashlib
import json
import math
from pathlib import Path
import re
import runpy
from statistics import geometric_mean, median

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
HOL = ROOT / "hol"
native = runpy.run_path(str(HOL / "runbench.py"))
budget = runpy.run_path(str(HOL / "runbudget.py"))
require, sha = native["require"], native["sha"]
digest = native["suite"]["digest"]
SCHEMA = "pel-access-1"
LANES = ("c", "rust", "previous", "pel")
PROVED = ("previous", "pel")
LAYOUTS = ((4096, 0), (4096, 63), (1 << 20, 0))
ORDER = ((0, 1, 3, 2), (1, 2, 0, 3), (2, 3, 1, 0), (3, 0, 2, 1))


def suites():
    return sorted(p.stem.removeprefix("suite-") for p in HERE.glob("suite-*.json"))


def groups(suite):
    names = set(suite["widths"])
    controls = set(suite["stable"])
    identical = suite.get("identical", False)
    require(type(identical) is bool and identical == (controls == names) and names
            and len(controls) == len(suite["stable"]) and controls <= names
            and set(suite.get("expanded", [])) <= names - controls, "wrong control group for comparison")
    return {k: v for k, v in (("changed", names - controls), ("stable", controls), ("all", names)) if v}


def inputs(family):
    require(family in suites(), "unknown family")
    config = HERE / f"suite-{family}.json"
    spec = json.loads(config.read_bytes())
    library = spec["library"]
    require(re.fullmatch(r"[a-z][a-z0-9_]*", library) and spec["after"] == family and spec["before"] != family,
            "invalid comparison")
    modes = spec.get("modes", {lane: spec[lane] for lane in ("before", "after")})
    require(modes.keys() == {"before", "after"} and len(set(modes.values())) == 2
            and all(re.fullmatch(r"[a-z][a-z0-9_]*", name) for name in modes.values()), "invalid compiler modes")
    source = ROOT / "examples" / (library + "lib")
    name, exports, collected, abstract, graph = runpy.run_path(str(HOL / "library.py"))["inputs"](source)
    scalar = spec.get("scalar", False)
    require(type(scalar) is bool and not (scalar and "layouts" in spec), "invalid calling convention")
    groups(spec)
    require(name == spec["library"] == library and exports == sorted(spec["widths"]) and not abstract
            and all(type(w) is int and w in ((0,) if scalar else (1, 8) if "layouts" in spec else (2, 4, 8))
                    for w in spec["widths"].values()),
            "library or cases differ")
    names = {"pel.toml", "pel.lib.json", *(n + ".pel" for n in exports)}
    if scalar:
        require(not graph and all(n == "pel.toml" or re.fullmatch(r"[a-z][a-z0-9_]*\.peli?", n)
                                  for n in collected), "unexpected scalar dependency")
        names.update(collected)
    if "support" in spec:
        require(not graph and all(re.fullmatch(r"[a-z][a-z0-9_]*\.peli?", n) and n in collected
                                  for n in spec["support"]), "unexpected support file")
        names.update(spec["support"])
    require(set(collected) <= names, "unexpected library dependency")
    files = {n: (source / n).read_bytes() for n in sorted(names)}
    hashes = {k: hashlib.sha256(v).hexdigest() for k, v in files.items()}
    policy = HOL / "clients" / (library + ".policy")
    required = json.loads(policy.read_bytes())["exports"]
    require({library + "_" + n for n in exports} == required.keys(), "wrong policy exports")
    tracked = [config, policy, driver(spec), HERE / "access.h", HERE / f"call-{library}.c",
               *(HERE / (library + ext) for ext in (".h", ".c", ".rs")),
               native["NATIVE"] / "machine.py", native["NATIVE"] / "floor.c", native["NATIVE"] / "suite.py",
               HERE / "compare.py", HERE / "report.py", HOL / "runbench.py", HOL / "measure.py"]
    if "layouts" in spec:
        require(spec["layouts"] and all(type(n) is int and 0 < n <= 1 << 20 and type(direction) is int and 0 <= direction <= 3
                                        for n, direction in spec["layouts"])
                and len(set(map(tuple, spec["layouts"]))) == len(spec["layouts"]), "invalid bulk layouts")
        if "copies" in spec:
            require(spec["copies"].keys() == spec["widths"].keys() and
                    all(len(set(offsets)) == len(offsets) and all(type(n) is int and 0 <= n <= 3 for n in offsets)
                        for offsets in spec["copies"].values()), "invalid copy layouts")
        tracked.extend(ROOT / "lib" / (name + ".pel") for name in spec["standard"])
    return spec, files, dict(files={str(p.relative_to(ROOT)): sha(p) for p in tracked},
                             sources={k: hashes for k in PROVED}, policy=sha(policy))


def driver(suite):
    return HERE / ("range-driver.c" if "layouts" in suite else "driver.c")


def work_bytes(suite, job):
    if "copies" in suite and job[2] not in suite["copies"].get(job[0], []):
        return 0
    return suite["widths"].get(job[0], 0) * (job[1] if "layouts" in suite else 1)


def settings(quick):
    return dict(quick=quick, builds=1 if quick else 3, rounds=1 if quick else 12,
                seed=0x50454C89, target_ms=2 if quick else 16, stride=16)


def jobs(suite):
    defaults = ((16, 0), (4096, 0), (1 << 20, 0)) if suite.get("scalar") else LAYOUTS
    return [(name, *layout) for name in ("floor", *suite["widths"]) for layout in suite.get("layouts", defaults)]


def key(job):
    return "/".join(map(str, job))


def plan(suite, config):
    seed = config["seed"]
    for index in range(config["rounds"]):
        batch = []
        cycle, turn = divmod(index, len(LANES))
        for job in sorted(jobs(suite), key=lambda j: digest(seed, key(j), index)):
            order = sorted(LANES, key=lambda lane: digest(seed, key(job), cycle, lane))
            batch.append((job, digest(seed, index, key(job)), [order[i] for i in ORDER[turn]]))
        yield batch


def check_sample(suite, config, record, job, seed, order):
    name, n, start = job
    width = work_bytes(suite, job)
    rows = record["rows"]
    require(tuple(record["job"]) == job and record["seed"] == str(seed)
            and record["order"] == order == list(rows) and set(order) == set(LANES), "wrong paired schedule")
    for lane, row in rows.items():
        require((row["name"], row["buffer"], row["start"], row["seed"], row["width"]) == (*job, seed, width)
                and all(type(row[k]) is int and row[k] > 0 for k in ("calls", "passes", "rss_bytes", "cpu_ns", "wall_ns"))
                and (row["calls"] == row["passes"] if "layouts" in suite
                     else row["calls"] * config["stride"] == row["passes"] * n)
                and row["passes"] & (row["passes"] - 1) == 0
                and row["cpu_ns"] >= config["target_ms"] * 1000000
                and row["wall_ns"] * 1.05 >= row["cpu_ns"]
                and re.fullmatch("[a-f0-9]{16}", row["check"]), "invalid sample " + lane + "/" + key(job))
    require(len({v["check"] for v in rows.values()}) == 1, "different output " + key(job))


def costs(records, width):
    wall = [x["wall_ns"] / x["calls"] for x in records]
    cpu = [x["cpu_ns"] / x["calls"] for x in records]
    mid = median(wall)
    return dict(ns=mid, cpu_ns=median(cpu), million_calls_s=1000 / mid,
                mib_s=width * 1e9 / (mid * 1048576), peak_mib=max(x["rss_bytes"] for x in records) / 1048576,
                relative_mad=median(abs(x - mid) for x in wall) / mid, p95_ns=sorted(wall)[math.ceil(.95 * len(wall)) - 1])


def ratio(rows, lane, clock):
    def unit(r):
        return r[clock] / r["calls"]
    return median(unit(r["pel"]) / unit(r[lane]) for r in rows)


def summarize(data):
    suite = data["suite"]
    prepare = {k: budget["build_summary"](data, k, proved=k in PROVED) for k in LANES}
    groups_for_run = groups(suite)
    samples = {key(j): [] for j in jobs(suite)}
    for batch in data["rounds"]:
        for cell in batch:
            samples[key(cell["job"])].append(cell["rows"])
    timings, overall = {}, {}
    for job in jobs(suite):
        name = key(job)
        width = work_bytes(suite, job)
        rows = samples[name]
        metrics = {k: {lane: ratio(rows, lane, k) for lane in LANES[:-1]} for k in ("wall_ns", "cpu_ns")}
        timings[name] = dict(medians={k: costs([r[k] for r in rows], width) for k in LANES}, pel_ratio=metrics)
    for label, names in groups_for_run.items():
        values = [v["pel_ratio"] for k, v in timings.items() if k.split("/")[0] in names]
        overall[label] = {metric: {lane: geometric_mean([v[metric][lane] for v in values]) for lane in LANES[:-1]}
                          for metric in ("wall_ns", "cpu_ns")}
    return dict(build=prepare, timings=timings, overall=overall)


def layout(sizes, names, proved):
    require(sizes.keys() == set(names), "missing linked functions")
    groups = {}
    for name, (addr, size) in sizes.items():
        require(type(addr) is int and addr >= 0 and addr % 4 == 0
                and type(size) is int and size >= 0 and size % 4 == 0, "unaligned linked function")
        groups.setdefault(addr, []).append(name)
    bodies, end = {}, 0
    for addr, labels in sorted(groups.items()):
        live = [name for name in labels if sizes[name][1]]
        require(addr >= end and len(live) == 1 and (not proved or len(labels) == 1), "ambiguous linked function")
        end = addr + sizes[live[0]][1]
        bodies.update({k: live[0] for k in labels})
    return bodies


def check_image(output, data, lane):
    suite = data["suite"]
    names = suite["widths"].keys()
    prefix = suite["library"] + "_"
    image = data["images"][lane]
    functions, sizes = image["functions"], image["layout"]
    bodies = layout(sizes, names, lane in PROVED)
    require(all(functions[name] == functions[owner] and functions[name]["bytes"] == sizes[owner][1]
                for name, owner in bodies.items()), "wrong shared code " + lane)
    require(set(names) | {"floor"} == functions.keys() and budget["digest"](image["sha256"])
            and image["file_bytes"] > image["text_bytes"] >= image["kernels_bytes"]
            and image["kernels_bytes"] == sum(size for _, size in sizes.values())
            and image["dispatcher_bytes"] > 0, "wrong image " + lane)
    budget["check_listing"](output / (lane + ".asm"), image, prefix)
    if lane not in PROVED:
        return
    receipt = data["receipts"][lane]
    symbols = {prefix + name for name in names}
    require(receipt["verified"] and receipt["policy_sha256"] == data["inputs"]["policy"]
            and receipt["exports"].keys() == symbols == receipt["body_sha256"].keys()
            and receipt["linked"] == [dict(path="bin-" + lane, platform="macos-arm64", sha256=image["sha256"])]
            and data["origins"][lane].keys() == names, "incomplete library replay " + lane)
    for name in names:
        symbol = prefix + name
        f, src = functions[name], data["origins"][lane][name]
        item = receipt["exports"][symbol]
        require(item["verified"] and item["function_sha256"] == receipt["body_sha256"][symbol] == f["sha256"] == src["code"]
                and item["stack_bytes"] == f["stack_bound"] == src["stack"] and item["inference_steps"] >= item["proofs"] > 0
                and 0 <= item["shared_model_proofs"] < item["proofs"] and not f["external"]
                and f["bytes"] == src["bytes"] > 0 and src["proof_bytes"] > 0 and src["given"] == []
                and {"program_machine_code", "program_sized", "pel_main_unique"} <= set(item["checked_theorems"]),
                "wrong machine-code or proof origin " + symbol)


def validate(output, data, current=False):
    config, suite = data["config"], data["suite"]
    require(data["schema"] == SCHEMA and type(config["quick"]) is bool and config == settings(config["quick"])
            and data["host"]["machine"] == "arm64" and data["host"]["system"] == "Darwin"
            and tuple(data["host"]["cflags"]) == native["CFLAGS"] and tuple(data["host"]["rustflags"]) == native["RFLAGS"]
            and data["images"].keys() == data["builds"].keys() == set(LANES)
            and data["origins"].keys() == data["receipts"].keys() == set(PROVED)
            and data["harness"].keys() == {"driver", "calls", "floor"}
            and all(budget["digest"](x) for x in data["harness"].values()), "incomplete access run")
    require(data["inputs"]["sources"]["pel"] == data["inputs"]["sources"]["previous"]
            and data["inputs"]["sources"].keys() == set(PROVED)
            and budget["digest"](data["inputs"]["policy"]), "different Pel inputs")
    if current:
        expected, _, hashes = inputs(suite["after"])
        require(suite == expected and hashes == data["inputs"], "access inputs changed")
    for lane in LANES:
        check_image(output, data, lane)
    require(len({v["dispatcher_bytes"] for v in data["images"].values()}) == 1
            and len({v["functions"]["floor"]["sha256"] for v in data["images"].values()}) == 1,
            "nonuniform benchmark driver")
    for name in suite["widths"]:
        a, b = (data["images"][k]["functions"][name] for k in PROVED)
        if name in suite["stable"]:
            require(a == b, "unstable control " + name)
        else:
            growth = name in suite.get("expanded", [])
            require(a["sha256"] != b["sha256"] and (a["bytes"] < b["bytes"] if growth else a["bytes"] > b["bytes"]),
                    "unexpected code change " + name)
    if not config["quick"]:
        native["check_replay"]("access benchmarks", data["crosscheck"]["replay"], "all")
        budget["check_build"](data["crosscheck"]["cost"])
    budget["check_idle"](data, config["rounds"], builds=config["builds"] + 1, replay=not config["quick"])
    require(len(data["rounds"]) == config["rounds"], "missing rounds")
    for records, expected in zip(data["rounds"], plan(suite, config)):
        require(len(records) == len(expected), "missing paired samples")
        for record, args in zip(records, expected):
            check_sample(suite, config, record, *args)
    require(data["summary"] == summarize(data), "inconsistent summaries")
    if "scratch" in data:
        stats = data["scratch"]
        require(0 < stats["retained_bytes"] < stats["distinct_bytes"] <= stats["apparent_bytes"]
                and not list(output.glob("scratch-*.noindex")), "unfinished cleanup")


def display(data):
    title = data["suite"]["after"]
    print(title, "quick check" if data["config"]["quick"] else "full run")
    for lane, entry in data["summary"]["build"].items():
        n = data["images"][lane]["kernels_bytes"]
        cost = entry["clean"]
        print(f"{lane:10} {n:4} B  clean build {cost['wall_s']:.3f}s  CPU {cost['cpu_s']:.3f}s  {cost['peak_mib']:.1f} MiB")
    for group, row in data["summary"]["overall"].items():
        print(group, "Pel wall time / reference", *(f"{k} {v:.3f}" for k, v in row["wall_ns"].items()))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Validate paired access measurements and display ratios.")
    parser.add_argument("directory", type=Path)
    parser.add_argument("--current", action="store_true")
    args = parser.parse_args()
    record = json.loads((args.directory / "result.json").read_bytes())
    require(record["passed"] is True, "incomplete benchmark")
    validate(args.directory, record, args.current)
    display(record)
