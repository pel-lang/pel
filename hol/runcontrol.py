import argparse
import json
import os
from pathlib import Path
import runpy
from statistics import median

HERE = Path(__file__).resolve().parent
bench = runpy.run_path(str(HERE / "runbench.py"))
suite = bench["suite"]
machine = bench["machine"]
require, command, sha = (bench[key] for key in ("require", "command", "sha"))
NATIVE = bench["NATIVE"]
budget = runpy.run_path(str(HERE / "runbudget.py"))
OPTIONS = {"inline": ("-fno-inline",), "vectors": ("-fno-vectorize", "-fno-slp-vectorize"),
           "loops": ("-DPEL_EXPLICIT_LOOPS", "-fno-builtin-memcpy", "-fno-builtin-memchr")}


def build(root, output, flags, label):
    cc = Path(command("xcrun", "--find", "clang"))
    sdk = ("-isysroot", command("xcrun", "--show-sdk-path"))
    objdump = command("xcrun", "--find", "llvm-objdump")
    obj, image, linkmap = (output / (label + suffix) for suffix in (".o", "", ".map"))
    command(cc, *sdk, *suite["CFLAGS"], *flags, "-c", NATIVE / "kernels.c", "-o", obj)
    command(cc, *sdk, "-O3", root / "driver.o", root / "floor.o", obj, "-Xlinker", "-map",
            "-Xlinker", linkmap, "-o", image)
    status = json.loads(command(image, "check", str(suite["SEED"])))
    require(status == dict(kernels=len(suite["CASES"]), scalars=65536, lengths=514), "failed C checks")
    result = machine["inspect"](objdump, image, linkmap, suite["names"]("c"))
    return dict(result, checks=status, flags=flags, object_sha256=sha(obj))


def control_cells(images):
    cells = {}
    for name, metric in (("sum_six", "inline"), ("upper", "vectors"), ("fill", "vectors"), ("sum_bytes", "vectors"),
                         ("copy", "loops"), ("find_byte", "loops")):
        original, control = (images[k]["functions"][name] for k in ("reference", metric))
        if metric == "vectors":
            require(original["fp_simd"] > 0 and control["fp_simd"] == 0, "expected vector instructions only with vectorization")
        elif metric == "loops":
            require(original["external"] and not control["external"] and control["back_edges"],
                    "expected an external call and a self-contained loop")
        else:
            require(original["calls"] == 0 and control["calls"] > 0, "expected calls when inlining is disabled")
        sizes = [0] if metric == "inline" else [4096, 1 << 20]
        for size in sizes:
            key = suite["identifier"]((name, size, "full"))
            cells[key] = dict(control=metric, job=[name, size, "full"], pairs=[])
    return cells


def validate(root, out, data):
    budget["check_idle"](data, suite["ROUNDS"])
    reference = json.loads((root / "result.json").read_bytes())
    require(data["schema"] == "pel-native-control-1" and data["passed"] is True
            and data["baseline"] == sha(root / "result.json") and data["host"] == reference["host"]
            and data["target_ms"] == suite["CLOCK_MS"] and data["rounds"] == suite["ROUNDS"]
            and not reference["config"]["quick"] and reference["passed"] is True, "incorrect control reference")
    images = data["images"]
    require(images.keys() == {"reference", *OPTIONS}
            and images["reference"]["functions"] == reference["images"]["c"]["functions"]
            and images["reference"]["object_sha256"] == reference["builds"]["c"]["first"]["object_sha256"],
            "control reference differs from the native build")
    for label, image in images.items():
        require(tuple(image["flags"]) == OPTIONS.get(label, ())
                and image["checks"] == reference["images"]["c"]["checks"]
                and image["dispatcher_bytes"] == reference["images"]["c"]["dispatcher_bytes"],
                "wrong control flags or measurement loop")
        budget["check_listing"](out / (label + ".asm"), image)
    cells = control_cells(images)
    require(cells.keys() == data["jobs"].keys(), "control matrix changed")
    matches = {(x["job"], x["index"]): x["rows"]["c"]["fingerprint"] for x in reference["samples"]}
    for key, expected in cells.items():
        item = data["jobs"][key]
        require(len(item["pairs"]) == data["rounds"] and item["job"] == expected["job"]
                and item["control"] == expected["control"], "missing control trials")
        ratios = []
        for index, pair in enumerate(item["pairs"]):
            a = "reference"
            b = expected["control"]
            order = [b, a] if (suite["digest"](key) + index) % 2 else [a, b]
            rows = pair["samples"]
            require(pair["order"] == order and rows.keys() == set(order), "incorrect control order")
            for row in rows.values():
                budget["check_row"](row, expected["job"], data["target_ms"])
                require([row["name"], row["size"], row["pattern"]] == item["job"]
                        and row["seed"] == suite["digest"](suite["SEED"], index, key)
                        and row["fingerprint"] == matches[key, index], "control output differs from primary trial")
            ratio = (rows[b]["wall_ns"] / rows[b]["calls"]) / (rows[a]["wall_ns"] / rows[a]["calls"])
            require(ratio == pair["time_ratio"], "incorrect control ratio")
            ratios.append(ratio)
        require(median(ratios) == item["time_ratio"], "incorrect median control ratio")
    return {key: row["time_ratio"] for key, row in data["jobs"].items()}


def run(root, out, rounds, ms, idle, partial):
    path = root / "result.json"
    previous = json.loads(path.read_bytes())
    require(not previous["config"]["quick"] and previous["passed"] and previous["inputs"] == bench["inputs"]()
            and previous["summary"] == budget["summarize"](previous), "inconsistent baseline")
    for name in ("driver", "floor"):
        require(sha(root / (name + ".o")) == previous["harness"][name], "benchmark driver changed")
    cc = Path(command("xcrun", "--find", "clang"))
    require(sha(cc) == previous["host"]["tools"]["clang"], "different compiler")
    images = {label: build(root, out, flags, label) for label, flags in {"reference": (), **OPTIONS}.items()}
    baseline = images["reference"]
    require(baseline["object_sha256"] == previous["builds"]["c"]["first"]["object_sha256"]
            and baseline["functions"] == previous["images"]["c"]["functions"], "different reference machine code")
    cells = control_cells(images)
    partial.update(baseline=sha(path), images=images, jobs=cells, host=previous["host"])
    for index in range(rounds):
        idle.before(f"round-{index+1}")
        for key in sorted(cells, key=lambda k: suite["digest"](suite["SEED"], index, k)):
            item = cells[key]
            seed = suite["digest"](suite["SEED"], index, key)
            order = ["reference", item["control"]]
            if (suite["digest"](key) + index) % 2:
                order.reverse()
            samples = {}
            for label in order:
                row = json.loads(command(out / label, *map(str, item["job"]), str(seed), str(ms * 1000000)))
                require([row["name"], row["size"], row["pattern"]] == item["job"] and row["seed"] == seed,
                        "control input changed")
                budget["check_row"](row, item["job"], ms)
                samples[label] = row
            normal, altered = samples["reference"], samples[item["control"]]
            require(normal["fingerprint"] == altered["fingerprint"], "control result differs")
            ratio = (altered["wall_ns"] / altered["calls"]) / (normal["wall_ns"] / normal["calls"])
            item["pairs"].append(dict(order=order, samples=samples, time_ratio=ratio))
    for key, item in cells.items():
        item["time_ratio"] = median(p["time_ratio"] for p in item["pairs"])
        print(f"{key:32} {item['control']:8} ratio {item['time_ratio']:.3f}", flush=True)
    require(all(sha(out / name) == record["sha256"] for name, record in images.items()), "control executable changed")
    return dict(schema="pel-native-control-1", passed=True, baseline=sha(path), images=images, jobs=cells,
                host=previous["host"], target_ms=ms, rounds=rounds, load=os.getloadavg())


def main():
    cli = argparse.ArgumentParser(description="Isolate inlining and auto-vectorization in the native C reference.")
    cli.add_argument("baseline", type=Path)
    cli.add_argument("output", type=Path)
    bench["idle_arg"](cli)
    args = cli.parse_args()
    idle = bench["Idle"](args.wait_idle)
    args.output.mkdir(parents=True)
    target = args.output / "result.json"
    partial = dict(schema="pel-native-control-1", rounds=suite["ROUNDS"], target_ms=suite["CLOCK_MS"])
    with bench["partial_result"](target, partial, idle):
        data = run(args.baseline.resolve(), args.output.resolve(), suite["ROUNDS"], suite["CLOCK_MS"], idle, partial)
        idle.record(data)
        validate(args.baseline, args.output, data)
    bench["write"](target, data)


if __name__ == "__main__":
    main()
