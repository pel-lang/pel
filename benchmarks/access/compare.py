import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import sys
from types import SimpleNamespace

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
HOL = ROOT / "hol"
base = runpy.run_path(str(HOL / "runbench.py"))
machine = base["machine"]
budget = runpy.run_path(str(HOL / "runbudget.py"))
work = runpy.run_path(str(HOL / "benchwork.py"))
report = runpy.run_path(str(HERE / "report.py"))
require, sha, command = (base[k] for k in ("require", "sha", "command"))


def inspect(objdump, image, linkmap, path, suite, receipt):
    prefix = suite["library"] + "_"
    sections, exports, addresses = machine["symbols"](linkmap)
    wanted = {prefix + name for name in suite["widths"]}
    for line in linkmap.read_text().splitlines():
        if line.startswith("# Dead Stripped"):
            break
        found = re.fullmatch(r"0x([0-9a-fA-F]+)\s+0x([0-9a-fA-F]+)\s+\[\s*\d+\]\s+_(\S+)", line)
        if not found or found[3] not in wanted:
            continue
        name = found[3]
        require(name not in exports, "ambiguous symbol " + name)
        exports[name] = (int(found[1], 16), int(found[2], 16))
    require(wanted <= exports.keys() and "execute" in exports, "missing exported body or dispatcher")
    sizes = {name: list(exports[prefix + name]) for name in suite["widths"]}
    bodies = report["layout"](sizes, suite["widths"], receipt is not None)
    table = machine["disassemble"](objdump, image)
    records, listing = {}, []
    for name in ("floor", *suite["widths"]):
        symbol = "bench_floor" if name == "floor" else prefix + name
        owner = symbol if name == "floor" else prefix + bodies[name]
        addr, size = exports[owner]
        alias = addresses[addr]
        require(size and size % 4 == 0 and (alias == owner or alias in wanted
                and name != "floor" and bodies[alias[len(prefix):]] == bodies[name]), "ambiguous function " + name)
        record, lines = machine["analyze"](table, addresses, addr, size)
        if name != "floor" and receipt is not None:
            claim = receipt["exports"][symbol]
            require(claim["verified"] and not record["external"]
                    and claim["function_sha256"] == record["sha256"] == receipt["body_sha256"][symbol],
                    "unverified function " + name)
            record["stack_bound"] = claim["stack_bytes"]
        records[name] = record
        listing.extend([symbol + ":", *lines, ""])
    path.write_text("\n".join(listing))
    return dict(functions=records, file_bytes=image.stat().st_size, text_bytes=sections["__text"],
                dispatcher_bytes=exports["execute"][1], sha256=sha(image), listing_sha256=sha(path),
                layout=sizes, kernels_bytes=sum(size for _, size in sizes.values()))


class Access(base["Build"]):
    lanes = report["LANES"]
    proved_lanes = ("previous", "pel")
    drivers = ("driver", "floor", "calls")

    def __init__(self, args, scratch, data, suite, sources):
        super().__init__(SimpleNamespace(output=scratch, bin=args.bin), data)
        self.output = args.output
        self.suite = suite
        self.library = suite["library"]
        self.kernels = HERE / self.library
        self.files = sources

    def prepare(self):
        harness = self.result["harness"] = {}
        sources = dict(driver=report["driver"](self.suite), floor=base["NATIVE"] / "floor.c",
                       calls=HERE / ("call-" + self.library + ".c"))
        for key, src in sources.items():
            obj = self.out / (key + ".o")
            command(self.cc, *self.sdk, *base["CFLAGS"], "-c", src, "-o", obj)
            harness[key] = sha(obj)

    def policy(self, lane):
        return HOL / "clients" / (self.library + ".policy")

    def options(self, lane):
        modes = self.suite.get("modes", self.suite)
        return dict(PEL_OPT=modes["before" if lane == "previous" else "after"])

    def sources(self, lane, app):
        app.mkdir()
        for name, data in self.files.items():
            (app / name).write_bytes(data)
        return {name: sha(app / name) for name in self.files}

    def reports(self, lane, app, kit, receipt):
        header = self.library + ".h"
        require(sha(kit / header) == sha(HERE / header), "different ABI " + lane)
        return base["project_reports"](app, lane, receipt, library=self.library, names=self.suite["widths"])

    def inspect(self, lane, image, linkmap, receipt):
        path = self.output / (lane + ".asm")
        entry = self.images[lane] = inspect(self.objdump, image, linkmap, path, self.suite, receipt)
        budget["check_listing"](path, entry, self.library + "_")


def samples(build, data, idle):
    config = data["config"]
    rounds = data["rounds"] = []
    for i, batch in enumerate(report["plan"](data["suite"], config)):
        idle.before(f"round-{i + 1}")
        rows = []
        rounds.append(rows)
        for job, seed, order in batch:
            records = {}
            for lane in order:
                image = build.out / ("bin-" + lane)
                text = command(image, *map(str, (*job, seed, config["target_ms"])))
                records[lane] = json.loads(text)
            record = dict(job=job, seed=str(seed), order=order, rows=records)
            report["check_sample"](data["suite"], config, record, job, seed, order)
            rows.append(record)
        print(f"Round {i + 1} completed, {len(rows)} cases per implementation", flush=True)
    for lane in build.lanes:
        require(sha(build.out / ("bin-" + lane)) == data["images"][lane]["sha256"], "image changed during run")


def main():
    parser = argparse.ArgumentParser(description="Compare compiled Pel library code with C and Rust on ARM64 macOS.")
    parser.add_argument("output", type=Path)
    parser.add_argument("--bin", type=Path, required=True, help="directory containing Pel and independent checkers")
    parser.add_argument("--suite", choices=report["suites"](), required=True)
    parser.add_argument("--quick", action="store_true")
    parser.add_argument("--keep-work", action="store_true")
    args, idle = work["options"](parser)
    args.output = args.output.resolve()
    args.bin = args.bin.resolve()
    require(sys.platform == "darwin" and os.uname().machine == "arm64", "expected ARM64 macOS")
    suite, files, inputs = report["inputs"](args.suite)
    config = report["settings"](args.quick)
    data = dict(schema=report["SCHEMA"], passed=False, suite=suite, inputs=inputs, config=config)
    args.output.mkdir(parents=True)
    path = args.output / "result.json"
    with base["partial_result"](path, data, idle):
        with work["workspace"](args.output, data, not args.keep_work) as scratch:
            build = Access(args, scratch, data, suite, files)
            build.run(config["builds"], args.quick, idle)
            samples(build, data, idle)
        idle.record(data)
        data["summary"] = report["summarize"](data)
        report["validate"](args.output, data, current=True)
        data["passed"] = True
        base["write"](path, data)
        report["display"](data)


if __name__ == "__main__":
    main()
