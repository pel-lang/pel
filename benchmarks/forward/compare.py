import argparse
import hashlib
import json
import os
from pathlib import Path
import runpy
import sys


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
ACCESS = HERE.parent / "access"
SHARED = HERE.parent / "contractbench.py"
DEVLOOP = ROOT / "experiments/devloop"
common = runpy.run_path(str(SHARED))
facts = common["facts"]
base, bench, layouts, report, work, cfg, sha, require, PROVED = (
    facts[k] for k in ("base", "bench", "layouts", "report", "work", "common", "sha", "require", "PROVED"))
SCHEMA = "pel-contract-forwarding-1"
LIBRARIES = ("rows", "reserve", "entries")
PHASES = {"forward": "forwarding", "transfer": "transfers", "auto": "grouped"}


def record(variant):
    return DEVLOOP / (PHASES[variant] + "-m109.json")


def suite(library, variant="forward"):
    require(library in LIBRARIES, "unknown library")
    valid = {"forward": ("reserve", "rows"), "transfer": ("rows", "entries"), "auto": ("entries",)}
    require(variant in valid and library in valid[variant], "unsupported comparison")
    previous = {"forward": "exports", "transfer": "forward", "auto": "transfer"}[variant]
    settings = dict(library=library, modes=dict.fromkeys(PROVED, "guided"),
                    facts=dict(previous=previous, pel=variant), stable=[])
    if library == "reserve":
        old = report["inputs"]("reserve")[0]
        return dict(settings, **{k: old[k] for k in ("widths", "layouts", "copies")})
    sizes = {"16": 2, "32": 4} if library == "rows" else {"item": 16, "wire": 5}
    widths = {op + suffix: size for suffix, size in sizes.items() for op in ("push", "get", "set")}
    if library == "entries":
        widths.update(keyitem=4, keywire=4)
        settings["stable"] = [k for k in widths if not k.startswith("key")] if variant == "auto" else ["keyitem", "keywire"]
    copies = {k: [0, 1, 2] if k.startswith("push") else [0, 1, 2, 3] for k in widths}
    return dict(settings, widths=widths, copies=copies, layouts=[[1, i] for i in range(4)])


def policy(library):
    return ROOT / "hol/clients" / ("reserve-registers.policy" if library == "reserve" else library + ".policy")


def sources(library):
    if library == "reserve":
        return report["inputs"](library)[1]
    source = ROOT / "examples" / library
    files = {p.name: p.read_bytes() for p in [source / "pel.toml", source / "pel.lib.json",
                                            *sorted(source.glob("*.pel")), *sorted(source.glob("*.peli"))]}
    slots = ROOT / "examples/slots"
    for path in [slots / "pel.pkg.json", *sorted(slots.glob("*.pel"))]:
        files["../slots/" + path.name] = path.read_bytes()
    return files


def code(library):
    if library == "reserve":
        return ACCESS / "reserve", ACCESS / "call-reserve.c"
    return HERE / library / library, HERE / library / "calls.c"


def inputs(library, variant="forward"):
    kernels, calls = code(library)
    paths = [Path(__file__).resolve(), SHARED, record(variant), calls, *(kernels.with_suffix(e) for e in (".h", ".c", ".rs")),
             HERE.parent / "factbench.py", HERE.parent / "ownership/compare.py",
             *(ACCESS / n for n in ("range-driver.c", "access.h", "compare.py", "layouts.py", "report.py")),
             *(HERE.parent / "native" / n for n in ("machine.py", "suite.py", "floor.c")),
             *(ROOT / "hol" / n for n in ("runbench.py", "runbudget.py", "benchwork.py", "measure.py", "checkall.py"))]
    if library == "reserve":
        files = report["inputs"](library)[2]["files"]
        paths.extend(ROOT / n for n in files)
    else:
        paths.extend([ROOT / "lib/copy_from.pel", HERE / "copy.h", HERE / "copy.rs"])
    hashes = {k: hashlib.sha256(v).hexdigest() for k, v in sources(library).items()}
    return dict(files={p.relative_to(ROOT).as_posix(): sha(p) for p in paths}, sources=dict.fromkeys(PROVED, hashes),
                policies=dict.fromkeys(PROVED, sha(policy(library))))


class Comparison(bench["Access"]):
    def __init__(self, args, scratch, data):
        super().__init__(args, scratch, data, data["suite"], sources(args.library))
        self.kernels, self.caller = code(self.library)

    def prepare(self):
        harness = self.result["harness"] = {}
        for name, src in dict(driver=report["driver"](self.suite), floor=base["NATIVE"] / "floor.c",
                              calls=self.caller).items():
            obj = self.out / (name + ".o")
            bench["command"](self.cc, *self.sdk, *base["CFLAGS"], "-c", src, "-o", obj)
            harness[name] = sha(obj)

    def sources(self, lane, app):
        if self.library != "reserve":
            (app.parent / "slots").mkdir(exist_ok=True)
        return super().sources(lane, app)

    def policy(self, lane):
        return policy(self.library)

    def options(self, lane):
        return dict(PEL_OPT="guided", PEL_FACTS=self.suite["facts"][lane])

    def reports(self, lane, app, kit, receipt):
        require(sha(kit / (self.library + ".h")) == sha(self.kernels.with_suffix(".h")), "host ABI changed")
        return base["project_reports"](app, lane, receipt, library=self.library, names=self.suite["widths"])


def check_interfaces(data):
    library = data["suite"]["library"]
    variant = data["suite"]["facts"]["pel"]
    evidence = json.loads(record(variant).read_bytes())[PHASES[variant]][library]
    policy_data = json.loads(policy(library).read_bytes())
    expected = policy_data["exports"]
    require(policy_data["name"] == library and policy_data["abi"] == "arm64-registers-1"
            and expected.keys() == {library + "_" + n for n in data["suite"]["widths"]}, "wrong approvals")
    for lane in PROVED:
        tests = evidence["control"] if lane == "previous" else evidence["switches"][0]["inventory"]
        receipt, build = data["receipts"][lane], data["builds"][lane]
        count = sum(len(t["proofs"]) for t in tests.values())
        require(count > 0 and receipt["exports"].keys() == tests.keys() == expected.keys()
                and all(receipt[k] == policy_data[k] for k in ("format", "abi", "name"))
                and all(sample["project_proofs"] == dict(regenerated=count, reused=0)
                        for sample in [build["first"], *build["clean"]])
                and all(sample["project_proofs"] == dict(regenerated=0, reused=count) for sample in build["unchanged"]),
                "wrong rebuild or proof reuse")
        for symbol, item in expected.items():
            op = symbol.removeprefix(library + "_")
            verified = receipt["exports"][symbol]
            origin = data["origins"][lane][op]
            require(verified["stack_bytes"] == item["stack_bytes"] == origin["stack"] > 0
                    and verified["function_sha256"] == origin["code"] == tests[symbol]["code"]
                    and origin["bytes"] == tests[symbol]["bytes"] and origin["given"] == []
                    and verified["verified"] and set(verified["checked_theorems"]) == item["theorem_sha256"].keys()
                    and item["axioms"] == ["eta", "infinity", "select"], "different forwarding evidence " + symbol)


def validate(output, data, library, variant="forward"):
    common["validate"](output, data, SCHEMA, suite(library, variant), inputs(library, variant), check_interfaces)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("--variant", choices=tuple(PHASES), default="forward")
    parser.add_argument("--library", choices=LIBRARIES, required=True)
    parser.add_argument("--bin", type=Path, required=True)
    parser.add_argument("--quick", action="store_true")
    parser.add_argument("--keep-work", action="store_true")
    args, idle = work["options"](parser)
    args.output, args.bin = args.output.resolve(), args.bin.resolve()
    require(sys.platform == "darwin" and os.uname().machine == "arm64", "requires ARM64 macOS")
    args.output.mkdir(parents=True)
    config = cfg["settings"](args.quick)
    data = dict(schema=SCHEMA, passed=False, config=config, suite=suite(args.library, args.variant), inputs=inputs(args.library, args.variant))
    path = args.output / "result.json"
    with base["partial_result"](path, data, idle):
        with work["workspace"](args.output, data, not args.keep_work) as scratch:
            run = Comparison(args, scratch, data)
            run.run(config["builds"], args.quick, idle)
            layouts["samples"](run, data, idle)
        idle.record(data)
        data["summary"] = report["summarize"](data)
        validate(args.output, data, args.library, args.variant)
        data["passed"] = True
        base["write"](path, data)
        print(data["summary"]["overall"]["all"], flush=True)


if __name__ == "__main__":
    main()
