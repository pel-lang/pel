import argparse
import hashlib
import json
import os
from pathlib import Path
import runpy
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
common = runpy.run_path(str(HERE.parent / "ownership/compare.py"))
bench, base, report, work, layouts = (common[k] for k in ("bench", "base", "report", "work", "layouts"))
require, sha, budget = (bench[k] for k in ("require", "sha", "budget"))
LIBRARIES = ("nested", "variants")
SCHEMA = "pel-leaf-1"


def module(name):
    require(name in LIBRARIES, "unknown library")
    return runpy.run_path(str(HERE.parent / name / "compare.py"))


def suite(name):
    return dict(library=name, widths=module(name)["OPERATIONS"], stable=[], modes=dict(previous="values", pel="lean"),
                layouts=[[1, index] for index in range(4)])


def policy(name, lane):
    return ROOT / "hol/clients" / (name + ("-lean" if lane == "pel" else "") + ".policy")


def sources(name):
    m = module(name)
    return m["sources"]("values", "pel") if name == "nested" else m["sources"]("pel")


def inputs(name):
    m = module(name)
    previous = m["inputs"]("values") if name == "nested" else m["inputs"]()
    files = previous["files"]
    files[str(Path(__file__).resolve().relative_to(ROOT))] = sha(Path(__file__))
    project = {k: hashlib.sha256(v).hexdigest() for k, v in sources(name).items()}
    return dict(files=files, sources={k: project for k in report["PROVED"]}, policies={k: sha(policy(name, k)) for k in report["PROVED"]})


def builder(args, scratch, data):
    name = data["suite"]["library"]
    base_class = module(name)["Comparison"]

    class Comparison(base_class):
        def policy(self, lane):
            return policy(self.library, lane)

        def sources(self, lane, app):
            self.files = sources(self.library)
            return bench["Access"].sources(self, lane, app)

    return Comparison(args, scratch, data)


def validate(output, data):
    name, cfg = data["suite"]["library"], data["config"]
    require(data["schema"] == SCHEMA and data["suite"] == suite(name) and data["inputs"] == inputs(name)
            and type(cfg["quick"]) is bool and cfg == common["settings"](cfg["quick"]), "different frame experiment")
    for batch, jobs in zip(data["rounds"], report["plan"](data["suite"], cfg), strict=True):
        for row, job in zip(batch, jobs, strict=True):
            report["check_sample"](data["suite"], cfg, row, *job)
            for sample in row["rows"].values():
                common["check_runs"](sample, cfg["target_ms"])
    layouts["validate"](data)
    host = data["host"]
    require(tuple(host["cflags"]) == base["CFLAGS"] and tuple(host["rustflags"]) == base["RFLAGS"]
            and host["machine"] == "arm64" and host["system"] == "Darwin"
            and set(data["receipts"]) == set(data["origins"]) == set(report["PROVED"])
            and set(data["images"]) == set(data["builds"]) == set(report["LANES"]), "wrong build matrix")
    budget["check_idle"](data, cfg["rounds"], builds=cfg["builds"] + 1, replay=not cfg["quick"])
    require(data["harness"].keys() == {"driver", "calls", "floor"}
            and len(set(data["harness"].values())) == 3 and all(budget["digest"](v) for v in data["harness"].values())
            and len({data["images"][k]["dispatcher_bytes"] for k in report["LANES"]}) == 1
            and host["tools"].keys() == {"pel", "pel-prover", "pel-check", "pel-verify", "rustc", "clang", "llvm-objdump"}
            and all(budget["digest"](v) for v in host["tools"].values())
            and host["checkers"] == {k: sha(ROOT / "hol" / k) for k in ("check.py", "checkall.py", "guard.py")},
            "wrong callers or checker")
    for lane in report["LANES"]:
        selected = data["inputs"]["policies"].get(lane)
        report["check_image"](output, dict(data, inputs=dict(policy=selected)), lane)
    framed, lean = (json.loads(policy(name, k).read_bytes()) for k in report["PROVED"])
    require(framed == dict(lean, exports=framed["exports"]) and framed["exports"].keys() == lean["exports"].keys(),
            "different library interfaces")
    for symbol, old in framed["exports"].items():
        entry = lean["exports"][symbol]
        before, after = (e["theorem_sha256"] for e in (old, entry))
        require(old["stack_bytes"] == 96 and entry == dict(old, stack_bytes=0, theorem_sha256=after)
                and before.keys() == after.keys()
                and {k for k in before if before[k] != after[k]} == {"program_machine_code", "program_read_window", "program_read_code"},
                "unexpected frame change " + symbol)
        for lane, current in zip(report["PROVED"], [old, entry], strict=True):
            receipt = data["receipts"][lane]
            value = receipt["exports"][symbol]
            require(all(receipt[k] == framed[k] for k in ("format", "abi", "name"))
                    and set(value["checked_theorems"]) == before.keys()
                    and value["stack_bytes"] == current["stack_bytes"], "missing approved frame evidence " + symbol)
        f = symbol.removeprefix(name + "_")
        require(data["images"]["previous"]["functions"][f]["bytes"] == data["images"]["pel"]["functions"][f]["bytes"] + 28,
                "unexpected machine code size " + symbol)
    if not cfg["quick"]:
        budget["check_build"](data["crosscheck"]["cost"])
        base["check_replay"](name, data["crosscheck"]["replay"], "all")
    require(data["summary"] == report["summarize"](data), "incorrect benchmark summary")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("--bin", type=Path, required=True)
    parser.add_argument("--library", choices=LIBRARIES, required=True)
    parser.add_argument("--quick", action="store_true")
    parser.add_argument("--keep-work", action="store_true")
    args, idle = work["options"](parser)
    args.output, args.bin = args.output.resolve(), args.bin.resolve()
    require(sys.platform == "darwin" and os.uname().machine == "arm64", "requires ARM64 macOS")
    args.output.mkdir(parents=True)
    cfg = common["settings"](args.quick)
    data = dict(schema=SCHEMA, passed=False, config=cfg, suite=suite(args.library), inputs=inputs(args.library))
    path = args.output / "result.json"
    with base["partial_result"](path, data, idle):
        with work["workspace"](args.output, data, not args.keep_work) as scratch:
            run = builder(args, scratch, data)
            run.run(cfg["builds"], args.quick, idle)
            layouts["samples"](run, data, idle)
        idle.record(data)
        data["summary"] = report["summarize"](data)
        validate(args.output, data)
        data["passed"] = True
        base["write"](path, data)
        print(data["summary"]["overall"]["all"], flush=True)


if __name__ == "__main__":
    main()
