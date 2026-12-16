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
PROVED = report["PROVED"]
OPERATIONS = {op + name: width for name, width in (("value", 2), ("kind", 1), ("id", 4)) for op in ("get_", "set_")}
SCHEMA = "pel-nested-1"


def suite(comparison):
    require(comparison in {"values", "windows"}, "unknown comparison")
    modes = {"previous": "registers" if comparison == "values" else "values", "pel": "values"}
    return dict(library="nested", widths=OPERATIONS, comparison=comparison, modes=modes,
                stable=list(OPERATIONS) if comparison == "windows" else ["get_kind", "set_kind"],
                identical=comparison == "windows", layouts=[[1, index] for index in range(4)])


def plain(comparison, lane):
    return comparison == "windows" and lane == "previous"


def policy(comparison, lane):
    return HERE / "plain.policy" if plain(comparison, lane) else ROOT / "hol/clients/nested.policy"


def sources(comparison, lane):
    root = ROOT / "examples/nested"
    files = {n: (root / n).read_bytes() for n in ["pel.toml", "storage.peli", "pel.lib.json",
                                                 *(op + ".pel" for op in OPERATIONS)]}
    manifest = json.loads(files["pel.lib.json"])
    require(set(OPERATIONS) == set(manifest["exports"]) == manifest["read_windows"].keys(), "incomplete nested exports")
    if plain(comparison, lane):
        del manifest["read_windows"]
        files["pel.lib.json"] = (json.dumps(manifest, indent=2) + "\n").encode()
    return files


def inputs(comparison):
    tracked = [*(HERE / n for n in ("compare.py", "nested.h", "kernels.c", "kernels.rs", "calls.c")),
               HERE.parent / "ownership/compare.py",
               *(HERE.parent / "access" / n for n in ("range-driver.c", "access.h", "compare.py", "layouts.py", "report.py")),
               *(HERE.parent / "native" / n for n in ("machine.py", "suite.py", "floor.c")),
               *(ROOT / "hol" / n for n in ("runbench.py", "runbudget.py", "benchwork.py", "measure.py", "checkall.py"))]
    return dict(files={str(p.relative_to(ROOT)): sha(p) for p in tracked},
                sources={k: {n: hashlib.sha256(v).hexdigest() for n, v in sources(comparison, k).items()} for k in PROVED},
                policies={k: sha(policy(comparison, k)) for k in PROVED})


class Comparison(bench["Access"]):
    def __init__(self, args, scratch, data):
        super().__init__(args, scratch, data, data["suite"], {})
        self.kernels = HERE / "kernels"

    def prepare(self):
        harness = self.result["harness"] = {}
        parts = dict(driver=report["driver"](self.suite), floor=base["NATIVE"] / "floor.c", calls=HERE / "calls.c")
        for name, src in parts.items():
            obj = self.out / (name + ".o")
            bench["command"](self.cc, *self.sdk, *base["CFLAGS"], "-c", src, "-o", obj)
            harness[name] = sha(obj)

    def sources(self, lane, app):
        self.files = sources(self.suite["comparison"], lane)
        return super().sources(lane, app)

    def options(self, lane):
        return {"PEL_OPT": self.suite["modes"][lane]}

    def policy(self, lane):
        return policy(self.suite["comparison"], lane)

    def reports(self, lane, app, kit, receipt):
        require(sha(kit / "nested.h") == sha(HERE / "nested.h"), "different nested ABI")
        return base["project_reports"](app, lane, receipt, library=self.library, names=OPERATIONS)


def check_windows(data):
    plain, guarded = (json.loads(policy("windows", k).read_bytes()) for k in PROVED)
    require(plain == dict(guarded, exports=plain["exports"]) and plain["abi"] == "arm64-registers-1"
            and plain["exports"].keys() == guarded["exports"].keys() == {"nested_" + n for n in OPERATIONS},
            "different exported interfaces")
    reads = {"program_read_code", "program_read_window"}
    for symbol, entry in guarded["exports"].items():
        old = plain["exports"][symbol]
        require(entry["read_window"] and "read_window" not in old
                and entry["theorem_sha256"].keys() == old["theorem_sha256"].keys() | reads
                and all(entry["theorem_sha256"][k] == v for k, v in old["theorem_sha256"].items())
                and entry == dict(old, **{k: entry[k] for k in ("theorem_sha256", "model_sha256", "definitions_sha256", "read_window")}),
                "different public contract " + symbol)
        for lane in PROVED:
            expected = old if lane == "previous" and data["suite"]["comparison"] == "windows" else entry
            receipt = data["receipts"][lane]
            require(all(receipt[k] == guarded[k] for k in ("format", "abi", "name"))
                    and set(receipt["exports"][symbol]["checked_theorems"]) == expected["theorem_sha256"].keys(),
                    "incomplete receiver checks for " + symbol)
    for name in OPERATIONS:
        key = "nested_" + name
        before, after = (data["receipts"][k]["body_sha256"][key] for k in PROVED)
        stable = name in data["suite"]["stable"]
        require(stable == (before == after), "wrong machine code group " + name)
        if not stable:
            require(data["origins"]["pel"][name]["bytes"] < data["origins"]["previous"][name]["bytes"],
                    "expected shorter code " + name)


def validate(output, data):
    comparison = data["suite"]["comparison"]
    cfg = data["config"]
    require(data["schema"] == SCHEMA and data["suite"] == suite(comparison) and data["inputs"] == inputs(comparison)
            and type(cfg["quick"]) is bool and cfg == common["settings"](cfg["quick"]), "wrong comparison inputs")
    for batch, jobs in zip(data["rounds"], report["plan"](data["suite"], cfg), strict=True):
        for row, job in zip(batch, jobs, strict=True):
            report["check_sample"](data["suite"], cfg, row, *job)
            for sample in row["rows"].values():
                common["check_runs"](sample, cfg["target_ms"])
    layouts["validate"](data)
    host = data["host"]
    require(tuple(host["cflags"]) == base["CFLAGS"] and tuple(host["rustflags"]) == base["RFLAGS"]
            and host["machine"] == "arm64" and host["system"] == "Darwin"
            and set(data["receipts"]) == set(data["origins"]) == set(PROVED)
            and set(data["images"]) == set(data["builds"]) == set(report["LANES"]), "wrong build matrix")
    budget["check_idle"](data, cfg["rounds"], builds=cfg["builds"] + 1, replay=not cfg["quick"])
    require(data["harness"].keys() == {"driver", "calls", "floor"}
            and len(set(data["harness"].values())) == 3 and all(budget["digest"](v) for v in data["harness"].values())
            and len({data["images"][k]["dispatcher_bytes"] for k in report["LANES"]}) == 1
            and host["tools"].keys() == {"pel", "pel-prover", "pel-check", "pel-verify", "rustc", "clang", "llvm-objdump"}
            and all(budget["digest"](v) for v in host["tools"].values())
            and host["checkers"] == {k: sha(ROOT / "hol" / k) for k in ("check.py", "checkall.py", "guard.py")},
            "wrong callers or checker")
    check_windows(data)
    for lane in report["LANES"]:
        selected = data["inputs"]["policies"].get(lane)
        report["check_image"](output, dict(data, inputs=dict(policy=selected)), lane)
    if not cfg["quick"]:
        budget["check_build"](data["crosscheck"]["cost"])
        base["check_replay"]("nested", data["crosscheck"]["replay"], "all")
    require(data["summary"] == report["summarize"](data), "incorrect benchmark summary")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("--bin", type=Path, required=True)
    parser.add_argument("--compare", choices=["values", "windows"], default="values")
    parser.add_argument("--quick", action="store_true")
    parser.add_argument("--keep-work", action="store_true")
    args, idle = work["options"](parser)
    args.output, args.bin = args.output.resolve(), args.bin.resolve()
    require(sys.platform == "darwin" and os.uname().machine == "arm64", "requires ARM64 macOS")
    args.output.mkdir(parents=True)
    cfg = common["settings"](args.quick)
    data = dict(schema=SCHEMA, passed=False, config=cfg, suite=suite(args.compare), inputs=inputs(args.compare))
    path = args.output / "result.json"
    with base["partial_result"](path, data, idle):
        with work["workspace"](args.output, data, not args.keep_work) as scratch:
            run = Comparison(args, scratch, data)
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
