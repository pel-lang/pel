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
OPERATIONS = dict(count=2, select=2, set_count=2, code=1, status=1, assign=4)
SCHEMA = "pel-variants-1"


def suite():
    return dict(library="variants", widths=OPERATIONS, modes={k: "values" for k in PROVED},
                stable=list(OPERATIONS), identical=True, layouts=[[1, index] for index in range(4)])


def policy(lane):
    return HERE / "plain.policy" if lane == "previous" else ROOT / "hol/clients/variants.policy"


def sources(lane):
    root = ROOT / "examples/variants"
    files = {n: (root / n).read_bytes() for n in ["pel.toml", "storage.peli", "pel.lib.json",
                                                 *(op + ".pel" for op in OPERATIONS)]}
    manifest = json.loads(files["pel.lib.json"])
    require(set(OPERATIONS) == set(manifest["exports"]) == manifest["read_windows"].keys(), "incomplete variants exports")
    if lane == "previous":
        del manifest["read_windows"]
        files["pel.lib.json"] = (json.dumps(manifest, indent=2) + "\n").encode()
    return files


def inputs():
    tracked = [*(HERE / n for n in ("compare.py", "variants.h", "kernels.c", "kernels.rs", "calls.c")),
               HERE.parent / "ownership/compare.py",
               *(HERE.parent / "access" / n for n in ("range-driver.c", "access.h", "compare.py", "layouts.py", "report.py")),
               *(HERE.parent / "native" / n for n in ("machine.py", "suite.py", "floor.c")),
               *(ROOT / "hol" / n for n in ("runbench.py", "runbudget.py", "benchwork.py", "measure.py", "checkall.py"))]
    return dict(files={str(p.relative_to(ROOT)): sha(p) for p in tracked},
                sources={k: {n: hashlib.sha256(v).hexdigest() for n, v in sources(k).items()} for k in PROVED},
                policies={k: sha(policy(k)) for k in PROVED})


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
        self.files = sources(lane)
        return super().sources(lane, app)

    def options(self, lane):
        return {"PEL_OPT": self.suite["modes"][lane]}

    def policy(self, lane):
        return policy(lane)

    def reports(self, lane, app, kit, receipt):
        require(sha(kit / "variants.h") == sha(HERE / "variants.h"), "different variants ABI")
        return base["project_reports"](app, lane, receipt, library=self.library, names=OPERATIONS)


def check_windows(data):
    plain, guarded = (json.loads(policy(k).read_bytes()) for k in PROVED)
    require(plain == dict(guarded, exports=plain["exports"]) and plain["abi"] == "arm64-registers-1"
            and plain["exports"].keys() == guarded["exports"].keys() == {"variants_" + n for n in OPERATIONS},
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
            expected = old if lane == "previous" else entry
            receipt = data["receipts"][lane]
            require(all(receipt[k] == guarded[k] for k in ("format", "abi", "name"))
                    and set(receipt["exports"][symbol]["checked_theorems"]) == expected["theorem_sha256"].keys(),
                    "incomplete receiver checks for " + symbol)
    before, after = (data["receipts"][k] for k in PROVED)
    require(before["body_sha256"] == after["body_sha256"] and
            data["images"]["previous"]["functions"] == data["images"]["pel"]["functions"],
            "read permissions changed executable code")


def validate(output, data):
    cfg = data["config"]
    require(data["schema"] == SCHEMA and data["suite"] == suite() and data["inputs"] == inputs()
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
        base["check_replay"]("variants", data["crosscheck"]["replay"], "all")
    require(data["summary"] == report["summarize"](data), "incorrect benchmark summary")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("--bin", type=Path, required=True)
    parser.add_argument("--quick", action="store_true")
    parser.add_argument("--keep-work", action="store_true")
    args, idle = work["options"](parser)
    args.output, args.bin = args.output.resolve(), args.bin.resolve()
    require(sys.platform == "darwin" and os.uname().machine == "arm64", "requires ARM64 macOS")
    args.output.mkdir(parents=True)
    cfg = common["settings"](args.quick)
    data = dict(schema=SCHEMA, passed=False, config=cfg, suite=suite(), inputs=inputs())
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
