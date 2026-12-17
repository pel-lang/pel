import hashlib
import json
import os
from pathlib import Path
import runpy
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
common = runpy.run_path(str(HERE / "ownership/compare.py"))
bench, base, report, work, layouts = (common[k] for k in ("bench", "base", "report", "work", "layouts"))
require, sha, budget = (bench[k] for k in ("require", "sha", "budget"))
PROVED = report["PROVED"]

def inventory(driver, project, policy, folder, library, extra=()):
    tracked = [Path(driver).resolve(), Path(__file__).resolve(),
               *(folder / f for f in ("calls.c", "kernels.c", "kernels.rs", library + ".h")),
               HERE / "ownership/compare.py",
               *(HERE / "access" / n for n in ("range-driver.c", "access.h", "compare.py", "layouts.py", "report.py")),
               *(HERE / "native" / n for n in ("machine.py", "suite.py", "floor.c")),
               *(ROOT / "hol" / n for n in ("runbench.py", "runbudget.py", "benchwork.py", "measure.py", "checkall.py")),
               *extra]
    return dict(files={str(p.relative_to(ROOT)): sha(p) for p in tracked},
                sources={k: {n: hashlib.sha256(v).hexdigest() for n, v in project.items()} for k in PROVED},
                policies={k: sha(policy) for k in PROVED})


class Comparison(bench["Access"]):
    def __init__(self, args, scratch, data, folder, project, policy):
        super().__init__(args, scratch, data, data["suite"], project)
        self.headers = folder
        self.approval = policy
        self.kernels = folder / ("informed" if self.suite.get("native") == "informed" else "kernels")

    def prepare(self):
        harness = self.result["harness"] = {}
        parts = dict(driver=report["driver"](self.suite), floor=base["NATIVE"] / "floor.c", calls=self.headers / "calls.c")
        for name, src in parts.items():
            obj = self.out / (name + ".o")
            bench["command"](self.cc, *self.sdk, *base["CFLAGS"], "-c", src, "-o", obj)
            harness[name] = sha(obj)

    def options(self, lane):
        return {"PEL_OPT": self.suite["modes"][lane], "PEL_FACTS": self.suite["facts"][lane]}

    def policy(self, lane):
        return self.approval

    def reports(self, lane, app, kit, receipt):
        require(sha(kit / (self.library + ".h")) == sha(self.headers / (self.library + ".h")), "different host ABI")
        return base["project_reports"](app, lane, receipt, library=self.library, names=self.suite["widths"])


def check_facts(data, policy, proof_counts):
    library = data["suite"]["library"]
    expected = json.loads(policy.read_bytes())
    require(expected["abi"] == "arm64-registers-1" and expected["name"] == library
            and expected["exports"].keys() == {library + "_" + n for n in data["suite"]["widths"]}, "wrong export set")
    previous, pel = (data["receipts"][k] for k in PROVED)
    require(all(receipt["exports"].keys() == expected["exports"].keys() and receipt["verified"] is True
                and all(receipt[k] == expected[k] for k in ("format", "abi", "name")) for receipt in (previous, pel)),
            "different guided interfaces")
    for lane, count in zip(PROVED, proof_counts, strict=True):
        build = data["builds"][lane]
        require(all(sample["project_proofs"] == dict(regenerated=count, reused=0) for sample in [build["first"], *build["clean"]])
                and all(sample["project_proofs"] == dict(reused=count, regenerated=0) for sample in build["unchanged"]),
                "unexpected input proof reuse " + lane)
    for symbol, item in expected["exports"].items():
        name = symbol.removeprefix(library + "_")
        require(all(set(receipt["exports"][symbol]["checked_theorems"]) == item["theorem_sha256"].keys()
                    and receipt["exports"][symbol]["stack_bytes"] == item["stack_bytes"] == 0
                    for receipt in (previous, pel))
                and all(data["origins"][k][name]["stack"] == 0 for k in PROVED),
                "wrong checked interface " + symbol)
        stable = name in data["suite"]["stable"]
        require((previous["body_sha256"][symbol] == pel["body_sha256"][symbol]) == stable,
                "unexpected guidance effect " + symbol)


def validate(output, data, schema, expected, inputs, policy, proof_counts):
    cfg = data["config"]
    require(data["schema"] == schema and data["suite"] == expected and data["inputs"] == inputs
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
    check_facts(data, policy, proof_counts)
    for lane in report["LANES"]:
        selected = data["inputs"]["policies"].get(lane)
        report["check_image"](output, dict(data, inputs=dict(policy=selected)), lane)
    if not cfg["quick"]:
        budget["check_build"](data["crosscheck"]["cost"])
        base["check_replay"](expected["library"], data["crosscheck"]["replay"], "all")
    require(data["summary"] == report["summarize"](data), "incorrect benchmark summary")


def run(parser, schema, suite, inputs, folder, project, policy, check):
    parser.add_argument("output", type=Path)
    parser.add_argument("--bin", type=Path, required=True)
    parser.add_argument("--quick", action="store_true")
    parser.add_argument("--keep-work", action="store_true")
    args, idle = work["options"](parser)
    args.output, args.bin = args.output.resolve(), args.bin.resolve()
    require(sys.platform == "darwin" and os.uname().machine == "arm64", "requires ARM64 macOS")
    args.output.mkdir(parents=True)
    cfg = common["settings"](args.quick)
    data = dict(schema=schema, passed=False, config=cfg, suite=suite(args), inputs=inputs(args))
    path = args.output / "result.json"
    with base["partial_result"](path, data, idle):
        with work["workspace"](args.output, data, not args.keep_work) as scratch:
            run = Comparison(args, scratch, data, folder(args), project(args), policy(args))
            run.run(cfg["builds"], args.quick, idle)
            layouts["samples"](run, data, idle)
        idle.record(data)
        data["summary"] = report["summarize"](data)
        check(args.output, data)
        data["passed"] = True
        base["write"](path, data)
        print(data["summary"]["overall"]["all"], flush=True)
