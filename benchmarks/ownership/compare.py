import argparse
import json
import os
from pathlib import Path
import runpy
import sys
from statistics import median

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
source = runpy.run_path(str(HERE / "inputs.py"))
layouts = runpy.run_path(str(HERE.parent / "access/layouts.py"))
bench = layouts["bench"]
base, report, work, require, sha = (bench[k] for k in ("base", "report", "work", "require", "sha"))
OPERATIONS = source["OPERATIONS"]
PROVED = source["PROVED"]
SCHEMA = "pel-ownership-2"


def suite():
    cases = [[1, 0], [7, 1], [8, 0], [9, 1], [257, 0], [257, 1], [257, 2], [257, 3],
             [4096, 0], [4096, 1], [65536, 0], [65536, 1]]
    return dict(library=source["LIBRARY"], widths=OPERATIONS, stable=[], layouts=cases,
                copies={name: [0, 1] for name in OPERATIONS}, modes={lane: "registers" for lane in PROVED})


def settings(quick):
    return dict(quick=quick, builds=1 if quick else 3, rounds=1 if quick else 8, seed=0x50454C68,
                target_ms=1 if quick else 8, stride=16)


def inputs():
    tracked = [*sorted(HERE.glob("*.py")), HERE / "calls.c", HERE / "kernels.c", HERE / "kernels.rs",
               *[HERE.parent / "access" / n for n in ("range-driver.c", "access.h", "compare.py", "layouts.py", "report.py")],
               *[HERE.parent / "native" / n for n in ("machine.py", "floor.c", "suite.py")],
               *[ROOT / "hol" / n for n in ("measure.py", "runbench.py", "runbudget.py", "checkall.py", "benchwork.py")],
               *[ROOT / "hol/clients" / n for n in ("batch.policy", "batch-registers.policy", "handoff.policy")]]
    sources = {k: {n: source["sha"](v) for n, v in source["inputs"](k)[0].items()} for k in PROVED}
    policies = {k: source["sha"](source["registers"](k)) for k in PROVED}
    return dict(files={str(p.relative_to(ROOT)): sha(p) for p in tracked}, sources=sources, policies=policies)


class Comparison(bench["Access"]):
    def __init__(self, args, scratch, data):
        super().__init__(args, scratch, data, data["suite"], {})
        self.kernels = HERE / "kernels"

    def prepare(self):
        sources = dict(driver=report["driver"](self.suite), floor=base["NATIVE"] / "floor.c", calls=HERE / "calls.c")
        self.result["harness"] = {}
        for name, src in sources.items():
            obj = self.out / (name + ".o")
            base["command"](self.cc, *self.sdk, *base["CFLAGS"], "-c", src, "-o", obj)
            self.result["harness"][name] = sha(obj)
        for lane in PROVED:
            self.policy(lane).write_bytes(source["registers"](lane))
            require(sha(self.policy(lane)) == self.result["inputs"]["policies"][lane], "unexpected stack policy")

    def policy(self, lane):
        return self.out / (lane + ".policy")

    def sources(self, lane, app):
        return source["stage"](lane, app)

    def options(self, lane):
        return dict(PEL_OPT=self.suite["modes"][lane])

    def build(self, lane, destination, index):
        super().build(lane, destination, index)
        if not index or lane not in PROVED:
            return
        app = destination / lane
        text = edited(lane)
        (app / "push_all8.pel").write_bytes(text)
        kit = destination / (lane + ".edit")
        label = f"{lane}-edit-{index}"
        cost = self.cost(label, self.tools / "pel", "build", "--lib", app, "--policy", self.policy(lane),
                         "-o", kit, "--jobs", "2", "--json",
                         env={"PEL_CACHE": str(self.work / (lane + "-cache")), **self.options(lane)})
        receipt = json.loads((self.logs / (label + ".log")).read_bytes())
        require(receipt["verified"] and receipt["policy_sha256"] == sha(self.policy(lane)), "unverified edit")
        row = dict(source=source["sha"](text), cost=cost, code=receipt["body_sha256"], proofs=receipt["proof_work"])
        check_edit(lane, row, self.origins[lane])
        self.records[lane].setdefault("edit", []).append(row)

    def reports(self, lane, app, kit, receipt):
        results, roots = {}, []
        owner = lane == "pel"
        for name in OPERATIONS:
            symbol = self.library + "_" + name
            build, = app.glob(f"build/library-1/*/{name}/build")
            roots.append(build)
            code = build / name
            row = json.loads((build / "report.json").read_bytes())
            checked = receipt["exports"][symbol]
            require(row["exact"] and row["shape"] == "function" and row["main_fixed"] is (not owner)
                    and not any(row[k] for k in ("assumptions", "open", "free", "given"))
                    and row["contract_theorem"] == "program_machine_code"
                    and checked["verified"] and row["stack_bytes"] == checked["stack_bytes"]
                    and row["linked_bytes"] == code.stat().st_size
                    and sha(code) == receipt["body_sha256"][symbol] == checked["function_sha256"],
                    "unexpected compiled buffer implementation " + name)
            unique = "pel_main_unique_pel__own_b_kept" if owner else "pel_main_unique_s"
            require(unique in checked["checked_theorems"], "missing prefix theorem")
            bodies = {p.stem: p.stat().st_size for p in sorted(build.glob("*_body.holproof"))}
            require("main_body" in bodies and len(bodies) >= 2, "missing callee proof")
            results[name] = dict(given=[], bytes=row["linked_bytes"], stack=row["stack_bytes"],
                                 proof_bytes=receipt["proof_work"][symbol]["bytes"], code=sha(code), bodies=bodies)
        return results, roots


def edited(lane):
    text = source["inputs"](lane)[0]["push_all8.pel"]
    insertion = b"return n;" if lane == "previous" else b"return;"
    point = text.index(b"{\n") + 2
    return text[:point] + b"    if src.len() == 0 { " + insertion + b" }\n" + text[point:]


def check_edit(lane, row, original):
    bench["budget"]["check_build"](row["cost"])
    symbols = {"handoff_" + key for key in OPERATIONS}
    require(row["source"] == source["sha"](edited(lane)) and row["code"].keys() == row["proofs"].keys() == symbols,
            "incomplete edit")
    for key in OPERATIONS:
        name = "handoff_" + key
        changed = key == "push_all8"
        require(bench["budget"]["digest"](row["code"][name])
                and (original[key]["code"] != row["code"][name]) == changed, "wrong machine code after edit")
        proofs = row["proofs"][name]
        rebuilt, reused = proofs["regenerated"], proofs["reused"]
        expected = {"main_body", "main_code", "main_facts", "program"} if changed else set()
        require(set(rebuilt) == expected and len(set(rebuilt + reused)) == len(rebuilt) + len(reused)
                and set(original[key]["bodies"]) <= set(rebuilt + reused)
                and "main_face" in reused and "main_shape" in reused, "unexpected proof reuse")


def check_runs(row, target):
    runs = row["runs"]
    require(row["calibrated"] > 0 and row["calibration_ns"] >= target * 1000000
            and row["calls"] == len(runs) * row["calibrated"] and len(runs) == 16
            and all(len(run) == 4 and all(type(x) is int and x > 0 for x in run[:3])
                    and run[3] == row["check"] for run in runs)
            and sum(r[0] for r in runs) == row["wall_ns"] and sum(r[1] for r in runs) == row["cpu_ns"]
            and max(r[2] for r in runs) == row["rss_bytes"], "inconsistent process samples")


def wrapper(words):
    length = words.index(0xd65f03c0) + 1
    sequence = []
    registers = list(range(10))
    copies = []
    callee = False
    called = False
    for pc, word in enumerate(words[:length]):
        if word & 0x9f00001f == 0x1000001d:
            offset = ((word >> 5 & 0x7ffff) << 2) | (word >> 29 & 3)
            require(not callee and pc * 4 + offset == 4 * length, "wrong callee address")
            callee = True
            word = 0x1000001d
        if word == 0xd63f03a0:
            require(callee and not called and registers[:5] == list(range(5)), "wrong call arguments")
            called = True
        if callee and not called and word & 0xffe0ffe0 == 0xaa0003e0:
            dest, src = word & 31, word >> 16 & 31
            require(dest < 10 and src < 10 and registers[src] < 5, "wrong argument move")
            registers[dest] = registers[src]
            copies.append([dest, src])
            continue
        sequence.append(word)
    require(called, "missing buffer call")
    return sequence, dict(bytes=length * 4, argument_moves=copies)


def wrappers(output):
    shapes = {}
    costs = {}
    for lane in PROVED:
        rows = costs[lane] = {}
        assembly = (output / (lane + ".asm")).read_text().strip().split("\n\n")
        for name in OPERATIONS:
            symbol = source["LIBRARY"] + "_" + name
            body, = [block.splitlines()[1:] for block in assembly if block.startswith(symbol + ":\n")]
            words = [int(line.split()[1], 16) for line in body]
            shape, rows[name] = wrapper(words)
            require(shapes.setdefault(name, shape) == shape, "buffer call differs beyond argument moves")
    return costs


def check_origins(data, lane):
    receipt = data["receipts"][lane]
    policy = json.loads(source["registers"](lane))
    require(receipt["verified"] is True and all(receipt[k] == policy[k] for k in ("format", "abi", "name")),
            "wrong library ABI")
    model = max(item["shared_model_proofs"] for item in receipt["exports"].values())
    require(model > 0 and sum(item["shared_model_proofs"] == 0 for item in receipt["exports"].values()) == 1,
            "wrong shared model accounting")
    for name, width in OPERATIONS.items():
        symbol = source["LIBRARY"] + "_" + name
        entry = policy["exports"][symbol]
        item = receipt["exports"][symbol]
        origin = data["origins"][lane][name]
        generic = source["EXAMPLES"][lane][2] + "__pel_u" + str(8 * width)
        proofs = {f"{f}_{role}" for f in (generic, "main") for role in ("body", "code", "face", "facts", "shape")}
        proofs.update(["vocab_digits", "program"])
        require(item["verified"] is True and item["target"] == entry["format"]
                and item["stack_bytes"] == entry["stack_bytes"]
                and item["policy_sha256"] == source["sha"](source["encode"](entry))
                and sorted(item["checked_theorems"]) == sorted(entry["theorem_sha256"])
                and item["shared_model_proofs"] in (0, model) and item["proofs"] - model == len(proofs) - 1,
                "wrong policy for " + symbol)
        sizes = origin["bodies"]
        require(set(sizes) == {"main_body", generic + "_body"}
                and all(type(n) is int and n > 0 for n in sizes.values())
                and type(origin["proof_bytes"]) is int and sum(sizes.values()) < origin["proof_bytes"],
                "wrong proof sizes for " + symbol)
        for edit in data["builds"][lane]["edit"]:
            row = edit["proofs"][symbol]
            require(set(row["regenerated"] + row["reused"]) == proofs and type(row["bytes"]) is int
                    and row["bytes"] > sizes[generic + "_body"]
                    and (row["bytes"] == origin["proof_bytes"] or row["regenerated"]),
                    "missing proof work after edit")


def summary(data):
    result = report["summarize"](data)
    for lane in PROVED:
        records = [e["cost"] for e in data["builds"][lane]["edit"]]
        result["build"][lane]["edit"] = {key: median(r[key] for r in records) for key in bench["budget"]["COSTS"]}
    return result


def validate(output, data):
    cfg = data["config"]
    require(data["schema"] == SCHEMA and data["suite"] == suite() and data["inputs"] == inputs()
            and type(cfg["quick"]) is bool and cfg == settings(cfg["quick"]), "different measurement inputs")
    require(len(data["rounds"]) == cfg["rounds"], "incomplete rounds")
    for batch, expected in zip(data["rounds"], report["plan"](data["suite"], cfg), strict=True):
        for row, job in zip(batch, expected, strict=True):
            report["check_sample"](data["suite"], cfg, row, *job)
            for sample in row["rows"].values():
                check_runs(sample, cfg["target_ms"])
    layouts["validate"](data)
    require(tuple(data["host"]["cflags"]) == base["CFLAGS"] and tuple(data["host"]["rustflags"]) == base["RFLAGS"]
            and data["host"]["machine"] == "arm64" and data["host"]["system"] == "Darwin"
            and set(data["receipts"]) == set(data["origins"]) == set(PROVED)
            and set(data["images"]) == set(data["builds"]) == set(report["LANES"]), "wrong build matrix")
    budget = bench["budget"]
    budget["check_idle"](data, cfg["rounds"], builds=cfg["builds"] + 1, replay=not cfg["quick"])
    require(data["harness"].keys() == {"driver", "calls", "floor"}
            and all(budget["digest"](v) for v in data["harness"].values())
            and data["host"]["tools"].keys() == {"pel", "pel-prover", "pel-check", "pel-verify", "rustc", "clang", "llvm-objdump"}
            and all(budget["digest"](v) for v in data["host"]["tools"].values())
            and data["host"]["checkers"] == {k: sha(ROOT / "hol" / k) for k in ("check.py", "checkall.py", "guard.py")},
            "different harness or independent checker")
    for lane in PROVED:
        edits = data["builds"][lane]["edit"]
        require(len(edits) == cfg["builds"], "missing edit timings")
        for edit in edits:
            check_edit(lane, edit, data["origins"][lane])
        require(all(e["code"] == edits[0]["code"] and e["proofs"] == edits[0]["proofs"] for e in edits),
                "unstable edit results")
        check_origins(data, lane)
    for lane in report["LANES"]:
        policy = data["inputs"]["policies"].get(lane)
        report["check_image"](output, dict(data, inputs=dict(policy=policy)), lane)
    require(data["wrappers"] == wrappers(output), "different wrapper costs")
    if not cfg["quick"]:
        budget["check_build"](data["crosscheck"]["cost"])
        base["check_replay"]("ownership", data["crosscheck"]["replay"], "all")
    require(data["summary"] == summary(data), "different ownership summary")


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
    cfg = settings(args.quick)
    data = dict(schema=SCHEMA, passed=False, config=cfg, suite=suite(), inputs=inputs())
    path = args.output / "result.json"
    with base["partial_result"](path, data, idle):
        with work["workspace"](args.output, data, not args.keep_work) as scratch:
            run = Comparison(args, scratch, data)
            run.run(cfg["builds"], args.quick, idle)
            layouts["samples"](run, data, idle)
        idle.record(data)
        data["wrappers"] = wrappers(args.output)
        data["summary"] = summary(data)
        validate(args.output, data)
        data["passed"] = True
        base["write"](path, data)
        print(data["summary"]["overall"]["all"], flush=True)


if __name__ == "__main__":
    main()
