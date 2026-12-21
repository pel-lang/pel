import argparse
import hashlib
import json
import os
from pathlib import Path
import runpy
import sys
import tempfile


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
ownership = runpy.run_path(str(HERE.parent / "ownership/compare.py"))
bench, base, report, work, layouts = (ownership[k] for k in ("bench", "base", "report", "work", "layouts"))
budget, require, sha = (bench[k] for k in ("budget", "require", "sha"))
PROVED = report["PROVED"]
OPERATIONS = {"line_extend": 1, "history_extend": 8}
SCHEMA = "pel-records-1"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def encoded(value):
    return (json.dumps(value, indent=2, ensure_ascii=False) + "\n").encode()


def suite():
    return dict(ownership["suite"](), library="fields", widths=OPERATIONS, copies={n: [0, 1] for n in OPERATIONS})


def sources(lane):
    path = ROOT / "examples" / ("handoff" if lane == "previous" else "owner_fields")
    files = {x: (path / x).read_bytes() for x in ("push_all.pel", "pel.toml")}
    manifest = json.loads((path / "pel.lib.json").read_bytes())
    for name, width in OPERATIONS.items():
        symbol = f"push_all{width * 8}" if lane == "previous" else name
        require(symbol in manifest["exports"], "missing owner source " + symbol)
        files[name + ".pel"] = (path / (symbol + ".pel")).read_bytes().replace(b"fn " + symbol.encode() + b"(", b"fn " + name.encode() + b"(")
    files["pel.lib.json"] = encoded(dict(manifest, name="fields", exports=list(OPERATIONS)))
    return files


def policy_for(lane):
    if lane == "previous":
        policy = json.loads(ownership["source"]["registers"]("pel"))
        return encoded(dict(policy, name="fields", exports={"fields_" + n: policy["exports"][f"handoff_push_all{w * 8}"]
                                                            for n, w in sorted(OPERATIONS.items())}))
    result = (HERE / "fields-registers.policy").read_bytes()
    p = json.loads(result)
    reference = json.loads((ROOT / "hol/clients/fields.policy").read_bytes())
    require(encoded(p) == result and set(p["exports"]) == {"fields_" + x for x in OPERATIONS}, "unexpected register policy")
    for name, claim in p["exports"].items():
        prev = reference["exports"][name]
        require(all(claim[k] == prev[k] for k in ("format", "output", "parameters", "records", "model_sha256", "axioms")),
                "calling convention changed in " + name)
    return result


def inputs():
    tracked = [*(HERE / p for p in ("compare.py", "fields.h", "calls.c", "kernels.c", "kernels.rs", "fields-registers.policy")),
               ROOT / "hol/clients/fields.policy", *(ROOT / k for k in ownership["inputs"]()["files"])]
    source_hash = {k: {n: digest(v) for n, v in sources(k).items()} for k in PROVED}
    return dict(files={str(p.relative_to(ROOT)): sha(p) for p in tracked}, sources=source_hash,
                policies={k: digest(policy_for(k)) for k in PROVED})


def edited(lane):
    text = sources(lane)["line_extend.pel"]
    pos = text.index(b"{\n") + 2
    early = b"return;" if lane == "previous" else b"return x.text.len();"
    return text[:pos] + b"    if src.len() == 0 { " + early + b" }\n" + text[pos:]


class Comparison(bench["Access"]):
    def __init__(self, args, scratch, data):
        super().__init__(args, scratch, data, data["suite"], {})
        self.kernels = HERE / "kernels"

    def prepare(self):
        harness = self.result["harness"] = {}
        sources = dict(driver=report["driver"](self.suite), floor=base["NATIVE"] / "floor.c",
                       calls=HERE / "calls.c", registers=HERE / "calls.c")
        for name, src in sources.items():
            obj = self.out / (name + ".o")
            flags = ["-DREGISTER_ABI"] if name == "registers" else []
            base["command"](self.cc, *self.sdk, *base["CFLAGS"], *flags, "-c", src, "-o", obj)
            harness[name] = sha(obj)
        for lane in PROVED:
            self.policy(lane).write_bytes(policy_for(lane))

    def policy(self, lane):
        return self.out / (lane + ".policy")

    def sources(self, lane, app):
        app.mkdir()
        files = sources(lane)
        for name, text in files.items():
            (app / name).write_bytes(text)
        return {k: sha(app / k) for k in files}

    def options(self, lane):
        return dict(PEL_OPT=self.suite["modes"][lane])

    def link(self, lane, *args):
        self.drivers = ("driver", "floor", "registers" if lane == "previous" else "calls")
        return super().link(lane, *args)

    def reports(self, lane, app, kit, receipt):
        origins, roots = {}, []
        for name in OPERATIONS:
            symbol = "fields_" + name
            build, = app.glob(f"build/library-1/*/{name}/build")
            roots.append(build)
            image = build / name
            data = json.loads((build / "report.json").read_bytes())
            entry = "buffer_machine_code" if lane == "pel" else "program_machine_code"
            require(data["exact"] and data["shape"] == "function" and data["contract_theorem"] == entry
                    and not any(data[k] for k in ("assumptions", "open", "free", "given", "main_fixed"))
                    and entry in receipt["exports"][symbol]["checked_theorems"]
                    and image.stat().st_size == data["linked_bytes"] and sha(image) == receipt["body_sha256"][symbol],
                    "unexpected record code " + name)
            bodies = {p.stem: p.stat().st_size for p in sorted(build.glob("*_body.holproof"))}
            origins[name] = dict(given=[], bytes=data["linked_bytes"], stack=data["stack_bytes"],
                                 proof_bytes=receipt["proof_work"][symbol]["bytes"], code=sha(image), bodies=bodies)
        return origins, roots

    def build(self, lane, dest, index):
        super().build(lane, dest, index)
        if index and lane in PROVED:
            app = dest / lane
            text = edited(lane)
            (app / "line_extend.pel").write_bytes(text)
            label = f"{lane}-edit-{index}"
            cost = self.cost(label, self.tools / "pel", "build", "--lib", app, "--policy", self.policy(lane),
                             "-o", dest / (lane + ".edit"), "--jobs", "2", "--json",
                             env={"PEL_CACHE": str(self.work / (lane + "-cache")), **self.options(lane)})
            receipt = json.loads((self.logs / (label + ".log")).read_bytes())
            require(receipt["verified"] and receipt["policy_sha256"] == sha(self.policy(lane)), "unverified edit")
            row = dict(source=digest(text), cost=cost, code=receipt["body_sha256"], proofs=receipt["proof_work"])
            self.records[lane].setdefault("edit", []).append(row)

    def run(self, builds, quick, idle):
        self.prepare()
        idle.before("build-0")
        for lane in self.lanes:
            self.build(lane, self.out, 0)
        require(len({self.images[k]["dispatcher_bytes"] for k in ("c", "rust", "pel")}) == 1,
                "record callers use different dispatchers")
        for i in range(1, builds + 1):
            idle.before(f"build-{i}")
            with tempfile.TemporaryDirectory(dir=self.work) as tmp:
                pivot = i % len(self.lanes)
                for lane in self.lanes[pivot:] + self.lanes[:pivot]:
                    self.build(lane, Path(tmp), i)
        if not quick:
            idle.before("replay")
            images = []
            for folder in self.root_proofs:
                lane = folder.parents[4].name
                require(lane in PROVED, "unknown proof root")
                constant = "buffer_machine" if lane == "pel" else "program_machine"
                images.extend(["--image", folder / "program.holproof", constant, folder / folder.parent.name])
            cost = self.cost("checkall", sys.executable, "-IB", ROOT / "hol/checkall.py",
                             "--go", self.tools / "pel-check", "--py", "all", "--jobs", "2",
                             "--log", self.out / "crosscheck", *images, *self.root_proofs)
            summary = (self.logs / "checkall.log").read_text().strip().splitlines()[-1]
            base["check_replay"]("fields", summary, "all")
            self.result["crosscheck"] = dict(replay=summary, cost=cost)


def costs(output):
    result, bodies = {}, {}
    for lane in PROVED:
        stats = result[lane] = {}
        blocks = (output / (lane + ".asm")).read_text().strip().split("\n\n")
        for name in OPERATIONS:
            block, = [b for b in blocks if b.startswith("fields_" + name + ":")]
            lines = [line.split() for line in block.splitlines()[1:]]
            words = [int(l[1], 16) for l in lines]
            size = words.index(0xd65f03c0) + 1
            code = words[:size]
            break_at = next(i for i, w in enumerate(code) if w & 0xffc003ff == 0xd10003ff)
            callee = b"".join(w.to_bytes(4, "little") for w in words[size:])
            require(callee and bodies.setdefault(name, callee) == callee and code.count(0xd63f03a0) == 1,
                    "different shared buffer body " + name)
            ops = [l[2] for l in lines[:size]]
            require(not any(x in ("b", "br", "cbz", "cbnz", "tbz", "tbnz") or x.startswith("b.") for x in ops),
                    "expected one straight-line caller")
            stats[name] = dict(entry_bytes=4 * break_at, caller_instructions=size, moves=ops.count("mov"),
                               loads=ops.count("ldr"), stores=ops.count("str"), callee_sha256=digest(callee),
                               callee_bytes=len(callee))
    return result


def check_sources(lane, data):
    receipt = data["receipts"][lane]
    policy = json.loads(policy_for(lane))
    require(receipt["verified"] is True and all(receipt[k] == policy[k] for k in ("format", "abi", "name"))
            and policy["abi"] == ("arm64-records-1" if lane == "pel" else "arm64-registers-1"), "wrong owner API")
    edits = data["builds"][lane]["edit"]
    require(len(edits) == data["config"]["builds"], "missing edit")
    for edit in edits:
        budget["check_build"](edit["cost"])
        require(edit["source"] == digest(edited(lane)) and edit["code"].keys() == edit["proofs"].keys() == policy["exports"].keys()
                and edit["code"] == edits[0]["code"] and edit["proofs"] == edits[0]["proofs"], "inconsistent edit")
    model = max(item["shared_model_proofs"] for item in receipt["exports"].values())
    require(model > 0 and sum(i["shared_model_proofs"] == 0 for i in receipt["exports"].values()) == 1,
            "unexpected trace sharing")
    for name, width in OPERATIONS.items():
        symbol = "fields_" + name
        entry = policy["exports"][symbol]
        item = receipt["exports"][symbol]
        origin = data["origins"][lane][name]
        generic = "push_all__pel_u" + str(8 * width)
        all_files = {f"{unit}_{part}" for unit in (generic, "main") for part in ("body", "code", "face", "facts", "shape")}
        all_files.update(["vocab_digits", "program"])
        require(item["verified"] is True and item["target"] == entry["format"] and item["stack_bytes"] == entry["stack_bytes"]
                and item["policy_sha256"] == digest(encoded(entry)) and sorted(item["checked_theorems"]) == sorted(entry["theorem_sha256"])
                and item["shared_model_proofs"] in (0, model) and item["proofs"] - model == len(all_files) - 1
                and ("buffer_machine_code" in item["checked_theorems"]) == (lane == "pel"), "unproved entry " + symbol)
        bodies = origin["bodies"]
        require(bodies.keys() == {"main_body", generic + "_body"} and all(type(n) is int and n > 0 for n in bodies.values())
                and type(origin["proof_bytes"]) is int and sum(bodies.values()) < origin["proof_bytes"], "missing proof bytes")
        for edit in edits:
            row = edit["proofs"][symbol]
            changed = name == "line_extend"
            regenerated = {"main_body", "main_code", "main_facts", "program"} if changed else set()
            require(budget["digest"](edit["code"][symbol]) and (edit["code"][symbol] != origin["code"]) == changed
                    and set(row["regenerated"]) == regenerated and set(row["reused"]) == all_files - regenerated
                    and len(row["regenerated"] + row["reused"]) == len(all_files) and row["bytes"] > bodies[generic + "_body"]
                    and (changed or row["bytes"] == origin["proof_bytes"]), "wrong edit reuse for " + name)


def validate(output, data):
    cfg = data["config"]
    require(data["schema"] == SCHEMA and data["suite"] == suite() and data["inputs"] == inputs()
            and type(cfg["quick"]) is bool and cfg == ownership["settings"](cfg["quick"]), "wrong comparison inputs")
    for batch, jobs in zip(data["rounds"], report["plan"](data["suite"], cfg), strict=True):
        for row, job in zip(batch, jobs, strict=True):
            report["check_sample"](data["suite"], cfg, row, *job)
            for sample in row["rows"].values():
                ownership["check_runs"](sample, cfg["target_ms"])
    layouts["validate"](data)
    host = data["host"]
    require(tuple(host["cflags"]) == base["CFLAGS"] and tuple(host["rustflags"]) == base["RFLAGS"]
            and host["machine"] == "arm64" and host["system"] == "Darwin"
            and set(data["receipts"]) == set(data["origins"]) == set(PROVED)
            and set(data["images"]) == set(data["builds"]) == set(report["LANES"]), "wrong build matrix")
    budget["check_idle"](data, cfg["rounds"], builds=cfg["builds"] + 1, replay=not cfg["quick"])
    require(data["harness"].keys() == {"driver", "calls", "registers", "floor"}
            and len(set(data["harness"].values())) == 4 and all(budget["digest"](v) for v in data["harness"].values())
            and len({data["images"][k]["dispatcher_bytes"] for k in ("c", "rust", "pel")}) == 1
            and host["tools"].keys() == {"pel", "pel-prover", "pel-check", "pel-verify", "rustc", "clang", "llvm-objdump"}
            and all(budget["digest"](v) for v in host["tools"].values())
            and host["checkers"] == {k: sha(ROOT / "hol" / k) for k in ("check.py", "checkall.py", "guard.py")},
            "wrong callers or checker")
    for lane in PROVED:
        check_sources(lane, data)
    for lane in report["LANES"]:
        policy = data["inputs"]["policies"].get(lane)
        report["check_image"](output, dict(data, inputs=dict(policy=policy)), lane)
    require(data["callers"] == costs(output), "unexpected calling costs")
    if not cfg["quick"]:
        budget["check_build"](data["crosscheck"]["cost"])
        base["check_replay"]("fields", data["crosscheck"]["replay"], "all")
    require(data["summary"] == ownership["summary"](data), "incorrect benchmark summary")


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
    cfg = ownership["settings"](args.quick)
    data = dict(schema=SCHEMA, passed=False, config=cfg, suite=suite(), inputs=inputs())
    path = args.output / "result.json"
    with base["partial_result"](path, data, idle):
        with work["workspace"](args.output, data, not args.keep_work) as scratch:
            run = Comparison(args, scratch, data)
            run.run(cfg["builds"], args.quick, idle)
            layouts["samples"](run, data, idle)
        idle.record(data)
        data["callers"] = costs(args.output)
        data["summary"] = ownership["summary"](data)
        validate(args.output, data)
        data["passed"] = True
        base["write"](path, data)
        print(data["summary"]["overall"]["all"], flush=True)


if __name__ == "__main__":
    main()
