import argparse
import json
import os
from pathlib import Path
import runpy
import sys
import tempfile
import zipfile


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
fields = runpy.run_path(str(HERE.parent / "fields/compare.py"))
bench, base, report, work, layouts = (fields[k] for k in ("bench", "base", "report", "work", "layouts"))
common, require, sha, budget, encoded, digest = (fields[k] for k in ("ownership", "require", "sha", "budget", "encoded", "digest"))
PROVED = report["PROVED"]
OPERATIONS = {"push8": 1, "pop64": 8, "set8": 1, "get64": 8, "extend8": 1, "extend64": 8, "reserve8": 1, "reserve64": 8}
SCHEMA = "pel-vectors-1"


def suite():
    return dict(common["suite"](), library="vectors", widths=OPERATIONS,
                copies={name: [0, 1] if name.startswith(("extend", "reserve")) else [] for name in OPERATIONS},
                modes={"previous": "bulk", "pel": "registers"})


def sources():
    root = ROOT / "examples/vectors"
    manifest = json.loads((root / "pel.lib.json").read_bytes())
    require(set(OPERATIONS) <= set(manifest["exports"]), "unknown vector function")
    files = {n: (root / n).read_bytes() for n in ["pel.toml", *(key + ".pel" for key in OPERATIONS)]}
    files["pel.lib.json"] = encoded(dict(manifest, exports=list(OPERATIONS)))
    package = ROOT / "examples/vec"
    manifest = (package / "pel.pkg.json").read_bytes()
    files["../vec/pel.pkg.json"] = manifest
    for name in json.loads(manifest)["files"]:
        require(Path(name).name == name, "expected plain package file")
        files["../vec/" + name] = (package / name).read_bytes()
    return files


def edited():
    item = sources()["push8.pel"]
    pos = item.index(b"{\n") + 2
    return item[:pos] + b"    if v.items.len() == v.items.capacity() { return v.items.len(); }\n" + item[pos:]


def policy(lane):
    items = json.loads((ROOT / "hol/clients/vectors.policy").read_bytes())
    selected = {"vectors_" + name for name in OPERATIONS}
    baseline = {k: v for k, v in items["exports"].items() if k in selected}
    if lane == "previous":
        return encoded(dict(items, exports=baseline))
    new = (HERE / "registers.policy").read_bytes()
    records = json.loads(new)
    require(encoded(records) == new and records == dict(items, exports=records["exports"])
            and selected == baseline.keys() == records["exports"].keys(), "unexpected vector policy")
    for key, claim in records["exports"].items():
        require(claim == dict(baseline[key], stack_bytes=claim["stack_bytes"], theorem_sha256=claim["theorem_sha256"]),
                "changed public contract for " + key)
    return new


def inputs():
    files = [*(HERE / p for p in ("compare.py", "vectors.h", "kernels.c", "kernels.rs", "calls.c", "registers.policy")),
             HERE.parent / "fields/compare.py", ROOT / "hol/clients/vectors.policy", ROOT / "lib/copy_from.pel",
             *(ROOT / k for k in common["inputs"]()["files"])]
    return dict(files={str(p.relative_to(ROOT)): sha(p) for p in files},
                sources={k: {n: digest(v) for n, v in sources().items()} for k in PROVED},
                policies={k: digest(policy(k)) for k in PROVED})


def inventory(build, cache, kit, symbol):
    local = {p.stem: sha(p) for p in build.glob("*.holproof")}
    extra = {p.stem: sha(p) for p in cache.glob("extension-*/*.holproof")}
    with zipfile.ZipFile(kit / "proofs" / (symbol + ".pack")) as packed:
        images = [digest(packed.read(n)) for n in packed.namelist() if n.endswith(".holproof")]
    selected = {k: v for k, v in (local | extra).items() if v in images}
    require(len(set(images)) == len(images) == len(selected) and set(selected.values()) == set(images),
            "unknown proof in " + symbol)
    return selected


class Comparison(bench["Access"]):
    def __init__(self, args, scratch, data):
        super().__init__(args, scratch, data, data["suite"], sources())
        self.kernels = HERE / "kernels"

    def sources(self, lane, app):
        (app.parent / "vec").mkdir(exist_ok=True)
        for name, body in self.files.items():
            if name.startswith("../vec/"):
                existing = app.parent / "vec" / Path(name).name
                if existing.exists():
                    require(existing.read_bytes() == body, "library dependency changed")
        return super().sources(lane, app)

    def prepare(self):
        harness = self.result["harness"] = {}
        parts = dict(driver=report["driver"](self.suite), floor=base["NATIVE"] / "floor.c", calls=HERE / "calls.c")
        for name, src in parts.items():
            obj = self.out / (name + ".o")
            base["command"](self.cc, *self.sdk, *base["CFLAGS"], "-c", src, "-o", obj)
            harness[name] = sha(obj)
        for lane in PROVED:
            self.policy(lane).write_bytes(policy(lane))

    def policy(self, lane):
        return self.out / (lane + ".policy")

    def options(self, lane):
        return dict(PEL_OPT=self.suite["modes"][lane])

    def reports(self, lane, app, kit, receipt):
        origins, roots = {}, []
        for name in OPERATIONS:
            symbol = "vectors_" + name
            build, = app.glob(f"build/library-1/*/{name}/build")
            roots.append(build)
            image = build / name
            data = json.loads((build / "report.json").read_bytes())
            require(data["exact"] and data["shape"] == "function" and data["contract_theorem"] == "buffer_machine_code"
                    and data["main_fixed"] and not any(data[k] for k in ("assumptions", "open", "free", "given"))
                    and data["contract_theorem"] in receipt["exports"][symbol]["checked_theorems"]
                    and image.stat().st_size == data["linked_bytes"] and sha(image) == receipt["body_sha256"][symbol],
                    "unexpected vector image " + name)
            bodies = {p.stem: p.stat().st_size for p in sorted(build.glob("*_body.holproof"))}
            origins[name] = dict(given=[], bytes=data["linked_bytes"], stack=data["stack_bytes"],
                                 proof_bytes=receipt["proof_work"][symbol]["bytes"], code=sha(image), bodies=bodies,
                                 delivered=inventory(build, self.work / (lane + "-cache"), kit, symbol))
        return origins, roots

    def build(self, lane, dest, index):
        super().build(lane, dest, index)
        if not index or lane not in PROVED:
            return
        app = dest / lane
        text = edited()
        (app / "push8.pel").write_bytes(text)
        label = f"{lane}-edit-{index}"
        cost = self.cost(label, self.tools / "pel", "build", "--lib", app, "--policy", self.policy(lane),
                         "-o", dest / (lane + ".edit"), "--jobs", "2", "--json",
                         env={"PEL_CACHE": str(self.work / (lane + "-cache")), **self.options(lane)})
        receipt = json.loads((self.logs / (label + ".log")).read_bytes())
        require(receipt["verified"] and receipt["policy_sha256"] == sha(self.policy(lane)), "unverified vector edit")
        row = dict(source=digest(text), cost=cost, code=receipt["body_sha256"], proofs=receipt["proof_work"])
        self.records[lane].setdefault("edit", []).append(row)

    def run(self, builds, quick, idle):
        self.prepare()
        for i in range(builds + 1):
            idle.before(f"build-{i}")
            with tempfile.TemporaryDirectory(dir=self.work) as tmp:
                pivot = i % len(self.lanes)
                for lane in self.lanes[pivot:] + self.lanes[:pivot]:
                    self.build(lane, Path(tmp) if i else self.out, i)
        if not quick:
            idle.before("replay")
            images = [x for p in self.root_proofs for x in ("--image", p / "program.holproof", "buffer_machine", p / p.parent.name)]
            cost = self.cost("checkall", sys.executable, "-IB", ROOT / "hol/checkall.py",
                             "--go", self.tools / "pel-check", "--py", "all", "--jobs", "2",
                             "--log", self.out / "crosscheck", *images, *self.root_proofs)
            summary = (self.logs / "checkall.log").read_text().strip().splitlines()[-1]
            base["check_replay"]("vectors", summary, "all")
            self.result["crosscheck"] = dict(replay=summary, cost=cost)
            print(summary, flush=True)


def check_sources(lane, data):
    receipt = data["receipts"][lane]
    approved = json.loads(policy(lane))
    require(receipt["verified"] is True and all(receipt[k] == approved[k] for k in ("format", "abi", "name"))
            and approved["abi"] == "arm64-records-1", "wrong owner API")
    edits = data["builds"][lane]["edit"]
    require(len(edits) == data["config"]["builds"], "missing edit")
    for edit in edits:
        budget["check_build"](edit["cost"])
        require(edit["source"] == digest(edited()) and edit["code"].keys() == edit["proofs"].keys() == approved["exports"].keys()
                and edit["code"] == edits[0]["code"] and edit["proofs"] == edits[0]["proofs"], "inconsistent edit")
    model = max(item["shared_model_proofs"] for item in receipt["exports"].values())
    require(model > 0 and sum(i["shared_model_proofs"] == 0 for i in receipt["exports"].values()) == 1,
            "unexpected trace sharing")
    for name, width in OPERATIONS.items():
        symbol = "vectors_" + name
        entry = approved["exports"][symbol]
        item = receipt["exports"][symbol]
        origin = data["origins"][lane][name]
        kind = name.removesuffix(str(8 * width))
        units = {"main", f"vec_{kind}__pel_u{width * 8}"}
        if name.startswith(("extend", "reserve")):
            units.add("copy_from__pel_u" + str(8 * width))
        all_files = {f"{unit}_{part}" for unit in units for part in ("body", "code", "face", "facts", "shape")}
        all_files.update(["vocab_digits", "program"])
        expected = {n for n in all_files if not n.startswith(("copy_from", "vec_")) or not n.endswith("_facts")}
        if lane == "pel" and name.startswith(("extend", "reserve")):
            expected.update({"packed", "packedsteps", "withinsteps", "stores", "written"} if width == 1 else {"pairsteps"})
        delivered = origin["delivered"]
        require(delivered.keys() == expected and all(budget["digest"](v) for v in delivered.values())
                and len(set(delivered.values())) == len(expected), "incorrect delivery " + symbol)
        require(item["verified"] is True and item["target"] == entry["format"] and item["stack_bytes"] == entry["stack_bytes"]
                and item["policy_sha256"] == digest(encoded(entry)) and sorted(item["checked_theorems"]) == sorted(entry["theorem_sha256"])
                and item["shared_model_proofs"] in (0, model) and item["proofs"] - model == len(delivered)
                and "buffer_machine_code" in item["checked_theorems"], "unproved entry " + symbol)
        bodies = origin["bodies"]
        require(bodies.keys() == {n + "_body" for n in units} and all(type(n) is int and n > 0 for n in bodies.values())
                and type(origin["proof_bytes"]) is int and sum(bodies.values()) < origin["proof_bytes"], "missing proof bytes")
        for edit in edits:
            row = edit["proofs"][symbol]
            changed = name == "push8"
            regenerated = {"main_body", "main_code", "main_facts", "program"} if changed else set()
            require(budget["digest"](edit["code"][symbol]) and (edit["code"][symbol] != origin["code"]) == changed
                    and set(row["regenerated"]) == regenerated and set(row["reused"]) == all_files - regenerated
                    and len(row["regenerated"] + row["reused"]) == len(all_files) and row["bytes"] > sum(bodies.values())
                    and (changed or row["bytes"] == origin["proof_bytes"]), "wrong edit reuse for " + name)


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
    for lane in PROVED:
        check_sources(lane, data)
    for lane in report["LANES"]:
        policy = data["inputs"]["policies"].get(lane)
        report["check_image"](output, dict(data, inputs=dict(policy=policy)), lane)
    if not cfg["quick"]:
        budget["check_build"](data["crosscheck"]["cost"])
        base["check_replay"]("vectors", data["crosscheck"]["replay"], "all")
    require(data["summary"] == common["summary"](data), "incorrect benchmark summary")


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
        data["summary"] = common["summary"](data)
        validate(args.output, data)
        data["passed"] = True
        base["write"](path, data)
        print(data["summary"]["overall"]["all"], flush=True)


if __name__ == "__main__":
    main()
