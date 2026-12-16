import argparse
import json
import os
from pathlib import Path
import random
import re
import runpy
import statistics
import sys


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
vectors = runpy.run_path(str(HERE.parent / "vectors/compare.py"))
bench, base, budget, work, require, sha, digest, encoded = (vectors[k] for k in
    ("bench", "base", "budget", "work", "require", "sha", "digest", "encoded"))
PROVED = vectors["PROVED"]
LANES = vectors["report"]["LANES"]
NAMES = [op + str(b) for op in ("extend", "insert", "push", "remove") for b in (64, 8)]
SCHEMA = "pel-vecops-1"
MASK = (1 << 64) - 1


def policy(lane):
    raw = json.loads((ROOT / "hol/clients/vectors.policy").read_bytes())
    baseline = dict(raw, exports={"vectors_" + n: raw["exports"]["vectors_" + n] for n in NAMES})
    if lane == "previous":
        return encoded(baseline)
    value = (HERE / "registers.policy").read_bytes()
    current = json.loads(value)
    require(encoded(current) == value and current == dict(baseline, exports=current["exports"]) and
            current["exports"].keys() == baseline["exports"].keys(), "unexpected register exports")
    for k, v in current["exports"].items():
        require(v == dict(baseline["exports"][k], stack_bytes=v["stack_bytes"], theorem_sha256=v["theorem_sha256"]),
                "changed public API for " + k)
    return value


def sources():
    path = ROOT / "examples/vectors"
    shared = {k: v for k, v in vectors["sources"]().items() if k.startswith("../vec/") or k == "pel.toml"}
    manifest = json.loads((path / "pel.lib.json").read_bytes())
    require(set(NAMES) <= set(manifest["exports"]), "missing vector operation")
    shared["pel.lib.json"] = encoded(dict(manifest, exports=NAMES))
    return shared | {k + ".pel": (path / (k + ".pel")).read_bytes() for k in NAMES}


def inputs():
    files = [HERE / name for name in ("kernels.c", "kernels.rs", "meter.c", "driver.rs", "registers.policy", "compare.py")]
    files.extend(ROOT / k for k in vectors["inputs"]()["files"])
    files.append(ROOT / "lib/copy_within.pel")
    return dict(files={str(p.relative_to(ROOT)): sha(p) for p in files},
                policies={k: digest(policy(k)) for k in PROVED},
                sources={k: {n: digest(v) for n, v in sources().items()} for k in PROVED})


class Comparison(vectors["Comparison"]):
    def __init__(self, args, scratch, data):
        bench["Access"].__init__(self, args, scratch, data,
            dict(library="vectors", modes={"previous": "bulk", "pel": "registers"}), sources())
        self.kernels = HERE / "kernels"

    def prepare(self):
        base["command"](self.cc, *self.sdk, *base["CFLAGS"], "-c", HERE / "meter.c", "-o", self.out / "meter.o")
        for lane in PROVED:
            self.policy(lane).write_bytes(policy(lane))

    def build(self, lane, dest, index):
        base["Build"].build(self, lane, dest, index)

    def link(self, lane, dest, label, cold):
        obj = dest / (lane + ".kit/macos-arm64/libvectors.a") if lane in PROVED else dest / (lane + ".o")
        image, table = dest / ("bin-" + lane), dest / (lane + ".map")
        flags = [flag for flag in base["RFLAGS"] if not flag.startswith(("--crate-type", "--emit"))]
        cost = self.cost(label, self.rustc, *flags, "-C", "link-arg=" + str(obj), "-C", "link-arg=" + str(self.out / "meter.o"),
                         "-C", "link-arg=-Wl,-map," + str(table), HERE / "driver.rs", "-o", image)
        if cold:
            self.records[lane]["first_link"] = cost
        else:
            self.records[lane]["link"].append(cost)
        return image, table

    def reports(self, lane, app, kit, receipt):
        origins, roots = {}, []
        for name in NAMES:
            symbol = "vectors_" + name
            build, = app.glob(f"build/library-1/*/{name}/build")
            report = json.loads((build / "report.json").read_bytes())
            roots.append(build)
            require(report["main_fixed"] and report["exact"] and report["shape"] == "function"
                    and not any(report[k] for k in ("assumptions", "open", "free", "given"))
                    and report["contract_theorem"] == "buffer_machine_code"
                    and sha(build / name) == receipt["body_sha256"][symbol], "wrong generated function")
            origins[name] = dict(given=[], code=sha(build / name), stack=report["stack_bytes"],
                                 bytes=report["linked_bytes"], proof_bytes=receipt["proof_work"][symbol]["bytes"],
                                 delivered=vectors["inventory"](build, self.work / (lane + "-cache"), kit, symbol))
        return origins, roots

    def inspect(self, lane, image, linkmap, receipt):
        machine = base["machine"]
        linkmap.write_text(linkmap.read_text(errors="backslashreplace"))
        sections, _, names = machine["symbols"](linkmap)
        code = machine["disassemble"](self.objdump, image)
        functions, listing = {}, []
        text = linkmap.read_text().split("# Dead Stripped")[0]
        for name in NAMES:
            symbol = "vectors_" + name
            hits = re.findall(r"^0x([0-9a-fA-F]+)\s+0x([0-9a-fA-F]+)\s+\[\s*\d+\]\s+_" + symbol + "$", text, re.M)
            require(len(hits) == 1, "expected one entry for " + symbol)
            addr, size = (int(x, 16) for x in hits[0])
            require(size > 0 and size % 4 == 0 and names[addr] == symbol, "ambiguous export " + name)
            item, lines = machine["analyze"](code, names, addr, size)
            functions[name] = item
            listing.extend([symbol + ":", *lines, ""])
        path = self.output / (lane + ".asm")
        path.write_text("\n".join(listing))
        self.images[lane] = dict(sha256=sha(image), file_bytes=image.stat().st_size, functions=functions,
                                 text_bytes=sections["__text"], listing_sha256=sha(path))
        budget["check_listing"](path, self.images[lane], "vectors_")


def config(quick):
    return dict(quick=quick, builds=1 if quick else 3, rounds=1 if quick else 8, target_ms=2 if quick else 8)


def plan(settings):
    rng = random.Random(0x107eca)
    cases = [(b, op, n, mode) for b in (8, 64) for op, sizes, modes in
             (("shift", (8, 257, 4096, 65536), (0, 1, 2)), ("grow", (256, 4096), (0, 1, 4, 8)))
             for n in sizes for mode in modes]
    offset = {case: rng.randrange(len(LANES)) for case in cases}
    for i in range(settings["rounds"]):
        batch = []
        rng.shuffle(cases)
        for case in cases:
            k = (offset[case] + i) % len(LANES)
            batch.append(([*case, rng.getrandbits(64)], list(LANES[k:] + LANES[:k])))
        yield batch


def expected(case):
    b, op, n, mode, seed = case
    if op == "shift":
        val = n * 0x6272e584ecb2fe97 & MASK
        inserted = (((val << 21) | (val >> 43)) + seed) % (1 << b)
        return (n + 1 + n + inserted) & MASK
    return n * (n + 1) // 2 + sum(n >> i for i in range(1, mode + 1))


def verify_sample(row, case, order, target):
    require(row["case"] == case and row["order"] == order and set(row["samples"]) == set(order), "different case")
    for sample in row["samples"].values():
        count, wall, cpu, rss, check = sample
        require(all(type(x) is int and x >= 0 for x in sample) and 0 < count <= 1 << 28 and not count & (count - 1)
                and wall >= target * 1000000 and cpu > 0 and rss > 0 and check == expected(case), "invalid vector sample")


def samples(run, data, idle):
    cfg = data["config"]
    target = cfg["target_ms"]
    data["rounds"] = []
    for i, batch in enumerate(plan(cfg)):
        idle.before(f"round-{i + 1}")
        rows = []
        for case, order in batch:
            row = dict(case=case, order=order, samples={})
            for lane in order:
                text = base["command"](run.out / ("bin-" + lane), "rust" if lane == "rust" else "buffer",
                                       *map(str, case), str(target))
                row["samples"][lane] = list(map(int, text.split()))
            verify_sample(row, case, order, target)
            rows.append(row)
        data["rounds"].append(rows)
        print("Round", i + 1, "complete", flush=True)


def summarize(data):
    grouped, summary = {}, {}
    for batch in data["rounds"]:
        for row in batch:
            b, op, n, mode, _ = row["case"]
            label = f"{op}-{b}-{n}-{mode}"
            case = grouped.setdefault(label, {})
            width = b // 8
            moved = 2 * (n - [0, n // 2, n][mode]) if op == "shift" else sum(n >> i for i in range(1, mode + 1))
            for lane, (count, wall, cpu, rss, _) in row["samples"].items():
                case.setdefault(lane, []).append((wall / count, cpu / count, rss, moved * width))
    for key, case in grouped.items():
        summary[key] = {}
        for lane, runs in case.items():
            wall, cpu, rss, size = map(statistics.median, zip(*runs))
            summary[key][lane] = dict(wall_ns=wall, cpu_ns=cpu, rss_bytes=rss, bytes_moved=size,
                                      iterations_s=1e9 / wall, copy_bytes_s=size * 1e9 / wall)
    return summary


def validate(output, data):
    settings = data["config"]
    require(data["schema"] == SCHEMA and data["inputs"] == inputs() and type(settings["quick"]) is bool
            and settings == config(settings["quick"]), "incorrect comparison inputs")
    for rows, batch in zip(data["rounds"], plan(settings), strict=True):
        for row, (case, order) in zip(rows, batch, strict=True):
            verify_sample(row, case, order, settings["target_ms"])
    require(data["summary"] == summarize(data), "wrong measurement statistics")
    host = data["host"]
    require(tuple(host["cflags"]) == base["CFLAGS"] and tuple(host["rustflags"]) == base["RFLAGS"]
            and host["machine"] == "arm64" and host["system"] == "Darwin" and set(data["images"]) == set(LANES)
            and set(data["builds"]) == set(LANES) and set(data["origins"]) == set(data["receipts"]) == set(PROVED)
            and host["checkers"] == {k: sha(ROOT / "hol" / k) for k in ("check.py", "checkall.py", "guard.py")}
            and set(host["tools"]) == {"clang", "rustc", "llvm-objdump", "pel", "pel-prover", "pel-check", "pel-verify"}
            and all(budget["digest"](v) for v in host["tools"].values()), "wrong platform or tools")
    budget["check_idle"](data, settings["rounds"], builds=settings["builds"] + 1, replay=not settings["quick"])
    for lane in LANES:
        image = data["images"][lane]
        cost = data["builds"][lane]
        require(set(image["functions"]) == set(NAMES) and budget["digest"](image["sha256"]) and
                image["file_bytes"] >= image["text_bytes"] >= sum(v["bytes"] for v in image["functions"].values()),
                "incomplete image")
        budget["check_listing"](output / (lane + ".asm"), image, "vectors_")
        for row in (cost["first"], cost["first_link"], *cost["clean"], *cost["link"], *cost.get("unchanged", [])):
            budget["check_build"](row)
        require(all(len(cost[k]) == settings["builds"] for k in ("clean", "link"))
                and budget["digest"](cost["first"]["object_sha256"]) and all(
                    x["object_sha256"] == cost["first"]["object_sha256"] for x in cost["clean"] + cost.get("unchanged", [])), "build drift")
        if lane not in PROVED:
            continue
        require(len(cost["unchanged"]) == settings["builds"] and all(not x["project_proofs"]["regenerated"]
                and x["project_proofs"]["reused"] > 0 for x in cost["unchanged"]), "unexpected unchanged builds")
        budget["check_build"](cost["replay"])
        receipt = data["receipts"][lane]
        require(receipt["verified"] is True and receipt["policy_sha256"] == digest(policy(lane))
                and receipt["linked"] == [dict(path="bin-" + lane, platform="macos-arm64", sha256=image["sha256"])],
                "unverified host")
        records = json.loads(policy(lane))["exports"]
        require(receipt["exports"].keys() == records.keys() and data["origins"][lane].keys() == image["functions"].keys(),
                "wrong proof set")
        model = max(x["shared_model_proofs"] for x in receipt["exports"].values())
        require(model > 0 and sum(x["shared_model_proofs"] == 0 for x in receipt["exports"].values()) == 1,
                "missing shared model")
        count = 0
        for name in NAMES:
            symbol = "vectors_" + name
            claim = receipt["exports"][symbol]
            approved = records[symbol]
            item = image["functions"][name]
            origin = data["origins"][lane][name]
            kind = name.removesuffix("64").removesuffix("8")
            suffix = "__pel_u" + name[len(kind):] + "_body"
            bodies = {"main_body", "vec_" + kind + suffix}
            if kind in ("insert", "remove"):
                bodies.add("copy_within" + suffix)
            if kind == "extend":
                bodies.add("copy_from" + suffix)
            count += 2 + len(bodies) * 5
            expected_files = {"program", "vocab_digits", "main_facts"}
            for body in bodies:
                for part in ("body", "face", "code", "shape"):
                    expected_files.add(body.removesuffix("body") + part)
            if lane == "pel" and kind != "push":
                if name.endswith("8"):
                    expected_files.update(("packed", "packedsteps", "withinsteps", "stores", "written"))
                elif kind == "extend":
                    expected_files.add("pairsteps")
            require(claim["proofs"] == len(expected_files) + model and claim["shared_model_proofs"] in (0, model)
                    and origin["delivered"].keys() == expected_files
                    and len(set(origin["delivered"].values())) == len(expected_files), "missing delivered proof")
            require(not origin["given"] and origin["bytes"] == item["bytes"] and not item["external"]
                    and claim["verified"] is True and claim["function_sha256"] == origin["code"] == item["sha256"]
                    and claim["policy_sha256"] == digest(encoded(approved)) and origin["proof_bytes"] > 0
                    and claim["stack_bytes"] == origin["stack"] == approved["stack_bytes"]
                    and set(claim["checked_theorems"]) == set(approved["theorem_sha256"])
                    and bodies == {k for k in origin["delivered"] if k.endswith("_body")}
                    and all(budget["digest"](v) for v in origin["delivered"].values()), "unproved kernel " + name)
        require(all(x["project_proofs"] == {"regenerated": count, "reused": 0} for x in [cost["first"], *cost["clean"]])
                and all(x["project_proofs"] == {"regenerated": 0, "reused": count} for x in cost["unchanged"]),
                "incomplete compilation and cache evidence")
    if not settings["quick"]:
        base["check_replay"]("vector operations", data["crosscheck"]["replay"], "all")
        budget["check_build"](data["crosscheck"]["cost"])


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("--bin", type=Path, required=True)
    parser.add_argument("--quick", action="store_true")
    args, idle = work["options"](parser)
    args.output, args.bin = args.output.resolve(), args.bin.resolve()
    require(sys.platform == "darwin" and os.uname().machine == "arm64", "requires ARM64 macOS")
    args.output.mkdir(parents=True)
    cfg = config(args.quick)
    data = dict(schema=SCHEMA, config=cfg, inputs=inputs(), passed=False)
    path = args.output / "result.json"
    with base["partial_result"](path, data, idle):
        with work["workspace"](args.output, data, True) as scratch:
            run = Comparison(args, scratch, data)
            run.run(cfg["builds"], args.quick, idle)
            samples(run, data, idle)
        idle.record(data)
        data["summary"] = summarize(data)
        validate(args.output, data)
        data["passed"] = True
        base["write"](path, data)


if __name__ == "__main__":
    main()
