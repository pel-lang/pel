import hashlib
import json
from pathlib import Path
import runpy


HERE = Path(__file__).resolve().parent
access = runpy.run_path(str(HERE / "access_fixture.py"))
native = runpy.run_path(str(HERE / "body_fixture.py"))
token = access["token"]


def evidence(library):
    file = "view" if library == "views" else library
    checker = runpy.run_path(str(HERE / (file + "check.py")))
    record = json.loads((HERE / "fixtures" / (library + ".json")).read_bytes())
    checker["release_" + library](HERE.parent, record, record["receiver_log"])
    return record[library]


def contract_samples(driver, data):
    args = (True,) if driver["HERE"].name == "views" else ()
    suite = data["suite"] = driver["suite"](*args)
    data["inputs"] = driver["inputs"](*args)
    cfg = data["config"] = driver["common"]["settings"](False)
    report = driver["report"]
    data["harness"] = {k: token(k) for k in ("driver", "calls", "floor")}
    data["cadence"] = dict(driver=report["sha"](report["HERE"] / "layouts.py"))
    data["rounds"] = [[access["sample"](report, suite, cfg, *job) for job in batch]
                      for batch in report["plan"](suite, cfg)]
    return report["summarize"]


def allocator_samples(driver, data):
    data["inputs"] = driver["inputs"]()
    cfg = data["config"] = driver["settings"](False)
    scenarios = data["scenarios"] = driver["TRACE"]["scenarios"]()
    cases, lanes = driver["CASES"], driver["LANES"]

    def sample(case, lane, passes):
        model = scenarios[case]["direct" if lane == "previous" else "grouped"]
        elapsed = cfg["target_ms"] * 1_000_000 * passes // (6 if lane == "pel" else 3)
        return dict(passes=passes, wall_ns=elapsed, cpu_ns=elapsed, rss=1 << 20,
                    check=model["check"], total=passes * model["digest"] % (1 << 64))

    data["pilots"] = {c: {k: sample(c, k, 3) for k in lanes} for c in cases}
    data["rounds"] = []
    for i in range(cfg["rounds"]):
        batch = []
        for j, case in enumerate(cases[i % len(cases):] + cases[:i % len(cases)]):
            start = (i + j) % len(lanes)
            for lane in lanes[start:] + lanes[:start]:
                batch.append(dict(case=case, lane=lane, **sample(case, lane, 6 if lane == "pel" else 3)))
        data["rounds"].append(batch)
    return driver["summarize"]


def image(directory, data, lane, library, names, anchors, sha):
    functions, lines, layout = {}, [], {}
    total = 0
    for name in names:
        symbol = "bench_floor" if name == "floor" else library + "_" + name
        digest = anchors[symbol] if anchors is not None and name != "floor" else None
        if digest is None:
            fn, listing = native["analyze"]({0: (bytes.fromhex("c0035fd6"), "ret", "")}, {}, 0, 4)
        else:
            fn, listing = native["body"](digest)
        functions[name] = fn
        lines.extend([symbol + ":", *listing, ""])
        if name != "floor":
            layout[name] = [total, fn["bytes"]]
            total += fn["bytes"]
    path = directory / (lane + ".asm")
    path.write_text("\n".join(lines))
    data["images"][lane] = dict(functions=functions, layout=layout, kernels_bytes=total, text_bytes=total + 16,
                                file_bytes=total + 128, dispatcher_bytes=4, sha256=token(lane), listing_sha256=sha(path))


def library_build(driver, data, lane, library, proof):
    if "suite" in data:
        path = driver["CONTROL"] if lane == "previous" and library == "propagate" else driver["POLICY"]
        policy = json.loads(path.read_bytes())
        digest = data["inputs"]["policies"][lane]
    else:
        policy = driver["selected"](lane)
        digest = hashlib.sha256((json.dumps(policy, indent=2) + "\n").encode()).hexdigest()
    return receipt(data, lane, policy, digest, proof=proof)


def receipt(data, lane, policy, digest, *, proof=None, count=0):
    library = policy["name"]
    linked = data["images"][lane]
    exports, codes, origins = {}, {}, {}
    for symbol, entry in policy["exports"].items():
        name = symbol.removeprefix(library + "_")
        fn = linked["functions"][name]
        code = codes[symbol] = fn["sha256"]
        stack = fn["stack_bound"] = entry["stack_bytes"]
        size = 128
        if proof:
            unit = proof["verified"]["functions"][symbol]
            count += len(unit["proofs"])
            size = sum(unit["bodies"].values())
        origins[name] = dict(given=[], code=code, stack=stack, bytes=fn["bytes"], proof_bytes=size)
        if proof and (lane == "pel" or library == "heap"):
            exports[symbol] = proof["verified"]["exports"][symbol].copy()
        else:
            exports[symbol] = dict(verified=True, function_sha256=code, stack_bytes=stack, proofs=1, inference_steps=2,
                                   shared_model_proofs=0, checked_theorems=list(entry["theorem_sha256"]))
    data["origins"][lane] = origins
    data["receipts"][lane] = dict(policy, exports=exports, policy_sha256=digest, verified=True, body_sha256=codes,
                                  linked=[dict(path="bin-" + lane, platform="macos-arm64", sha256=linked["sha256"])])
    build = access["build"](lane, exports, data["config"]["builds"])
    for row in [build["first"], *build["clean"]]:
        row["project_proofs"]["regenerated"] = count
    for row in build["unchanged"]:
        row["project_proofs"]["reused"] = count
    return build


def host(base):
    tools = ("pel", "pel-prover", "pel-check", "pel-verify", "rustc", "clang", "llvm-objdump")
    return dict(system="Darwin", machine="arm64", cpu="arm64", cc="clang", rustc="rustc",
                cflags=list(base["CFLAGS"]), rustflags=list(base["RFLAGS"]),
                tools={k: token(k) for k in tools},
                checkers={k: base["sha"](HERE / k) for k in ("check.py", "checkall.py", "guard.py")})


def crosscheck(data):
    entries = [entry for receipt in data["receipts"].values() for entry in receipt["exports"].values()]
    count = sum(e["proofs"] - e["shared_model_proofs"] for e in entries)
    steps = sum(e["inference_steps"] for e in entries)
    size = sum(u["proof_bytes"] for lane in data["origins"].values() for u in lane.values())
    coverage = f"{count} traces, {steps} inferences, {size} bytes"
    data["crosscheck"] = dict(cost=data["builds"]["pel"]["replay"].copy(),
                              replay=f"checked: {coverage} by check.go; {coverage} by check.py; unchecked: 0")


def trial(directory, driver, proofs):
    base = driver.get("base", driver.get("BASE"))
    data = dict(schema=driver["SCHEMA"], host=host(base), passed=True, receipts={}, origins={}, images={}, builds={})
    summary = contract_samples(driver, data) if "suite" in driver else allocator_samples(driver, data)
    for lane in ("previous", "pel", "c", "rust"):
        if "suite" in data:
            library = data["suite"]["library"]
            names = ["floor", *data["suite"]["widths"]]
        else:
            library, names = driver["library"](lane), driver["names"](lane)
        proof = proofs[library]
        anchors = proof["verified"]["code"] if lane in driver["PROVED"] else None
        if lane == "previous" and library == "views":
            anchors = {k: v["code"] for k, v in proof["control"].items()}
        if lane == "previous" and library == "propagate":
            anchors = {k: v if k.removeprefix("propagate_") in data["suite"]["stable"] else None
                       for k, v in anchors.items()}
        image(directory, data, lane, library, names, anchors, base["sha"])
        data["builds"][lane] = (library_build(driver, data, lane, library, proof) if lane in driver["PROVED"]
                                else access["build"](lane, {}, data["config"]["builds"]))
    crosscheck(data)
    data["summary"] = summary(data)
    return data
