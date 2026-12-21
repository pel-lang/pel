from copy import deepcopy
import hashlib
import json


def token(label):
    return hashlib.sha256(("fixture/" + label).encode()).hexdigest()


def build(lane, exports, count):
    cost = dict(status=0, wall_s=0.02, cpu_s=0.02, peak_mib=1, user_s=0.02, system_s=0,
                group_rss_mib=1, maxrss_mib=1, samples=1, sample_interval_s=0.02)
    first = dict(cost, object_bytes=128, object_sha256=token(lane))
    rows = dict(first=first, first_link=cost, link=[cost.copy() for _ in range(count)])
    if exports:
        first.update(exports_s=dict.fromkeys(exports, 0.01), staged_approvals=dict.fromkeys(exports, "new"),
                     project_proofs=dict(regenerated=len(exports), reused=0))
        hit = dict(first, staged_approvals=dict.fromkeys(exports, "retained"),
                   project_proofs=dict(regenerated=0, reused=len(exports)))
        rows.update(unchanged=[deepcopy(hit) for _ in range(count)], replay=cost.copy())
    return dict(rows, clean=[deepcopy(first) for _ in range(count)])


def image(report, directory, data, sizes, policy, lane):
    suite = data["suite"]
    prefix = suite["library"] + "_"
    functions, layout, listing = {}, {}, []
    exports, origins, bodies = {}, {}, {}
    total = 0
    for name, size in sizes.items():
        symbol = "bench_floor" if name == "floor" else prefix + name
        if name != "floor":
            if lane == "previous" and name not in suite["stable"]:
                size += -4 if name in suite.get("expanded", []) else 4
            layout[name] = [total, size]
            total += size
        words = dict.fromkeys(range(0, size, 4), (bytes.fromhex("1f2003d5"), "nop", ""))
        words[size - 4] = bytes.fromhex("c0035fd6"), "ret", ""
        fn, lines = report["native"]["machine"]["analyze"](words, {}, 0, size)
        functions[name] = fn
        listing.extend([symbol + ":", *lines, ""])
        if lane in report["PROVED"] and name != "floor":
            claim = policy["exports"][symbol]
            stack = fn["stack_bound"] = claim["stack_bytes"]
            code = bodies[symbol] = fn["sha256"]
            origins[name] = dict(code=code, stack=stack, bytes=size, proof_bytes=64, given=[])
            exports[symbol] = dict(verified=True, function_sha256=code, stack_bytes=stack,
                                   proofs=1, shared_model_proofs=0, inference_steps=2,
                                   checked_theorems=list(claim["theorem_sha256"]))
    path = directory / (lane + ".asm")
    path.write_text("\n".join(listing))
    image_sha = token(lane + "/image")
    data["images"][lane] = dict(functions=functions, layout=layout, file_bytes=total + 128,
                                text_bytes=total + 16, dispatcher_bytes=4, kernels_bytes=total,
                                sha256=image_sha, listing_sha256=report["sha"](path))
    if exports:
        data["origins"][lane] = origins
        data["receipts"][lane] = dict(verified=True, exports=exports, policy_sha256=data["inputs"]["policy"],
                                      body_sha256=bodies, linked=[dict(path="bin-" + lane, platform="macos-arm64",
                                                                       sha256=image_sha)])
    data["builds"][lane] = build(lane, exports, data["config"]["builds"])


def sample(report, suite, config, job, seed, order):
    name, n, start = job
    calls = 1 << 25
    rows = {}
    for lane in order:
        duration = config["target_ms"] * 1_000_000 * (1 if lane == "pel" else 2)
        row = dict(name=name, buffer=n, start=start, seed=seed, width=report["work_bytes"](suite, job),
                   calls=calls, passes=calls * config["stride"] // n, check=f"{seed:016x}", rss_bytes=1 << 20,
                   wall_ns=duration, cpu_ns=duration)
        if "layouts" in suite:
            row.update(calls=calls * 16, passes=calls * 16, calibrated=calls, calibration_ns=duration,
                       wall_ns=duration * 16, cpu_ns=duration * 16,
                       runs=[[duration, duration, row["rss_bytes"], row["check"]] for _ in range(16)])
        rows[lane] = row
    return dict(job=job, seed=str(seed), order=order, rows=rows)


def trial(report, directory, family):
    here = report["HERE"]
    reference = json.loads((here / f"budget-{family}.json").read_bytes())
    suite, _, inputs = report["inputs"](family)
    config = report["settings"](False)
    tools = {key: token(key) for key in ("pel", "pel-prover", "pel-check", "pel-verify")}
    host = dict(reference["signature"]["host"], tools=tools, checkers={"check.py": token("check.py")})
    data = dict(schema=report["SCHEMA"], suite=suite, inputs=inputs, host=host, config=config, passed=True,
                harness={key: token(key) for key in ("driver", "calls", "floor")}, images={}, builds={},
                receipts={}, origins={}, scratch=dict(retained_bytes=1, distinct_bytes=2, apparent_bytes=3))
    policy = json.loads((report["HOL"] / "clients" / (suite["library"] + ".policy")).read_bytes())
    for lane in report["LANES"]:
        image(report, directory, data, reference["sizes"], policy, lane)
    count = len(suite["widths"]) * len(report["PROVED"])
    coverage = f"{count} traces, {2 * count} inferences, {64 * count} bytes"
    data["crosscheck"] = dict(cost=data["builds"]["pel"]["replay"].copy(),
                              replay=f"checked: {coverage} by check.go; {coverage} by check.py; unchecked: 0")
    data["rounds"] = [[sample(report, suite, config, *args) for args in batch]
                      for batch in report["plan"](suite, config)]
    if "layouts" in suite:
        data["cadence"] = dict(driver=report["sha"](here / "layouts.py"))
    data["summary"] = report["summarize"](data)
    return data, reference
