from copy import deepcopy
import hashlib
import json
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
control = runpy.run_path(str(HERE / "runcontrol.py"))
bench, metrics = control["bench"], control["budget"]
suite = bench["suite"]
ROUNDS, BUILDS, MS = (suite[k] for k in ("ROUNDS", "BUILDS", "CLOCK_MS"))


def digest(text):
    return hashlib.sha256(text.encode()).hexdigest()


def cost(**fields):
    return dict(status=0, samples=50, sample_interval_s=.02, user_s=.75, system_s=.125, cpu_s=.875,
                wall_s=1, peak_mib=64, maxrss_mib=64, group_rss_mib=48, **fields)


def builds(lane, exports):
    def compile_cost(reuse=False):
        row = cost(object_sha256=digest(lane + ".o"), object_bytes=2048)
        if exports:
            n = len(exports)
            row.update(exports_s=dict.fromkeys(exports, .05),
                       staged_approvals=dict.fromkeys(exports, "retained" if reuse else "new"),
                       project_proofs=dict(regenerated=0 if reuse else n, reused=n if reuse else 0))
        return row

    data = dict(first=compile_cost(), first_link=cost(), clean=[compile_cost() for _ in range(BUILDS)],
                link=[cost() for _ in range(BUILDS)])
    if exports:
        data.update(unchanged=[compile_cost(True) for _ in range(BUILDS)], replay=cost())
    return data


def instructions(name, variant):
    external = name in ("copy", "find_byte") and variant in ("reference", "inline", "vectors")
    if external or (name == "sum_six" and variant == "inline"):
        yield 0x94000040, "bl", "0x100"
    elif name in ("copy", "find_byte", "sum_bytes"):
        yield 0xf1000400, "subs", "x0, x0, #1"
        yield 0x54ffffe1, "b.ne", "0x0"
    if name in ("upper", "fill", "sum_bytes") and variant in ("reference", "inline", "loops"):
        yield 0x4e218400, "add", "v0.16b, v0.16b, v1.16b"
    if name == "sum_six" and variant == "pel":
        for _ in range(8):
            yield 0x91000400, "add", "x0, x0, #1"
    yield 0xd65f03c0, "ret", ""


def image(path, lane, variant):
    functions, listing = {}, []
    names = suite["names"](lane)
    for name in ("floor", *names):
        words = {4 * i: (word.to_bytes(4, "little"), op, args)
                 for i, (word, op, args) in enumerate(instructions(name, variant))}
        stats, lines = bench["machine"]["analyze"](words, {256: "helper"}, 0, len(words) * 4)
        functions[name] = stats
        listing.extend(["bench_" + name + ":", *lines, ""])
    path.write_text("\n".join(listing))
    return dict(functions=functions, file_bytes=4096, text_bytes=1024, dispatcher_bytes=32,
                kernels_bytes=sum(functions[k]["bytes"] for k in names), sha256=digest(variant),
                listing_sha256=bench["sha"](path), checks=dict(kernels=len(names), scalars=65536, lengths=514))


def receipt(lane, program, files):
    policy = json.loads((bench["NATIVE"] / (lane + ".policy")).read_bytes())
    exports, origins, bodies = {}, {}, {}
    for symbol, spec in policy["exports"].items():
        name = symbol.removeprefix("bench_")
        stats = program["functions"][name]
        stats["stack_bound"] = stack = spec["stack_bytes"]
        bodies[symbol] = stats["sha256"]
        exports[symbol] = dict(verified=True, target="pel-arm64-function-1", proofs=4, inference_steps=40,
                               shared_model_proofs=1, checked_theorems=list(spec["theorem_sha256"]),
                               policy_sha256=digest(json.dumps(spec, indent=2) + "\n"),
                               function_sha256=bodies[symbol], stack_bytes=stack)
        origins[name] = dict(given=["main"] if lane == "hand" else [], stack=stack,
                             proof_bytes=512, bytes=stats["bytes"], code=bodies[symbol])
    return dict(verified=True, format="pel-library-1", name="bench", abi="arm64-registers-1",
                policy_sha256=files[lane + ".policy"], exports=exports, body_sha256=bodies,
                linked=[dict(path="bin-" + lane, platform="macos-arm64", sha256=program["sha256"])],
                files_sha256={"macos-arm64/libbench.a": digest(lane + ".o"), "bench.h": files["bench.h"]}), origins


def sample(job, seed):
    name, size, pattern = job
    calls = 256 if not size or name == "read32" else 2 if name == "reverse" else 1
    logical = 960 if name == "read32" else size * calls
    if pattern in ("first", "middle"):
        logical = 1 if pattern == "first" else size // 2 + 1
    buffers = size + 128 + (pattern == "unaligned") if size else 0
    if name in ("copy", "upper", "common_prefix"):
        buffers *= 2
    wall = MS * 2_000_000 + seed % 1_000_000
    return dict(groups=1, calls=calls, logical_bytes=logical, buffer_bytes=buffers,
                wall_ns=wall, cpu_ns=wall - 1_000_000, fingerprint=f"{seed:016x}",
                rss_start=1 << 20, rss_ready=2 << 20, rss_peak=(3 << 20) + buffers)


def idle(primary=False):
    stages = [f"build-{i}" for i in range(BUILDS + 1)] + ["replay"] if primary else []
    stages.extend(f"round-{i+1}" for i in range(ROUNDS))
    return dict(limit=10, paused=1, groups={k: [.4, .1] if i == 0 else [.1] for i, k in enumerate(stages)})


def controls(root, run):
    out = root / "controls"
    out.mkdir()
    images = {}
    for label, flags in {"reference": (), **control["OPTIONS"]}.items():
        program = image(out / (label + ".asm"), "c", label)
        images[label] = dict(program, flags=list(flags), object_sha256=digest(("c" if not flags else label) + ".o"))
    cells = control["control_cells"](images)
    for key, cell in cells.items():
        name, size, pattern = cell["job"]
        cell["time_ratio"] = 2
        for i in range(ROUNDS):
            seed = suite["digest"](suite["SEED"], i, key)
            row = dict(sample(cell["job"], seed), name=name, size=size, pattern=pattern, seed=seed)
            ratio = 3 if i == 0 else 2
            rows = {"reference": row, cell["control"]: dict(row, wall_ns=row["wall_ns"] * ratio)}
            order = list(rows)
            if (suite["digest"](key) + i) % 2:
                order.reverse()
            cell["pairs"].append(dict(order=order, samples=rows, time_ratio=ratio))
    return dict(schema="pel-native-control-1", passed=True, baseline=bench["sha"](root / "result.json"),
                host=deepcopy(run["host"]), images=images, jobs=cells, rounds=ROUNDS, target_ms=MS, idle=idle())


def write_runtime(root, *, compiler="pel"):
    root.mkdir(parents=True, exist_ok=True)
    tools = ("pel", "pel-verify", "pel-prover", "pel-check", "clang", "rustc", "llvm-objdump")
    host = dict(system="Darwin", machine="arm64", cpu="Synthetic ARM64", release="test", sdk="test",
                cc="clang", rustc=["rustc"], cflags=list(suite["CFLAGS"]), rustflags=list(suite["RFLAGS"]),
                tools={k: digest(compiler if k == "pel" else k) for k in tools},
                checkers={k: bench["sha"](HERE / k) for k in ("check.py", "checkall.py", "guard.py")})
    config = dict(quick=False, rounds=ROUNDS, seed=suite["SEED"], target_ms=MS, builds=BUILDS,
                  proof_jobs=2, library_jobs=2)
    check = "32 traces, 640 inferences, 4096 bytes"
    run = dict(schema="pel-native-1", passed=True, config=config, host=host, inputs=bench["inputs"](),
               contracts=bench["contracts"](), harness={k: digest(k) for k in ("driver", "floor", "missing")},
               images={}, builds={}, origins={}, receipts={}, idle=idle(True), elapsed_s=160, samples=[],
               round_load=[[.1, .2, .3] for _ in range(ROUNDS)],
               crosscheck=dict(cost=cost(), replay=f"checked: {check} by check.go; {check} by check.py; unchecked: 0"))
    for lane in suite["LANES"]:
        program = image(root / f"bin-{lane}.asm", lane, "reference" if lane == "c" else lane)
        run["images"][lane] = program
        if lane in ("pel", "hand"):
            run["receipts"][lane], run["origins"][lane] = receipt(lane, program, run["inputs"]["files"])
        run["builds"][lane] = builds(lane, run["receipts"].get(lane, {}).get("exports"))
    run["supplied"] = dict(cost=cost(), replay=cost(), reports=deepcopy(run["origins"]["hand"]),
                           wrong_stack_refused=True, wrong_body_refused=True)
    with (root / "samples.jsonl").open("x") as log:
        for index, job, seed, order in suite["schedule"](ROUNDS, False):
            item = dict(index=index, job=suite["identifier"](job), seed=seed, order=order,
                        rows={lane: sample(job, seed) for lane in order})
            run["samples"].append(item)
            print(json.dumps(item), file=log)
    run["summary"] = metrics["summarize"](run)
    (root / "reference.json").write_text(json.dumps(run, allow_nan=False))
    limits = dict(schema="pel-native-budget-1", limits=deepcopy(metrics["DEFAULT_LIMITS"]), reference=metrics["capture"](run),
                  evidence_sha256=bench["sha"](root / "reference.json"))
    bench["write"](root / "budget.json", limits)
    run["budget"] = dict(metrics["evaluate"](run, limits), sha256=bench["sha"](root / "budget.json"))
    (root / "result.json").write_text(json.dumps(run, allow_nan=False))
    checks = controls(root, run)
    (root / "controls/result.json").write_text(json.dumps(checks, allow_nan=False))
    return run, limits, checks
