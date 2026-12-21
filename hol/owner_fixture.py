from copy import deepcopy
import hashlib
import json
from pathlib import Path
import runpy
import tempfile


access = runpy.run_path(str(Path(__file__).with_name("access_fixture.py")))
token = access["token"]


def instructions(caller, lane, value):
    ret = (0xd65f03c0, "ret", "")
    body = [(0xd2800000 | value << 5, "mov", f"x0, #{value}"), ret]
    if not caller:
        return body
    moves = [(0xaa0103e6, "mov", "x6, x1"), (0xaa0603e1, "mov", "x1, x6")] if lane == "previous" else []
    offset = 5 + len(moves)
    return [(0xd10043ff, "sub", "sp, sp, #16"), (0xa9007bfd, "stp", "x29, x30, [sp]"),
            (0x1000001d | offset << 5, "adr", f"x29, #{offset * 4}"), *moves, (0xd63f03a0, "blr", "x29"),
            (0xa9407bfd, "ldp", "x29, x30, [sp]"), (0x910043ff, "add", "sp, sp, #16"), ret, *body]


def image(driver, directory, lane, library, names):
    functions, layout, listing = {}, {}, []
    total = 0
    for i, name in enumerate(names):
        symbol = "bench_floor" if name == "floor" else library + "_" + name
        caller = lane in driver["PROVED"] and library in ("handoff", "fields") and name != "floor"
        table = {4 * k: (word.to_bytes(4, "little"), op, arg)
                 for k, (word, op, arg) in enumerate(instructions(caller, lane, i))}
        fn, lines = driver["base"]["machine"]["analyze"](table, {}, 0, 4 * len(table))
        functions[name] = fn
        listing.extend([symbol + ":", *lines, ""])
        if name != "floor":
            layout[name] = [total, fn["bytes"]]
            total += fn["bytes"]
    path = directory / (lane + ".asm")
    path.write_text("\n".join(listing))
    return dict(functions=functions, layout=layout, file_bytes=total + 128, text_bytes=total + 16,
                kernels_bytes=total, dispatcher_bytes=4, sha256=token(library + "/" + lane),
                listing_sha256=driver["sha"](path))


def inventory(library, name, width, lane):
    suffix = f"__pel_u{8 * width}"
    kind = name.removesuffix(str(8 * width))
    units = ["main"]
    if library in ("handoff", "fields"):
        units.append(("buf_push_all" if library == "handoff" and lane == "previous" else "push_all") + suffix)
    if library == "vectors":
        units.append("vec_" + kind + suffix)
    if kind.startswith(("extend", "reserve", "relocate")):
        units.append("copy_from" + suffix)
    if kind in ("insert", "remove"):
        units.append("copy_within" + suffix)
    files = {"program", "vocab_digits"}
    files.update(f"{unit}_{part}" for unit in units for part in ("body", "code", "face", "facts", "shape"))
    delivered = files - {unit + "_facts" for unit in units[1:]}
    if lane == "pel" and units[-1].startswith("copy_"):
        if width == 1:
            delivered.update(("packed", "packedsteps", "withinsteps", "stores", "written"))
        elif units[-1].startswith("copy_from"):
            delivered.add("pairsteps")
    return files, sorted(delivered)


def library_build(driver, data, lane, library, widths):
    if library == "handoff":
        policy = driver["source"]["registers"](lane)
    else:
        policy = driver["policy_for" if library == "fields" else "policy"](lane)
    policy = json.loads(policy)
    linked = data["images"][lane]
    exports, origins, edits, code = {}, {}, {}, {}
    count = 0
    for index, (name, width) in enumerate(widths.items()):
        symbol = library + "_" + name
        fn = linked["functions"][name]
        entry = policy["exports"][symbol]
        encoded = (json.dumps(entry, indent=2, ensure_ascii=False) + "\n").encode()
        files, delivered = inventory(library, name, width, lane)
        count += len(files)
        stack = fn["stack_bound"] = entry["stack_bytes"]
        exports[symbol] = dict(verified=True, target=entry["format"], stack_bytes=stack, function_sha256=fn["sha256"],
                               policy_sha256=hashlib.sha256(encoded).hexdigest(), checked_theorems=list(entry["theorem_sha256"]),
                               shared_model_proofs=int(index > 0), proofs=len(delivered) + 1, inference_steps=64)
        origins[name] = dict(bytes=fn["bytes"], code=fn["sha256"], given=[], stack=stack, proof_bytes=256,
                             bodies={k: 16 for k in delivered if k.endswith("_body")},
                             delivered={k: token(symbol + "/" + k) for k in delivered})
        changed = name in ("push_all8", "line_extend", "take", "push8")
        rebuilt = {"main_body", "main_code", "main_facts", "program"} if changed else set()
        edits[symbol] = dict(bytes=256, regenerated=sorted(rebuilt), reused=sorted(files - rebuilt))
        code[symbol] = token(symbol + "/edit") if changed else fn["sha256"]
    data["origins"][lane] = origins
    data["receipts"][lane] = dict(policy, exports=exports, verified=True, policy_sha256=data["inputs"]["policies"][lane],
                                  body_sha256={k: v["function_sha256"] for k, v in exports.items()},
                                  linked=[dict(path="bin-" + lane, platform="macos-arm64", sha256=linked["sha256"])])
    builds = data["config"]["builds"]
    cost = access["build"](lane, exports, builds)
    for row in [cost["first"], *cost["clean"]]:
        row["project_proofs"]["regenerated"] = count
    for row in cost["unchanged"]:
        row["project_proofs"]["reused"] = count
    if "edited" in driver:
        source = driver["edited"](lane) if library in ("handoff", "fields") else driver["edited"]()
        edit = dict(source=hashlib.sha256(source).hexdigest(), cost=cost["replay"], code=code, proofs=edits)
        cost["edit"] = [deepcopy(edit) for _ in range(builds)]
    return cost


def idle(names):
    return dict(limit=100, paused=0, groups={key: [0.1] for key in names})


def vector_row(case, order, duration):
    bits, operation, n, variant, seed = case
    if operation == "grow":
        checksum = sum(range(1, n + 1)) + sum(n >> i for i in range(variant, 0, -1))
    else:
        value = n * 0x6272e584ecb2fe97 % (1 << 64)
        rotated = (value >> 43) | (value << 21)
        checksum = (2 * n + 1 + (rotated + seed) % (1 << bits)) % (1 << 64)
    return dict(case=case, order=order, samples={lane: [128, duration, duration, 4096, checksum] for lane in order})


class Trial:
    def __init__(self, test, driver):
        temp = tempfile.TemporaryDirectory()
        test.addClassCleanup(temp.cleanup)
        self.output = Path(temp.name)
        self.driver = driver
        base, sha = driver["base"], driver["sha"]
        tools = ("pel", "pel-prover", "pel-check", "pel-verify", "clang", "rustc", "llvm-objdump")
        host = dict(system="Darwin", machine="arm64", cflags=list(base["CFLAGS"]), rustflags=list(base["RFLAGS"]),
                    tools={name: token(name) for name in tools},
                    checkers={k: sha(driver["ROOT"] / "hol" / k) for k in ("check.py", "checkall.py", "guard.py")})
        data = self.record = dict(schema=driver["SCHEMA"], host=host, passed=True, inputs=driver["inputs"](),
                                  origins={}, receipts={}, images={}, builds={})
        if "NAMES" in driver:
            library, names = "vectors", driver["NAMES"]
            widths = {n: 8 if n.endswith("64") else 1 for n in names}
            config = data["config"] = driver["config"](False)
            duration = config["target_ms"] * 1_000_000
            data["rounds"] = [[vector_row(c, order, duration) for c, order in batch] for batch in driver["plan"](config)]
            summary = driver["summarize"]
        else:
            common = driver.get("common", driver.get("ownership", driver))
            suite = data["suite"] = driver["suite"]()
            library, widths, names = suite["library"], suite["widths"], ["floor", *suite["widths"]]
            config = data["config"] = common["settings"](False)
            report = driver["report"]
            data["harness"] = {name: token(name) for name in driver["Comparison"].drivers}
            if library == "fields":
                data["harness"]["registers"] = token("registers")
            data["rounds"] = [[access["sample"](report, suite, config, *job) for job in batch]
                              for batch in report["plan"](suite, config)]
            groups = (f"{i}/{j}/{lane}" for i, batch in enumerate(data["rounds"])
                      for j, row in enumerate(batch) for lane in row["order"])
            data["cadence"] = dict(driver=sha(report["HERE"] / "layouts.py"), idle=idle(groups))
            summary = common["summary"]
        data["idle"] = idle([*(f"build-{i}" for i in range(config["builds"] + 1)), "replay",
                             *(f"round-{i + 1}" for i in range(config["rounds"]))])
        for lane in ("previous", "pel", "c", "rust"):
            data["images"][lane] = image(driver, self.output, lane, library, names)
            data["builds"][lane] = (library_build(driver, data, lane, library, widths) if lane in driver["PROVED"]
                                    else access["build"](lane, {}, config["builds"]))
        if library == "handoff":
            data["wrappers"] = driver["wrappers"](self.output)
        if library == "fields":
            data["callers"] = driver["costs"](self.output)
        count = len(widths) * len(driver["PROVED"])
        traces = f"{count} traces, {64 * count} inferences, {256 * count} bytes"
        data["crosscheck"] = dict(cost=data["builds"]["pel"]["replay"].copy(),
                                  replay=f"checked: {traces} by check.go; {traces} by check.py; unchecked: 0")
        data["summary"] = summary(data)

    def validate(self):
        self.driver["require"](self.record["passed"] is True and self.record["config"]["quick"] is False,
                               "expected a full comparison")
        self.driver["validate"](self.output, self.record)

    def reject(self, test, mutations):
        common = {
            "host checkers check.py": "0" * 64,
            "host cflags": [],
            "passed": False,
            "config quick": True,
            "config rounds": 1,
            "idle paused": 1,
            "rounds 0 0 order": [],
            "builds pel clean 0 status": 1,
            "receipts pel linked 0 sha256": "0" * 64,
            "crosscheck replay": "",
        }
        if "cadence" in self.record:
            common.update({"cadence idle paused": 1, "rounds 0 0 rows pel calibrated": 0, "summary overall": {}})
        for path, value in (common | mutations).items():
            with test.subTest(path=path):
                target = self.record
                *parts, key = [int(k) if k.isdigit() else k for k in path.split()]
                for part in parts:
                    target = target[part]
                original = target[key]
                test.assertNotEqual(original, value)
                try:
                    target[key] = value
                    with test.assertRaises(ValueError):
                        self.validate()
                finally:
                    target[key] = original
