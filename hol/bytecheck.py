import json
import random
import runpy
import shutil
from collections import Counter
from itertools import pairwise
from pathlib import Path
import subprocess


CHECK = runpy.run_path(str(Path(__file__).with_name("programcheck.py")))
DELETE, PUT, GET = range(3)


def requests(seed, rounds):
    rng = random.Random(seed)
    keys = [b"", b"a", b"a\0", b"a\0b", b"\x01\0", b"\0\x1f", b"\xff" * 255]
    for key in keys:
        yield GET, key, b""
        yield PUT, key, b""
        yield GET, key, b""
        yield PUT, key, key[::-1]
    for key in keys:
        yield GET, key, b""
        yield DELETE, key, b""
        yield GET, key, b""
    large = [bytes([k * 16]) * 255 for k in range(10)]
    for key in large[:7]:
        yield PUT, key, b"\xff" * 255
    yield PUT, large[7], bytes(253)
    yield PUT, large[7], bytes(254)
    yield GET, large[7], b""
    yield PUT, large[8], b""
    yield DELETE, large[3], b""
    yield PUT, large[8], bytes(255)
    for key in large:
        yield GET, key, b""
    keys += large + [rng.randbytes(rng.randrange(1, 32)) for _ in range(128)]
    for _ in range(rounds):
        op = rng.choice([DELETE, PUT, PUT, GET])
        key = rng.choice(keys)
        value = rng.randbytes(rng.choice([0, 1, 7, 31, 255, rng.randrange(256)])) if op == PUT else b""
        yield op, key, value
        if op != GET:
            yield GET, key, b""
    for key in keys:
        yield GET, key, b""


def exchange(capacity, commands):
    records = {}
    free = [4094] * (capacity // 4096)
    for op, key, value in commands:
        code = 0
        data = b""
        page = 0
        for octet in key:
            page = (page * 31 + octet) & 65535
        page %= len(free)
        size = 2 + len(key)
        before = size + len(records[key]) if key in records else 0
        if op == PUT:
            growth = size + len(value) - before
            if growth > free[page]:
                code = 2
            else:
                free[page] -= growth
                records[key] = value
        elif key not in records:
            code = 1
        elif op == GET:
            data = records[key]
        elif op == DELETE:
            free[page] += before
            del records[key]
        else:
            raise ValueError(op)
        yield bytes((op, len(key), len(value))) + key + value, bytes((code, len(data))) + data


def check_native(binary, rounds=2048):
    counters = Counter()
    subprocess.run([Path(binary).resolve()], check=True, timeout=10)
    for capacity in [4096, 8192, 12299, 65536]:
        pairs = list(exchange(capacity, requests(capacity, rounds)))
        input_bytes = b"".join(req for req, _ in pairs)
        actual = subprocess.check_output([str(Path(binary).resolve()), str(capacity)], input=input_bytes, timeout=30)
        offset = 0
        for i, (req, expected) in enumerate(pairs):
            if actual[offset:offset + len(expected)] != expected:
                raise ValueError(f"capacity {capacity}, command {i}, opcode {req[0]}, wrong reply at byte {offset}")
            counters[expected[0]] += 1
            offset += len(expected)
        if offset != len(actual):
            raise ValueError("trailing replies")
    if not all(counters[code] for code in (0, 1, 2)) or counters[3]:
        raise ValueError("missing outcome or damaged table")
    return dict(counters)


def cases(image):
    def row(name, src=b"", answer=b"", status=0, mode=False):
        if status:
            answer, mode = ("fails", answer), ("status", mode, status)
        return name, image, src, answer, mode

    yield row("empty")
    steps = [
        (GET, b"", b""), (PUT, b"", b""), (GET, b"", b""),
        (PUT, b"a\0b", bytes(range(255))), (GET, b"a\0", b""), (GET, b"a\0b", b""),
        (PUT, b"a\0b", b"Z"), (GET, b"a\0b", b""), (DELETE, b"a\0b", b""), (GET, b"a\0b", b""),
        (PUT, bytes(255), bytes(255)), (GET, bytes(255), b""),
    ]
    parts = []
    for request, reply in exchange(65536, steps):
        cuts = sorted({i for i in (1, 2, 3, 4, len(request) - 1) if 0 < i < len(request)})
        parts.extend((request[a:b], b"") for a, b in pairwise([0] + cuts))
        parts.append((request[cuts[-1]:], reply))
    setup = ("args", {"endpoints": ["stdio"]}, [])
    yield "fragmented", image, *parts[0], ("files", setup, parts[1:])

    pairs = list(exchange(65536, requests(654, 4096)))
    if not any(r[0] == 2 for _, r in pairs):
        raise ValueError("missing allocation failure")
    src = b"".join(req for req, _ in pairs)
    answer = b"".join(resp for _, resp in pairs)
    yield row("many", src, answer)
    yield row("many-truncated", src + b"\1\1\1a", answer, 2)
    for i, tail in enumerate((b"\0", b"\1\0", b"\1\2\1ab", b"\3\0\0", b"\2\0\1", b"\0\0\1")):
        yield row("invalid-" + str(i), b"\2\0\0" + tail, b"\1\0", 2)
    yield row("read-error", status=1, mode="read-error")
    yield row("write-error", b"\2\0\0", status=1, mode="write-error")
    for i, tail in enumerate((b"", b"\1", b"\1\1\1a")):
        yield row("blocked-" + str(i), b"\2\0\0" + tail, b"\1\0", 1, "would-block")


def linked_library(suite, name, outputs, dependencies=()):
    root = CHECK["ROOT"]
    app, kit, policy, data = suite.component(name, name, source=root / "examples" / name)
    packages = {name: kit, **{dep: suite.work / (dep + ".kit") for dep in dependencies}}
    binary = suite.work / (name + "-client")
    suite.run("cc", "-std=c17", "-Wall", "-Wextra", "-Werror", "-O2",
              *(arg for folder in packages.values() for arg in ("-I", folder)),
              root / "hol/clients" / (name + ".c"),
              *(folder / "macos-arm64" / ("lib" + lib + ".a") for lib, folder in packages.items()),
              "-o", binary)
    receipt = suite.verify(kit, policy, [binary])
    if set(receipt["exports"]) != {name + "_" + fn for fn in outputs} or receipt["body_sha256"] != data["code"]:
        raise ValueError("unexpected exports or code in " + name)
    functions = []
    for fn, result in outputs.items():
        symbol = name + "_" + fn
        checked = receipt["exports"][symbol]
        project, = (app / "build/library-1").glob("*/" + fn)
        claims = {"program_machine_code", "program_sized", "pel_main_unique", "pel_main_unique_" + result}
        if set(checked["checked_theorems"]) != claims or checked["function_sha256"] != data["code"][symbol]:
            raise ValueError("missing contract or output check for " + symbol)
        functions.append((project, checked["function_sha256"]))
    return receipt, functions, binary


def library(system, suite):
    source = CHECK["ROOT"] / "examples/bytemap"
    receipt, functions, binary = linked_library(suite, "bytemap", {
        "map_put": "table", "map_read": "out", "map_delete": "table",
    })
    inputs = {p.name: p.read_bytes() for p in source.iterdir() if p.suffix in {".pel", ".peli"}}
    inputs["pel.toml"] = b'target = "function"\npath = "driver"\n'
    inputs["main.pel"] = (CHECK["ROOT"] / "hol/clients/map_take.pel").read_bytes()
    take = CHECK["project"](suite.work, "take", inputs)
    suite.run(suite.pel, "build", take)
    functions.append((take, system["sha"](take / "build/program.bin")))
    return receipt, check_native(binary), functions, inputs


def recovery(suite):
    source = CHECK["ROOT"] / "examples/kvprotocol"
    shutil.copytree(source, suite.work / "kvprotocol", ignore=shutil.ignore_patterns("build"))
    receipt, functions, binary = linked_library(suite, "kvlog", {"recover": "table"}, ("bytemap",))
    outcome = suite.run(binary).decode().strip()
    print("recovery", outcome, flush=True)
    project, _ = functions[0]
    inputs = {p.name: p.read_bytes() for p in project.iterdir() if p.suffix in {".pel", ".peli", ".toml"}}
    return dict(receipt=receipt, outcome=outcome), functions, inputs


def rejections(suite, inputs, program, log):
    read = inputs["map_read.pel"].replace(b"pub fn map_read", b"pub fn main")
    cases = (
        ("stale", inputs, "main.pel",
         b"let first = value[0] as usize;\n            let removed = map_delete(table, key);",
         b"let removed = map_delete(table, key);\n            let first = value[0] as usize;",
         ["error: main: no proof", "non-overlap of table and the live borrow value"]),
        ("unspecified", inputs | {"main.pel": read}, "main.pel",
         b"r == 0 ==> out[1..1 + out[0]] == map_value(table, key),", b"",
         ["error: exact mode: uniqueness unproved", "could not prove uniqueness of out"]),
        ("hash", inputs, "key_hash.pel", b"h * 31", b"h * 29",
         ["error: key_hash: no proof", "could not show: MOD (spec_key_prefix"]),
        ("offset", log, "main.pel", b"p = p + step - 1;", b"p = p + step - 2;",
         ["error: main: no proof", "could not show:", "spec_scanning"]),
        ("rejected", log, "advance.pel", b"return 3;", b"return 1;",
         ["error: advance: no proof", "could not show: 1 = spec_step_code"]),
        ("reply", program, "reply_value.pel", b"reply[0] = 0;", b"reply[0] = 1;",
         ["error: reply_value: no proof", "the ensures of reply_value at this return"]),
    )
    for label, source, filename, old, new, required in cases:
        if source[filename].count(old) != 1:
            raise ValueError("missing source for " + label)
        edited = source | {filename: source[filename].replace(old, new)}
        path = CHECK["project"](suite.work / label, "test", edited)
        CHECK["refusal"](suite, path, label, required)
        yield label


def changed_dependency(suite, previous):
    other = suite.work / "changed"
    for part in ("bytemap", "kvprotocol", "kvcli"):
        shutil.copytree(CHECK["ROOT"] / "examples" / part, other / part, ignore=shutil.ignore_patterns("build"))
    for name in ("key_hash.pel", "hash.peli"):
        path = other / "bytemap" / name
        source = path.read_text()
        if "* 31" not in source:
            raise ValueError("missing hash computation in " + name)
        path.write_text(source.replace("* 31", "* 29"))
    options = ["--app", other / "kvcli", "--jobs", suite.env["PEL_JOBS"], "--json"]
    draft = json.loads(suite.run(suite.pel, "policy", *options, "-o", other / "policy"))
    if draft["policy_sha256"] == previous["policy_sha256"] or draft["packages"] == previous["packages"]:
        raise ValueError("modified dependency retained the old package or policy identity")
    product = other / "product"
    suite.run(suite.pel, "build", *options, "--policies", suite.work / "kvcli-policies", "-o", product,
              reject="contract differs from policy")
    if product.exists():
        raise ValueError("published a rejected application")
    return draft["policy_sha256"]


def main():
    system, suite, verifier = CHECK["setup"]("Verify variable-length byte storage and its Linux command.")
    commands = system["COMMANDS"]
    system["LANGUAGE"]["branch_points"](suite)
    receipt, counts, functions, inputs = library(system, suite)
    print("native outcomes", counts, flush=True)
    recovered, logs, log = recovery(suite)
    functions.extend(logs)
    project = CHECK["ROOT"] / "examples/kvcli"
    _, sources, _, _, _ = commands["application_inputs"](project)
    shutil.copytree(project, suite.work / "source_kvcli", ignore=shutil.ignore_patterns("build"))
    app = commands["assemble_command"](suite, "kvcli")
    target = suite.work / "kvcli"
    image, artifact = CHECK["deliver"](system, suite, target, "empty")
    if (artifact["receipt"] != app["verification"] or artifact["sources"] != app["sources"]
            or artifact["sources"] != commands["sources"](project)):
        raise ValueError("packaged and direct builds differ")
    suite.guests.extend(cases(image))
    replay = commands["command_replay"](suite, [target], functions)
    print(replay, flush=True)
    data = dict(command=artifact, library=receipt, recovery=recovered, outcomes=counts, independent=replay,
                refused=list(rejections(suite, inputs, sources, log)), changed=changed_dependency(suite, app))
    CHECK["finish"](system, suite, verifier, data)


if __name__ == "__main__":
    main()
