from copy import deepcopy
import hashlib
import json
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
helpers = runpy.run_path(str(HERE / "devloop_fixture.py"))
digest, replay = helpers["digest"], helpers["replay"]
plan = runpy.run_path(str(HERE / "codegen.py"))["proof_plan"]
vectors = json.loads((HERE / "fixtures/arm64-loops.json").read_bytes())

CASES = {
    "codegen": ("branch", "basic", "flow", "first_gap", 16416, 65536, 837),
    "integer": ("integer", "flow", "selected", "signed_pick", 3375, 65536, 1154),
    "loop": ("loop", "integer", "rotated", "zip_add", 4112, 16384, 758),
    "compose": ("compose", "loop", "inlined", "blend", 3375, 65536, 939),
    "packed": ("packed", "inline", "packed", "little16", 8224, 32768, 999),
    "stores": ("stores", "packed", "stores", "emit16", 8224, 32768, 1360),
    "ranges": ("ranges", "stores", "ranges", "from64", 8871, 32768, 1281),
    "bulk": ("ranges", "ranges", "bulk", "from8", 8871, 32768, 1281),
}
SIZES = {
    "integer": [(12, 8), (24, 8), (28, 12), (24, 12), (24, 12), (8, 8), (24, 12), (68, 12), (12, 8)],
    "compose": [(260, 12), (140, 12), (84, 84), (128, 12), (112, 12), (136, 8)],
    "packed": [(28, 28), (52, 36), (24, 8), (64, 12), (120, 8), (72, 16), (148, 12), (24, 24)],
    "stores": [(24, 12), (60, 12), (180, 12), (24, 24), (88, 36), (24, 16), (60, 16), (180, 16), (24, 24)],
    "ranges": [(88, 36), (108, 108), (96, 44), (96, 44), (144, 92), (144, 92)],
    "bulk": [(36, 36), (108, 76), (44, 44), (44, 76), (92, 92), (92, 160)],
}
ORACLES = {
    "integer": "0a317504dcf30a6f02ad18296c2c034dbcf9bdea1b32122014cc6751c61ffaeb",
    "packed": "26b9eda3fbd4d0a4ccc8fbbce7d1cdcc2a24b328e5cf6845f9c4d4d8eb289ab3",
    "stores": "95ae545e9e3fa5fdbfd52dbcce4ea0ba8a9a52f4d4d7cbb7acb97b422b7d60e0",
}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def image_hash(image):
    return hashlib.sha256(bytes.fromhex(image)).hexdigest()


def links(label, arches=("arm64",)):
    return [dict(platform=os + "-" + arch, sha256=digest(label, os, arch, lang))
            for os in ("linux", "macos") for arch in arches for lang in ("c", "rust")]


def receipt(spec, code):
    return dict(verified=True, target="pel-arm64-function-1", checked_theorems=list(spec["theorem_sha256"]),
                stack_bytes=spec["stack_bytes"], function_sha256=code, proofs=5, shared_model_proofs=1,
                inference_steps=100)


def code(mode, name):
    return {"arm64-function": mode["exports"][name]["function_sha256"]}


def refusal(name, rejection, **fields):
    return dict(name=name, rejection=rejection, status=1, **fields)


def receiver(system, library, phase, mode):
    policy = HERE / "clients" / (library + ".policy")
    images = [entry["sha256"] for entry in mode["linked"]]
    system["linux_log"].append(f"PEL LINUX CHECKED /libraries-{len(system['linux_receivers'])} 4")
    system["linux_receivers"].append(dict(name=library, phase=phase, images=images, linked=4,
                                          exports=len(mode["exports"]), policy_sha256=sha(policy)))


def case(label):
    if label == "call":
        return calls()
    if label == "atomic":
        return atomics()
    library, before, after, probe, c, rust, translations = CASES[label]
    policy = HERE / "clients" / (library + ".policy")
    entries = json.loads(policy.read_bytes())["exports"]
    sizes = dict(zip(sorted(entries), SIZES.get(label, [(16, 8)] * len(entries)), strict=True))
    if label == "loop":
        sizes = {n: tuple(len(vectors[n][mode]["bytes"]) // 2 for mode in (before, after)) for n in entries}
    stable = {n for n, (x, y) in sizes.items() if x == y}
    if label == "loop":
        stable = {"loop_mismatch", "loop_width"}
    system = dict(commands=[], linux=[], linux_receivers=[], linux_log=[])
    modes = {}
    for i, mode in enumerate((before, after)):
        symbols, proofs = {}, {}
        row = modes[mode] = dict(exports=symbols, proofs=proofs, sizes={n: v[i] for n, v in sizes.items()},
                                 independent=replay("all"), linked=links(mode), translations=translations)
        for name, spec in entries.items():
            units = plan(name, after, name in stable)
            symbols[name] = receipt(spec, digest(name, before if name in stable else mode))
            proofs[name] = {k: digest(name, k, before if k in units["same"] else mode)
                            for k in sorted(units["after" if i else "before"])}
        receiver(system, library, label, row)
        prefix = label if label == "bulk" else library
        system["linux"].extend([f"{prefix}-{mode}", f"{prefix}-{mode}-rust"])
        system["commands"].append(refusal("link", "linked bytes differ for " + library + "_", phase=label))

    def work(action):
        rows = {}
        for name in entries:
            units = plan(name, after, name in stable)
            changed = units.get(action, set())
            active = units["before" if action == "undo" else "after"]
            rows[name] = dict(regenerated=sorted(changed), reused=sorted(active - changed), bytes=128)
        return rows

    symbol = library + "_" + probe
    a, b = modes[before], modes[after]
    edits = {mode: code(row, symbol) for mode, row in modes.items()}
    edits.update(replay=replay(), bytes=list(sizes[symbol]))
    data = system[label] = dict(policy_sha256=sha(policy), modes=modes, c_cases=c, rust_cases=rust,
                                edits=edits, switches=dict(repeat=work("repeat"), undo=work("undo")))
    data[after + "_work"] = work("forward")
    if label in ORACLES:
        a["rules"] = {}
        b["oracle"] = dict(source_sha256=sha(HERE / "clients" / (label + ".s")),
                           image_sha256=ORACLES[label], bytes=sum(b["sizes"].values()))
        rules(system, label, a, b, edits, stable)
    if label == "loop":
        loops(data)
    if label == "compose":
        composition(system, a, b, edits)
    if library == "ranges":
        for row in (a, b):
            row["approvals"] = {n: [digest(n, k, after if row is b and n not in stable and label == "bulk" else before)
                                    for k in ("text", "lock")] for n in entries}
        build = ranges if label == "ranges" else bulk
        build(system, a, b, edits)
    return system


def repair(name):
    return dict(bytes=2048, sha256=digest(name), damaged_sha256=digest(name, "damaged"),
                recovered_sha256=digest(name), restored_sha256=digest(name))


def rules(system, label, a, b, edits, stable):
    users = sorted(b["exports"].keys() - stable)
    if label == "integer":
        system[label]["drivers"] = replay("all")
        groups = {"integerops": ("accum", "high", "join", "stride"), "choices": ("minimum", "priority", "same", "signed_pick")}
        b["rules"] = {key: dict(bytes=2048, users=["integer_" + n for n in names], sha256=digest(key))
                      for key, names in groups.items()}
        edits["rules"] = {k: repair(k) for k in b["rules"]}
        edits["reuse"] = {k: code(b, "integer_" + k) for k in ("same", "accum")}
        edits["boundary"] = dict(limit=3, below=edits["selected"], at_limit=edits["flow"],
                                 body=digest("small"), baseline=digest("large"))
        edits["guards"] = {k: dict(code=digest(k, "code"), body=digest(k, "body"), restored=6, bytes=n)
                           for k, n in (("inside", 128), ("outside", 152))}
        trial = {}
        for key, item in edits["guards"].items():
            proofs = {k: digest(key, k) for k in "main_code main_face main_facts main_shape program vocab_digits".split()}
            proofs["main_body"] = item["body"]
            trial[key] = dict(proof_sha256=proofs, code={"arm64-function": item["code"]}, status=0)
            trial[key + "_restore"] = dict(deepcopy(trial[key]), proofs=helpers["counts"]([], 6),
                                           labels_searched=0, prover_processes=0)
        system["features"] = dict(integer=dict(trials=[trial]))
        return
    stores = label == "stores"
    b["rules"] = {key: dict(users=users, bytes=2048, sha256=digest(key)) for key in ("packed", label)}
    if stores:
        a["updates"] = dict(users=sorted(b["exports"]), bytes=2048, sha256=digest("updates"))
        b["updates"] = deepcopy(a["updates"])
    edits["reused"] = code(b, "stores_send64" if stores else "packed_network64")
    edits["rule"] = repair(label)
    system["commands"].append(refusal("link without store rules" if stores else "link without byte rules",
                                      "main_body.lib was proved against a library that is missing or different"))


def loops(data):
    check = runpy.run_path(str(HERE / "loopcheck.py"))
    images = []
    for key, mode in data["modes"].items():
        mode["loops"] = {n: vectors[n][key].copy() for n in mode["exports"]}
        for name, image in mode["loops"].items():
            mode["exports"][name]["function_sha256"] = image_hash(image["bytes"])
        data["edits"][key] = code(mode, "loop_zip_add")
        images.append(dict(mode["loops"]["loop_zip_add"], body=digest("body", key)))
    data["edits"]["images"] = images
    selected = data["modes"]["integer"]["exports"].keys() - {"loop_width", "loop_mismatch"}
    data["profiles"] = check["compare_images"](data["modes"], selected)
    functions = {}
    for name, folder in check["EXIT_FUNCTIONS"].items():
        entry = functions[name] = {}
        stable = name in ("first_ge", "common_prefix")
        for mode in ("integer", "loop", "driver"):
            image = vectors[name]["integer" if mode == "integer" else "loop"]
            rules = [] if stable or mode == "integer" else ["branchops", "branchsteps"] if mode == "driver" else ["branchops"]
            same = ("main_face", "main_shape", "vocab_digits")
            units = [*same, "main_body", "main_code", "main_facts", "program"]
            if mode != "driver":
                units.append("main_steps")
            proofs = {k: digest(name, k, "integer" if k in same or stable and mode == "loop" else mode) for k in units}
            entry[mode] = dict(image, sha256=image_hash(image["bytes"]), size=len(image["bytes"]) // 2,
                               source=sha(ROOT / "examples" / folder / (name + ".pel")), proofs=proofs, rules=rules)
            if mode == "driver":
                entry[mode]["bound"] = None
    data["exits"] = dict(functions=functions, profiles=check["exit_profiles"](functions),
                         independent=replay("all"), translations=3117)


def composition(system, a, b, edits):
    for mode in (a, b):
        mode["locks"] = {n: [digest(n, "text"), digest(n, "lock")] for n in mode["exports"]}
        mode["images"] = {n: "0000018b" * (size // 4 - 1) + "c0035fd6" for n, size in mode["sizes"].items()}
        for n, body in mode["images"].items():
            mode["exports"][n]["function_sha256"] = image_hash(body)
    b["translations"] = 1078
    system["compose"]["instructions"] = {n: v // 4 for n, v in b["sizes"].items() if n != "compose_longest"}
    edits.update(loop=code(a, "compose_blend"), inlined=code(b, "compose_blend"),
                 changed={"arm64-function": digest("changed")},
                 same="main_body plus_body times_body pair_scale_face combined_entry_face".split())
    for reason in ("symbol is outside text: ", "linked bytes differ for "):
        system["commands"].append(refusal("replay", reason + "compose_blend"))
    for key in ("combined_entry_face", "program"):
        system["commands"].append(refusal("wrong entry " + key + ".thy",
                                          "combined_entry: implementation contract differs from main"))


OPERATIONS = {
    "from": ("copy_from", 1, "((2 + 7) + (7 * (r 6)))"),
    "fill": ("fill_range", 1, "((2 + 5) + (5 * (r 3)))"),
    "within": ("copy_within", 2, "((3 + 9) + (9 * (r 4)))"),
}


def range_steps(kind, width, bound=None):
    name, count, limit = OPERATIONS[kind]
    leaf = name + "__pel_u" + width
    return leaf, dict(theorem=f"pel_{leaf}_steps", loops=count, bound=bound or limit, shown=bound or limit)


def shared_units(width):
    return ["main_code", "main_shape", "vocab_digits",
            *(f"copy_from__pel_u{width}_{part}" for part in ("face", "shape", "code", "body", "facts"))]


def ranges(system, a, b, edits):
    a.update(entries=dict.fromkeys(a["exports"], "main"), bounds={}, rejected_steps=[], rejections=[])
    b.update(entries={}, rejected_steps=["ranges_within64", "ranges_within8"],
             rejections="slot ownership width instance writes spec".split())
    for op in OPERATIONS:
        for width in ("8", "64"):
            name = "ranges_" + op + width
            leaf, a["bounds"][name] = range_steps(op, width)
            b["entries"][name] = "main" if name == "ranges_fill8" else leaf
    b["bounds"] = deepcopy(a["bounds"])
    edits.update(changed=edits["stores"], sibling=code(b, "ranges_from8"), same=shared_units("64"))
    failures = {"wrong buffer alias": "the same slice is passed as both & and &mut",
                "wrong buffer overflow": "the requires of copy_within__pel_u8 at this call",
                "wrong buffer failure": "the ensures of main at this return",
                "wrong range instance": "linked type instances differ from calls"}
    failures.update({"wrong range " + k: "slice layout differs from its concrete types" for k in ("slot", "ownership", "width")})
    failures.update({"wrong range " + k: "forwarded entry does not preserve the contract" for k in ("spec", "writes")})
    failures.update({"shorter step count " + n: "arith cannot prove this" for n in b["rejected_steps"]})
    system["commands"].extend(refusal(k, v) for k, v in failures.items())
    policy = HERE / "clients/rangebuf.policy"
    buf = system["ranges"]["buffers"] = dict(policy_sha256=sha(policy), translations=1305, functions={}, exports={},
                                            rejections=["alias", "overflow", "failure"], independent=replay("all"),
                                            linked=links("rangebuf"), c_cases=5985, rust_cases=16384)
    for name, spec in json.loads(policy.read_bytes())["exports"].items():
        width = "64" if name.endswith("64") else "8"
        modules = ["main", "copy_within__pel_u" + width, "fill_range__pel_u" + width]
        units = [m + "_" + key for m in modules for key in ("body", "face", "facts", "code", "shape")]
        buf["functions"][name] = dict(bytes=32, proofs={k: digest(name, k) for k in ["program", *units]})
        buf["exports"][name] = receipt(spec, digest(name))
    receiver(system, "rangebuf", "ranges", buf)
    system["linux"].extend(["rangebuf-host", "rangebuf-host-rust"])


def bulk(system, a, b, edits):
    check = runpy.run_path(str(HERE / "bulkcheck.py"))["checked_image"]
    next_state = "the next state needs"
    after = "loop invariant after the body"
    refusals = {
        "copy": {**dict.fromkeys(("exit", "cut", "branch"), next_state),
                 **dict.fromkeys(("read", "write", "advance", "tail"), after), "missing": "bulk_limit_8"},
        "fill": {**dict.fromkeys(("exit", "branch"), next_state),
                 **dict.fromkeys(("cut", "broadcast"), "the loop invariant on entry"),
                 **dict.fromkeys(("write", "advance", "tail", "scalar"), after),
                 "missing": "bulk_repeat_value", "mask": "does not give a state"},
        "within": {**dict.fromkeys("back_exit back_guard front_exit front_guard back_word back_byte".split(), next_state),
                   **dict.fromkeys("back_read back_write front_read front_write front_word front_byte missing".split(), after),
                   "direction": "loop invariant on entry"},
    }
    for key, reasons in refusals.items():
        reasons["budget"] = "arith cannot prove this"
        copy = key == "copy"
        op = "from" if copy else key
        name = "ranges_" + op + "8"
        image = b["image" if copy else key] = dict(vectors[key], rejections=reasons)
        value = b["exports"][name]["function_sha256"] = image_hash(image["bytes"])
        image["costs"] = check(image, value, b["sizes"][name], fill=key == "fill", within=key == "within")
        steps = "steps" if copy else key + "_steps"
        leaf, a[steps] = range_steps(op, "8")
        _, b[steps] = range_steps(op, "8", image["bound"])
        for issue, reason in reasons.items():
            unit = leaf + ("_steps" if issue == "budget" else "_body")
            system["commands"].append(refusal(f"{key} {issue} {unit}", reason, phase="bulk"))
        if copy:
            edits.update(bulk=code(b, name), changed={"arm64-function": digest("changed")},
                         rule=dict(repair(key), direct={"arm64-function": digest("direct")}),
                         same=shared_units("8") + [leaf + "_steps"], sibling=code(b, "ranges_from64"))
        else:
            first, *others = ("offset", "interval", "zero", "repeat") if key == "fill" else ("same", "offset", "rotated")
            edits[key] = dict(bulk=code(b, name), ranges=code(a, name), shared=digest(key), restored=digest(key),
                              damaged=digest("damaged", key), changed={"arm64-function": digest("changed", key)},
                              direct={first: value, **{k: digest(key, k) for k in others}}, replay=replay("all"))


def calls():
    functions = {"calls_sum_six": ["triple", "together"], "calls_byte_pair": ["get_byte"],
                 "calls_read_next": ["get_word"], "calls_flag": ["select_one"]}
    arches = ("arm64", "x86_64")
    claims = "program_machine_code program_sized pel_main_unique xprogram_machine_code xprogram_sized".split()
    data = dict(policy_sha256=digest("calls"), code={}, exports={}, bodies={}, x86_bytes=dict.fromkeys(functions, 64),
                linked=links("calls", arches), translations=550, c_cases=65536, rust_cases=65536, independent=replay("all"),
                instructions="frame save slot fill call rel32 sign release ret depth entry".split(),
                rejected="disabled duplicate flag wide mutable narrow arity recursion branch live approval".split())
    for i, name in enumerate(sorted(functions)):
        data["bodies"][name] = {f"xunit_{n}_x64": digest(name, n) for n in ["main", *functions[name]]}
        data["code"][name] = digest(name)
        data["exports"][name] = dict(verified=True, target="pel-arm64-x86_64-function-1", checked_theorems=claims.copy(),
                                     stack_bytes=96, x86_64_stack_bytes=32, x86_64_sha256=digest(name, "x86"),
                                     proofs=11, inference_steps=123, shared_model_proofs=int(i > 0), function_sha256=digest(name))
    original = {"arm64-function": digest("calls_sum_six"), "x86_64-function": digest("calls_sum_six", "x86")}
    data["edits"] = dict(original=original, replacement={"x86_64-function": digest("replacement")},
                         stack=32, bytes=[64, 80], replay=replay())
    records = {k: dict(verified=True, policy_sha256=digest("policy"), x86_64_sha256=digest(k), x86_64_stack_bytes=32)
               for k in ("initial", "relinked")}
    data["relocation"] = dict(receipts=records, before=[4, 12], after=[8, 12], growth=4,
                              delivery="absent unrelated displacement return model depth omitted contract claim unreported shorter deeper".split(),
                              repaired="xunit_main_x64.holproof xunit_late_x64.lib xunit_main_x64.uses xprogram.bin".split())
    return dict(calls=data, linux=[f"calls-{k}{suffix}" for k in arches for suffix in ("", "-rust")],
                linux_log=["PEL LINUX ROSETTA calls-x86_64" + suffix for suffix in ("", "-rust")],
                linux_receivers=[dict(name="calls", exports=4, linked=8, policy_sha256=data["policy_sha256"])],
                commands=[refusal("link", "linked bytes differ for calls_sum_six")])


def atomics():
    clients = ["atomic-host-c", "atomic-host-rust", "atomic-c", "atomic-rust"]
    links = [dict(platform=("macos" if "-host-" in n else "linux") + "-arm64", path=n, sha256=digest(n)) for n in clients]
    names = ("atomicfifo", "atomicrefs")
    claims = ("program_machine_code program_sized pel_main_unique lse_finite lse_linked atomic_machine_code "
              "atomic_made atomic_sized atomic_requires lse_ldar_decode lse_casal_decode").split()
    receipts = [dict(verified=True, symbol="pel_" + n, linked=deepcopy(links), target="pel-arm64-lse-atomic-1",
                     checked_theorems=claims.copy(), proofs=12, inference_steps=100, shared_model_proofs=0,
                     stack_bytes=64, function_sha256=digest(n), policy_sha256=digest(n, "policy")) for n in names]
    cases = {}
    for key, schedules, retries, aba, maximum, outcomes in (
            ("queue", 176, 278, 0, 3, [0, 2, 258]), ("replacement", 226, 460, 4, 3, [0]),
            ("retirement", 15252, 53344, 360, 5, [458752]), ("saturation", 114, 118, 2, 2, [524286, 524287])):
        cases[key] = dict(schedules=schedules, retries=retries, aba=aba, max_retries=maximum, outcomes=outcomes)
    rejected = "stale-success failure-write lost-retry inverted wrong-return unobserved program-order wrong-generation resurrect overflow"
    development = {k: {"arm64-lse-atomic": digest(name)} for k, name in
                   zip(("fifo", "references", "changed"), (*names, "edit"))}
    development.update(replay=replay(), references_replay=replay())
    data = dict(links=deepcopy(receipts), shared=[0, 1], wrapper_bytes=92, messages=65536, leases=32768, generations=8,
                translations=308, independent=replay("all"), histories=dict(cases=cases, rejected=rejected.split()),
                source="slice missing narrow result trust partial portable timing relaxed free counted target".split(),
                instructions="plain-load no-acquire no-release expected desired address width return-address stack branch callback".split(),
                repaired="lse.lib lse.holproof lse.uses lse.thy .extension.seal atomic.bin".split(),
                rejected=("missing unrelated load compare retry body target model contract atomic_machine_code symbol "
                          "wrong-policy wrong-stack no-model name no-symbol both macos linux elf stale").split(),
                laws=dict(atomicfifo=["fifo_machine", "fifo_history", "fifo_order"],
                          atomicrefs=["refs_machine", "refs_retired", "refs_last"]), development=development)
    return dict(atomics=data, linux=clients[2:], linux_atomics=receipts,
                linux_builds={n: dict(receipt_sha256=digest(n, "receipt")) for n in names},
                linux_log=["PEL LINUX ATOMICS 2", *(f"PEL LINUX CHECKED /atomics-{i} 4" for i in range(2)),
                           *("PEL LINUX PRODUCED " + n + " " + digest(n) for n in names)],
                commands=[refusal("law", k + "_machine:") for k in ("fifo", "refs")])
