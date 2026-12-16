from pathlib import Path
import re
import runpy

records = runpy.run_path(str(Path(__file__).with_name("fieldcheck.py")))
require = records["require"]
digest = records["digest"]

CALLS = {
    "vectors": {name: (name,) for name in ("push", "pop", "insert", "remove", "set", "get", "extend", "clear", "truncate", "reserve")},
    "vecuse": {"exchange": ("get", "set"), "replace": ("pop", "push"), "grow_push": ("push",)},
}

SEQUENCES = {"vectors": (114000, 3), "vecuse": (136857, 4)}


def invalid_inputs():
    def arena(body, result="(r: usize)"):
        return f"pub fn main(a: &mut arena [u8]) -> {result} {{ {body} }}\n"

    def window(code):
        return arena("with mut b = a.buffer(0, 1, 2) { " + code + " } else { return 0; } return 0;")

    def move(code):
        return window("if a.try_reserve(&mut own b, 4) { " + code + " }")

    def owner(condition, keyword="ensures"):
        return ("struct Bag { items: own [u8] }\n"
                "pub fn main(v: &mut Bag) -> (r: usize) " + keyword + " " + condition +
                " { return v.items.len(); }\n")

    blocked = "cannot free a borrowed arena buffer"
    cases = {
        "free": (window("a.free(b);"), blocked),
        "move": (window("let c = move b; a.free(c);"), blocked),
        "reserve": (move("a.free(b);"), blocked),
        "reserve_move": (move("let c = move b; a.free(c);"), blocked),
        "push": (move("with c = b.push(1) { a.free(c); return 0; } else { return 0; }"), blocked),
        "truncate": (move("with c = b.truncate(0) { a.free(c); return 0; } else { return 0; }"), blocked),
        "consume": (window("let c = move b; return b.len();"), "after owner b was moved"),
        "overlap": (window("with c = a.buffer(0, 0, 1) {} else {}"), "with live allocations"),
        "allocation": (arena("with b = a.alloc(1, 2) { with c = a.buffer(0, 1, 2) {} else {} } else {} return 0;"),
                       "with live allocations"),
        "escape": (arena("with b = a.buffer(0, 1, 2) { return b; } else { return; }", "(out: own a)"),
                   "cannot return a borrowed arena buffer"),
        "assigned": (arena("with mut b = a.buffer(0, 1, 2) { if a.try_reserve(&mut own b, 4) { let c = move b; return c; } return; } else { return; }", "(out: own a)"),
                     "cannot return a borrowed arena buffer"),
        "expired": (arena("with b = a.buffer(0, 1, 2) {} else {} return b.len();"), "borrowed part b is out of scope"),
        "capacity": (owner("forall i in 0..v.items.capacity(): v.items[i] == 0"), "may name spare capacity"),
        "old_capacity": (owner("forall i in 0..v.items.capacity(): old(v.items)[i] == 0"), "may name spare capacity"),
        "new_index": (owner("forall i in 0..v.items.len(): old(v.items)[i] == 0"), "may name spare capacity"),
        "old_spare": (owner("old(v.items).keeps_spare()"), "use keeps_spare() on an output buffer field"),
        "arena_prefix": ("pub fn main(a: &mut arena [u8]) -> (r: usize) ensures a.seq() == [] { return 0; }\n",
                         "seq() is for owned buffers in contracts"),
        "arena_spare": ("pub fn main(a: &mut arena [u8]) -> (r: usize) ensures a.keeps_spare() { return 0; }\n",
                        "use keeps_spare() on an output buffer field"),
        "data": ("struct Bag { items: own [u8] }\npub fn main(v: &mut Bag) -> (r: usize) { return v.items.seq().len(); }\n",
                 "seq() is for owned buffers in contracts"),
        "width": ("struct Bag { items: own [u16] }\npub fn main(v: &mut Bag) -> (r: usize) { return 0; }\n",
                  "u8 or u64"),
    }
    for kind in ("u32", "Pair"):
        extra = "struct Pair { x: u64 }\n" if kind == "Pair" else ""
        cases["element_" + kind] = (extra + cases["width"][0].replace("u16", kind), cases["width"][1])
    for name, (source, why) in cases.items():
        yield name, {"main.pel": source}, why


def faulty_code(s, roots):
    machine = runpy.run_path(str(Path(__file__).with_name("homescheck.py")))
    proof = machine["prove"]
    root = s.work / "altered-vectors"
    root.mkdir()
    denied = {}
    for name in ("push", "insert"):
        folder = roots["vectors_" + name + "8"]
        unit = "vec_" + name + "__pel_u8"
        text = (folder / (unit + "_code.thy")).read_text()
        code = machine["program"](text, unit)
        if name == "insert":
            candidates = [i for i, op in enumerate(code) if re.fullmatch(r"Addi [0-9]+ 3 1", op)]
            require(len(candidates) == 1, "cannot locate the insertion destination")
            at = candidates[0]
            code[at] = code[at][:-1] + "0"
        else:
            branches = [i for i, op in enumerate(code) if op.startswith("Bhs ")]
            require(len(branches) == 1, "cannot locate the capacity check")
            branch = branches[0]
            at = branch + machine["operands"](code[branch])[0] // 4
            require(code[at].startswith("Mov ") and code[at] == code[at - 2], "missing length on failure")
            code[at] = f"Movz {machine['operands'](code[at])[0]} 0"
        altered = machine["replace"](text, unit, code)
        reason = "the postcondition does not follow at the return"
        fresh = proof(s, root, "vectors", name, folder, unit + "_code", altered)
        proof(s, root, "vectors", name, folder, unit + "_body", (folder / (unit + "_body.thy")).read_text(), reason, fresh)
        denied[name] = reason
    return denied


def arenas(phase):
    return {phase + "_" + name + bits for name in CALLS[phase] if name in ("reserve", "grow_push") for bits in ("8", "64")}


def library(s, phase):
    s.example("vec")
    data, roots, _, _ = record_library(s, phase, phase, whole=arenas(phase), fixed=True)
    for symbol, folder in roots.items():
        outputs = data["exports"][symbol]["checked_theorems"]
        required = [t[:-5] for t in outputs if t.endswith("_kept") and t.startswith("pel_main_unique_")]
        if symbol in arenas(phase):
            require(not required, "arena did not specify the entire storage")
        else:
            require(len(required) == 1 and ("theorem " + required[0] + ":") in (folder / "main_facts.thy").read_text(),
                    "no proof of uniqueness for the entire buffer " + symbol)
    paths, depth = SEQUENCES[phase]
    result = dict(data, c_sequences=paths, c_depth=depth, rust_cases=65536, steps=24)
    if phase == "vectors":
        other = (roots["vectors_push64"] / "push64").read_bytes()
        result.update(c_single=4560, c_reserve=8580, c_random=16384, c_random_steps=48,
                      invalid=records["bad_programs"](s, phase, invalid_inputs), faulty=faulty_code(s, roots),
                      images=records["reject_images"](s, roots["vectors_push8"], "push8", phase, {"width": other}))
    else:
        result.update(c_grow=495, c_grow_steps=6, rust_grow_steps=8)
    return result


def vectors(s):
    return library(s, "vectors")


def vecuse(s):
    return library(s, "vecuse")


def checked(root, phase, data, commands):
    names = {phase + "_" + k + bits for k in CALLS[phase] for bits in ("8", "64")}
    raw, entries, units, sizes, evidence = records["checked_record_proofs"](root, data, phase, phase, len(names), arenas(phase))
    require(entries.keys() == names and data["translations"] >= 100 * len(names)
            and (data["c_sequences"], data["c_depth"]) == SEQUENCES[phase]
            and data["rust_cases"] == 65536 and data["steps"] == 24, "incomplete " + phase + " coverage")
    reasons = []
    if phase == "vectors":
        denied = {k: why for k, _, why in invalid_inputs()}
        require((data["c_random"], data["c_random_steps"]) == (16384, 48), "missing random paths")
        require(data["c_single"] == 4560 and data["c_reserve"] == 8580 and data["invalid"] == denied,
                "missing vector cases")
        reasons.extend(("vectors source " + name, why) for name, why in denied.items())
        faulty = {n: "the postcondition does not follow at the return" for n in ("push", "insert")}
        require(data["faulty"] == faulty, "missing vector instruction mutation")
        reasons.extend(("vectors " + n + " vec_" + n + "__pel_u8_body", why) for n, why in faulty.items())
        code = bytes.fromhex(data["images"]["original"])
        images = records["changed_code"](code)
        require(digest(code) == data["code"]["vectors_push8"] and len(code) == units["vectors_push8"]["image"][0]
                and data["code"]["vectors_push64"] != digest(code)
                and data["images"]["rejected"] == dict({n: digest(v) for n, v in images.items()},
                                                       width=data["code"]["vectors_push64"]),
                "wrong vector image mutations")
        reasons.extend(("vectors " + name, "buffer_machine differs from ") for name in (*images, "width"))
    else:
        require((data["c_grow"], data["c_grow_steps"], data["rust_grow_steps"]) == (495, 6, 8),
                "missing composed growth paths")
    refused = [(c["name"], c["rejection"]) for c in commands if c.get("rejection") and c["status"] == 1]
    require(sorted(reasons) == sorted(refused) and all(c["status"] == int("rejection" in c) for c in commands),
            "vector rejection evidence is incomplete")
    accepted = [c["name"] for c in commands if c["status"] == 0]
    required = ["policy " + phase + "lib", "build " + phase + "lib", "native", "rust", "replay",
                "replay " + phase + " functions"]
    if phase == "vectors":
        required += [f"vectors {k} vec_{k}__pel_u8_code" for k in ("insert", "push")]
    require(all(accepted.count(k) == 1 for k in required), "incomplete command coverage for " + phase)
    linked = [x["sha256"] for x in data["linked"]]
    require(sorted(x["platform"] for x in data["linked"]) == ["linux-arm64"] * 2 + ["macos-arm64"] * 2
            and len(set(linked)) == 4 and all(re.fullmatch(r"[0-9a-f]{64}", v) for v in linked), "missing vector callers")
    shared = {}
    for bits in ("8", "64"):
        for operation, calls in CALLS[phase].items():
            key = phase + "_" + operation + bits
            item = units[key]
            expected = {"main_body"}
            for callee in calls:
                name = "vec_" + callee + "__pel_u" + bits + "_body"
                expected.add(name)
                require(shared.setdefault(name, item["proofs"][name]) == item["proofs"][name], "different proofs for " + name)
                if callee in ("insert", "remove"):
                    expected.add("copy_within__pel_u" + bits + "_body")
                if operation in ("extend", "reserve", "grow_push"):
                    expected.add("copy_from__pel_u" + bits + "_body")
            require(item["bodies"].keys() == expected, "wrong specialization set for " + key)
    return dict(exports=len(entries), policy_sha256=digest(raw), c_sequences=data["c_sequences"], c_depth=data["c_depth"],
                rust_sequences=data["rust_cases"], rust_steps=data["steps"], translations=data["translations"],
                proof_sha256=evidence, body_bytes=sum(sizes.values()), linked=len(linked), rejected=len(reasons),
                independent=data["independent"], generic=shared)


def release_vectors(root, system, logs):
    result = {}
    for phase in CALLS:
        data = system[phase]
        row = checked(root, phase, data, [c for c in system["commands"] if c.get("phase") == phase])
        guests = [(i, r) for i, r in enumerate(system["linux_receivers"]) if r["name"] == phase]
        require({phase + "-host", phase + "-host-rust"} <= set(system["linux"]) and len(guests) == 1
                and all(r["phase"] == phase and r["policy_sha256"] == row["policy_sha256"]
                        and r["exports"] == row["exports"] and r["linked"] == 4
                        and r["images"] == [x["sha256"] for x in data["linked"]]
                        and f"PEL LINUX CHECKED /libraries-{i} 4" in logs.splitlines() for i, r in guests),
                "incomplete Linux callers for " + phase)
        result[phase] = row
    require(len(set(system["linux"])) == len(system["linux"])
            and f"PEL LINUX LIBRARIES {len(system['linux_receivers'])}" in logs.splitlines()
            and f"PEL LINUX PASS {len(system['linux'])}" in logs.splitlines(), "incomplete Linux coverage")
    first, second = (result[name]["generic"] for name in CALLS)
    require(len(first) == 20 and len(second) == 8 and second.items() <= first.items(),
            "the two consumers must share all eight common generic proofs")
    return result
