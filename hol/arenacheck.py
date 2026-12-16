import json
from pathlib import Path
import re
import runpy

records = runpy.run_path(str(Path(__file__).with_name("fieldcheck.py")))
require = records["require"]
digest = records["digest"]


def invalid_inputs():
    def example(body, result="(r: usize)", extra="", contract="ensures r == 0"):
        return f"pub fn main(a: &mut arena [u8]{extra}) -> {result} {contract} {{ {body} }}\n"

    def hold(body):
        return example(f"with mut b = a.alloc(1, 1) {{ {body} }} else {{ return 0; }}")

    def producer(body):
        return example(body, "(out: own a)", contract="")

    cases = {
        "forged": (example("return a[0];"), "through an allocation"),
        "move": (example("let c = move a; return 0;"), "cannot move an arena"),
        "twice": (hold("a.free(b); a.free(b); return 0;"), "was freed"),
        "retired": (hold("a.free(b); return b[0] as usize;"), "was freed"),
        "origin": (example("with b = a.alloc(0, 1) { z.free(b); return 0; } else { return 0; }",
                           extra=", z: &mut arena [u8]"), "not allocated by z"),
        "borrow": (hold("return leak(&mut a);"), "cannot lend"),
        "implicit": (hold("if b.try_reserve(4) { return 0; } else { return 0; }"), "use a.try_reserve"),
        "order": (hold("with c = a.alloc(0, 1) { a.free(b); return 0; } else { return 0; }"), "free the last allocation"),
        "reset": (example("let m = a.mark(); with b = a.alloc(1, 1) { a.reset(m); return b.len(); } else { return 0; }"),
                  "allocations live"),
        "stale": (example("let m = a.mark(); let n = a.mark(); a.reset(m); a.reset(n); return 0;"), "not a live mark"),
        "after": (example("let m = a.mark(); a.reset(m); return m;"), "was reset"),
        "mark_alias": (example("let m = a.mark(); let n = m; a.reset(n); return 0;"), "arena mark"),
        "inconsistent": (example("let m = a.mark(); if a.len() == 0 { a.reset(m); } return 0;"), "inconsistent use"),
        "wrong_return": (producer("return 1;"), "return an allocation"),
        "cursor": (producer("with b = a.alloc(0, 1) { return; } else { return; }"), "the postcondition does not follow at the return"),
        "changed": (producer("with b = a.alloc(1, 1) { b[0] = 1; a.free(b); return; } else { return; }"),
                    "the postcondition does not follow at the return"),
        "overlap": (producer("with b = a.alloc(1, 1) { with c = a.alloc(0, 1) { return b; } else { return b; } } else { return; }"),
                    "this assert needs a proof"),
        "skip": (producer("with b = a.alloc(0, 1) { with c = a.alloc(1, 1) { return c; } else { return b; } } else { return; }"),
                 "this assert needs a proof"),
    }
    for label, (text, reason) in cases.items():
        yield label, {"main.pel": text}, reason
    take = producer("with b = a.alloc(0, 0) { return b; } else { return; }").replace("fn main", "fn take")
    caller = example("with b = take(&mut a) { a.free(b); return 0; } else { return 0; }")
    yield "ignored", {"main.pel": example("return take(&mut a);"), "take.pel": take}, "returns an allocation"
    yield "pretend", {"main.pel": caller, "take.pel": example("return 0;").replace("fn main", "fn take")}, "must return an allocation"
    yield "width", {"main.pel": caller, "take.pel": take.replace("[u8]", "[u64]")}, "owner record layout"
    hidden = example("let pel__receive_0_a_1 = take(&mut a); return pel__receive_0_a_1;",
                     contract="ensures r == 1, a.len() == old(a).len(), forall i in 0..a.capacity(): a[i] == old(a)[i]")
    yield "hidden", {"main.pel": hidden, "take.pel": take}, "reserved for ownership"
    yield "entry", {"main.pel": producer("let pel__entry_cursor = a.len(); return;")}, "reserved for ownership"
    yield "two_arenas", {"main.pel": example("with b = take(&mut a, &mut other) {} else {} return 0;",
                          extra=", other: &mut arena [u8]"), "take.pel": take}, "one arena"
    for label, kind, bindings, body, reason in [
        ("raw", "&mut [u8]", "", "return data.len();", "lent to an arena"),
        ("raw_store", "&mut [u8]", "", "data[0] = 0; return 0;", "lent to an arena"),
        ("loan", "&mut [u8]", "let y = &mut data[0..0];", "return y.len();", "lent to an arena"),
        ("shared", "&[u8]", "", "return a.len();", "cannot borrow a writable part of read-only"),
        ("readonly", "&mut [u8]", "let view = &data[0..0];", "return a.len();", "cannot borrow a writable part of read-only"),
        ("double", "&mut [u8]", "", "with mut z = data.arena(0) {} else {} return 0;", "lent to an arena"),
    ]:
        base = "view" if label == "readonly" else "data"
        code = (f"pub fn main(data: {kind}) -> (r: usize) ensures r == 0, "
                f"forall i in 0..data.len(): data[i] == old(data)[i] "
                f"{{ {bindings} with mut a = {base}.arena(0) {{ {body} }} else {{ return 0; }} }}\n")
        yield label, {"main.pel": code}, reason


def arenas(s):
    data, roots, _, _ = record_library(s, "arenas", "arenas", whole=True)
    return dict(data, c_cases=168000, c_sequences=36288, rust_cases=65536, steps=24,
                invalid=records["bad_programs"](s, "arenas", invalid_inputs),
                images=records["reject_images"](s, roots["arenas_take"], "take", "arenas"))


def checked_arenas(root, data, commands):
    raw, entries, units, sizes, evidence = records["checked_record_proofs"](root, data, "arenas", "arenas", 12, whole=True)
    require(data["translations"] >= 1000 and data["c_cases"] == 168000 and data["c_sequences"] == 36288
            and data["rust_cases"] == 65536 and data["steps"] == 24, "incomplete arena tests")
    denied = {name: why for name, _, why in invalid_inputs()}
    require(data["invalid"] == denied, "wrong allocation source rejections")
    reasons = [("arenas source " + k, why) for k, why in denied.items()]
    code = bytes.fromhex(data["images"]["original"])
    images = records["changed_code"](code)
    require(digest(code) == data["code"]["arenas_take"] and len(code) == units["arenas_take"]["image"][0]
            and data["images"]["rejected"] == {n: digest(v) for n, v in images.items()}, "wrong allocation image mutations")
    reasons.extend(("arenas " + n, "buffer_machine differs from ") for n in images)
    refused = [(c["name"], c["rejection"]) for c in commands if c.get("rejection") and c["status"] == 1]
    require(sorted(reasons) == sorted(refused) and all(c["status"] == int("rejection" in c) for c in commands),
            "allocation rejection evidence is incomplete")
    linked = [x["sha256"] for x in data["linked"]]
    require(sorted(x["platform"] for x in data["linked"]) == ["linux-arm64"] * 2 + ["macos-arm64"] * 2 and
            len(set(linked)) == 4 and all(re.fullmatch(r"[0-9a-f]{64}", v) for v in linked), "missing allocation callers")
    for kind, elem in (("", "u8"), ("_words", "u64")):
        moved = units["arenas_relocate" + kind]["bodies"]
        require("copy_from__pel_" + elem + "_body" in moved, "missing typed relocation proof")
        require(set(units["arenas_grow" + kind]["bodies"]) == {"main_body"}, "unnecessary copy in top allocation")
        require("take" + kind + "_body" in units["arenas_roundtrip" + kind]["bodies"], "missing allocation handoff proof")
    return dict(exports=len(entries), policy_sha256=digest(raw), c_cases=data["c_cases"], c_sequences=data["c_sequences"],
                rust_sequences=data["rust_cases"], rust_steps=data["steps"], translations=data["translations"],
                proof_sha256=evidence, body_bytes=sum(sizes.values()), linked=len(linked), rejected=len(reasons),
                independent=data["independent"])


def release_arenas(root, system, logs):
    data = system["arenas"]
    result = checked_arenas(root, data, [c for c in system["commands"] if c.get("phase") == "arenas"])
    guests = [(i, r) for i, r in enumerate(system["linux_receivers"]) if r["name"] == "arenas"]
    require({"arenas-host", "arenas-host-rust"} <= set(system["linux"]) and len(guests) == 1
            and all(r["phase"] == "arenas" and r["policy_sha256"] == result["policy_sha256"]
                    and r["exports"] == result["exports"] and r["linked"] == 4
                    and r["images"] == [x["sha256"] for x in data["linked"]]
                    and f"PEL LINUX CHECKED /libraries-{i} 4" in logs.splitlines() for i, r in guests),
            "incomplete Linux allocation callers")
    return result
