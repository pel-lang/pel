import json
from pathlib import Path
import runpy
import shutil


ROOT = Path(__file__).resolve().parents[1]
H = runpy.run_path(str(ROOT / "hol/heapcheck.py"))
F = H["FW"]["F"]
PACKAGES = ["slicefns"]
OUT = "&mut [u64]"
SPECS = {
    "lendlib_clip": (["&[u64]", "&[u8]", "usize", OUT], "pel__loan_1_ref", 176),
    "lendlib_field": (["usize", "&[u8]", "usize", OUT], "pel__loan_1_ref", 224),
    "lendlib_prefix": (["&[u64]", "usize", OUT], "pel__loan_0_ref", 32),
    "lendlib_room": (["&mut [u64]", "usize", OUT], "s,pel__loan_0_mut", 32),
    "lendlib_seek": (["&[u64]", "usize", "usize", OUT], "pel__loan_0_ref", 224),
    "lendlib_span": (["usize", "&mut [u8]", "usize", OUT], "s,pel__loan_1_mut", 128),
    "lendlib_split": (["&[u8]", "usize", OUT], "pel__loan_0_ref", 32),
    "lendlib_stamp": (["&[u64]", "&mut [u8]", "usize", "usize", OUT], "s,pel__loan_1_mut", 160),
    "lendlib_tail": (["&[u8]", "usize", OUT], "pel__loan_0_ref", 32),
    "lendlib_words": (["&[u64]", "usize", OUT], "pel__loan_0_ref", 32),
}
PAIRS = {name: F["slice_result"](params, out) for name, (params, out, _) in SPECS.items()}
CALLS = dict.fromkeys(SPECS, ())
CALLS["lendlib_field"] = ("before__pel_u8", "crop__pel_u8")
CALLS["lendlib_seek"] = ("before__pel_u64", "crop__pel_u64")


def failed(name="main", what="return"):
    return ("proof", "PEL_FAST=1: the first goal that failed is above", [name, what])


EDITS = {
    "source": ("clip", "main.pel", "return &s[extra..s.len()]", "return &cap[0..cap.len()]",
               ("build", "returned range must borrow s with its declared permission")),
    "lifetime": ("clip", "main.pel", "cap: &'b", "cap: &'a",
                 ("build", "the return lifetime must identify exactly one input slice")),
    "mutable": ("tail", "main.pel", "(part: &'a [u8])", "(part: &'a mut [u8])",
                ("build", "the returned slice changes element type or borrowing permission")),
    "element": ("words", "main.pel", "(part: &'a [u64])", "(part: &'a [u8])",
                ("build", "the returned slice changes element type or borrowing permission")),
    "past": ("tail", "main.pel", "&s[i..s.len()]", "&s[i..s.len() + 1]", failed("main", "assert")),
    "offset": ("words", "main.pel", "&s[i..s.len()]", "&s[0..s.len()]", failed()),
    "count": ("clip", "main.pel", "extra + cap.len()]", "extra]", failed()),
    "search": ("split", "main.pel", "== delimiter { return", "!= delimiter { return", failed("main", "after_body")),
    "start": ("field", "main.pel", "(s, start)", "(s, 0)", failed("main", "assert")),
    "key": ("field", "main.pel", "(rest, delimiter)", "(rest, 0)", failed()),
    "shift": ("seek", "main.pel", "&s[skip + head.len()..s.len()]", "&s[head.len()..s.len()]", failed()),
    "reach": ("seek", "main.pel", "forall j in skip..part.offset()", "forall j in 0..part.offset()", failed()),
    "shared": ("room", "main.pel", "s: &'a mut [u64]", "s: &'a [u64]",
               ("build", "the returned slice changes element type or borrowing permission")),
    "spill": ("stamp", "main.pel", "s[start + i] = value as u8;", "s[i] = value as u8;", failed("main", "after_body")),
    "edge": ("span", "main.pel", "&mut s[start..start + count]", "&mut s[start..start + count + 1]", failed("main", "return")),
    "helper": ("field", "crop.pel", "return &s[i..s.len()]", "return &s[0..s.len()]", failed("crop__pel_u8")),
}
OTHER = "Result<usize, usize> (payload, tag)"
ALTER = {
    "origin": ("field", {"result": "&[u8] (from argument 1, pointer, length)"}, "public slice origin or element type differs"),
    "element": ("field", {"result": "&[u64] (from argument 2, pointer, length)"}, "public slice origin or element type differs"),
    "kind": ("field", {"result": OTHER}, "public slice origin or element type differs"),
    "slot": ("field", {"output": "pel__loan_0_ref"}, "invalid returned slice source"),
    "payload": ("field", {"output": "pel__outcome_payload"}, "missing public slice source"),
    "source": ("clip", {"output": "pel__loan_0_ref", "result": "&[u64] (from argument 1, pointer, length)"},
               "missing checked theorem pel_main_unique_pel__loan_0_ref"),
    "width": ("clip", {"parameters": ["&[u8]", "&[u8]", "usize", OUT]}, "function parameters differ from policy"),
    "write": ("field", {"parameters": ["usize", "&mut [u8]", "usize", OUT]}, "invalid Result storage"),
    "buffer": ("field", {"parameters": ["usize", "&[u8]", "usize", "&[u64]"]}, "invalid Result storage"),
    "permit": ("span", {"result": "&[u8] (from argument 2, pointer, length)"}, "public slice origin or element type differs"),
    "owner": ("span", {"output": "pel__loan_1_mut"}, "unexpected slice source type"),
    "reader": ("span", {"output": "s,pel__loan_1_ref"}, "invalid Result storage"),
    "other": ("stamp", {"output": "s,pel__loan_0_mut"}, "invalid Result storage"),
    "frame": ("field", {"stack_bytes": 240}, "stack requirement differs from policy"),
    "short": ("field", {"stack_bytes": 16}, "invalid public Result layout"),
    "stack": ("field", {"stack_argument_words": 1}, "invalid public Result layout"),
}


def mutations(raw):
    for case, (name, changes, reason) in ALTER.items():
        policy = json.loads(raw)
        policy["exports"]["lendlib_" + name].update(changes)
        yield case, F["canonical"](policy), reason


def lendlib(s):
    result = H["exercise"](s, record_project, "lendlib", "lendlib", PACKAGES, EDITS, (),
                           {"PEL_FAST": "1", "PEL_NO_DIAGNOSE": "1"}, pairs=PAIRS)
    folder = s.work / "lendlib-altered"
    folder.mkdir()
    shutil.copytree(s.work / "lendlib.kit/proofs", folder / "proofs")
    rejected = {}
    for case, data, reason in mutations((s.share / "hol/clients/lendlib.policy").read_bytes()):
        altered = s.work / ("lendlib-" + case + ".policy")
        altered.write_bytes(data)
        s.run(s.verifier, "--assemble-library", folder, "--policy", altered, env={"PATH": "/no-tools"},
              reject=reason, name="lendlib policy " + case)
        H["require"]([f.name for f in folder.iterdir()] == ["proofs"], "emitted rejected slice library")
        rejected[case] = F["digest"](data)
    return dict(result, rejected=rejected)


def release_lendlib(root, system, logs):
    changed = list(mutations((root / "hol/clients/lendlib.policy").read_bytes()))
    H["require"](system["lendlib"]["rejected"] == {k: F["digest"](b) for k, b, _ in changed},
                 "different rejected slice entries")
    return H["validate"](root, system, logs, "lendlib", "lendlib", PACKAGES, SPECS, CALLS, EDITS, ["digits"], pairs=PAIRS,
                         extra=[("lendlib policy " + k, r) for k, _, r in changed])
