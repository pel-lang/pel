import json
from pathlib import Path
import runpy
import shutil


ROOT = Path(__file__).resolve().parents[1]
H = runpy.run_path(str(ROOT / "hol/heapcheck.py"))
F = H["FW"]["F"]
SLOT = "pel__outcome_payload"
SPECS = {
    "pairlib_checked_add": (["usize"] * 3 + ["&mut [u64]"], SLOT, 32),
    "pairlib_extent": (["usize"] * 2 + ["&mut [u64]"], SLOT, 224),
    "pairlib_lookup": (["&[u8]", "&[u64]", "usize", "usize", "&mut [u64]"], SLOT, 32),
    "pairlib_read_be32": (["&[u8]", "usize", "usize", "&mut [u64]"], SLOT, 128),
    "pairlib_read_or": (["&[u8]", "usize", "usize"], "", 208),
    "pairlib_word_at": (["usize", "&[u64]", "usize", "&mut [u64]"], SLOT, 32),
}
PAIRS = {name: "Result<usize, usize> (payload, tag)" for name, (_, out, _) in SPECS.items() if out == SLOT}
PAIRS["pairlib_read_be32"] = "Result<u32, usize> (payload, tag)"
CALLS = dict.fromkeys(SPECS, ())
CALLS["pairlib_extent"] = tuple("try_" + name + "__pel_u32" for name in ("extent", "add", "number"))
CALLS["pairlib_read_be32"] = ("take_be32",)
CALLS["pairlib_read_or"] = ("read_be32", "take_be32")

FAIL = ("proof", "main: no proof on the new path", ["main", "return"])
EDITS = {
    "data": ("checked_add", "main.pel", "return Ok(x + y)", "return Ok(x)", FAIL),
    "tag": ("checked_add", "main.pel", "return Err(reason)", "return Ok(reason)", FAIL),
    "reason": ("word_at", "main.pel", "return Err(reason)", "return Err(0)", FAIL),
    "length": ("lookup", "main.pel", "if key >= data.len()", "if key > data.len()", ("build", FAIL[1])),
    "value": ("lookup", "main.pel", "return Ok(data[key] as usize)", "return Ok(key)", FAIL),
    "propagate": ("read_be32", "main.pel", "take_be32(b, i, reason)?", "take_be32(b, i, 0)?", FAIL),
    "helper": ("extent", "main.pel", "try_extent::<u32>", "try_extent::<u16>", FAIL),
    "fallback": ("read_or", "main.pel", "return reason;", "return 0;", FAIL),
    "width": ("word_at", "main.pel", "reason: usize", "reason: u32",
              ("build", "the ARM64 Result entry takes usize and shared u8 or u64 slices")),
    "budget": ("lookup", "main.pel", "reason: usize", "reason: usize, extra: usize",
               ("build", "the ARM64 Result entry takes up to six argument registers")),
}
ALTER = {
    "registers": ("abi", "arm64-registers-1", "expected a canonical Pel ARM64 library policy"),
    "layout": ("result", "Result<usize, usize> (tag, payload)", "unknown function result type"),
    "narrow": ("result", "Result<u16, usize> (payload, tag)", "function result type differs from policy"),
    "frame": ("stack_bytes", 48, "stack requirement differs from policy"),
    "short": ("stack_bytes", 16, "invalid public Result layout"),
    "tag": ("output", "user", "invalid public Result layout"),
    "stack": ("stack_argument_words", 1, "invalid public Result layout"),
    "width": ("parameters", ["&[u64]", "&[u64]", "usize", "usize", "&mut [u64]"], "function parameters differ from policy"),
    "buffer": ("parameters", ["&[u8]", "&[u64]", "usize", "usize", "&[u64]"], "invalid Result storage"),
}


def mutations(raw):
    for case, (key, value, reason) in ALTER.items():
        policy = json.loads(raw)
        item = policy if key == "abi" else policy["exports"]["pairlib_read_be32" if case == "narrow" else "pairlib_lookup"]
        item[key] = value
        yield case, F["canonical"](policy), reason


def pairlib(s):
    result = H["exercise"](s, record_project, "pairlib", "pairlib", ("integers",), EDITS, (),
                           {"PEL_FAST": "1", "PEL_NO_DIAGNOSE": "1"}, pairs=PAIRS)
    folder = s.work / "pairlib-altered"
    folder.mkdir()
    shutil.copytree(s.work / "pairlib.kit/proofs", folder / "proofs")
    rejected = {}
    for case, data, reason in mutations((s.share / "hol/clients/pairlib.policy").read_bytes()):
        altered = s.work / ("pairlib-" + case + ".policy")
        altered.write_bytes(data)
        s.run(s.verifier, "--assemble-library", folder, "--policy", altered, env={"PATH": "/no-tools"},
              reject=reason, name="pairlib policy " + case)
        H["require"]([f.name for f in folder.iterdir()] == ["proofs"], "emitted rejected Result library")
        rejected[case] = F["digest"](data)
    return dict(result, rejected=rejected)


def release_pairlib(root, system, logs):
    changed = list(mutations((root / "hol/clients/pairlib.policy").read_bytes()))
    H["require"](system["pairlib"]["rejected"] == {k: F["digest"](b) for k, b, _ in changed},
                 "different rejected Result entries")
    return H["validate"](root, system, logs, "pairlib", "pairlib", ("integers",), SPECS, CALLS, EDITS, [], pairs=PAIRS,
                         extra=[("pairlib policy " + k, r) for k, _, r in changed])
