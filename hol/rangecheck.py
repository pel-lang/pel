from pathlib import Path
import runpy


ROOT = Path(__file__).resolve().parents[1]
H = runpy.run_path(str(ROOT / "hol/heapcheck.py"))
PACKAGES = ["slicefns"]
SPECS = {
    "rangelib_first": (["&[u8]", "&[u64]", "usize", "usize"], "", 208),
    "rangelib_lookup": (["&[u8]", "usize", "usize", "&mut [u64]"], "pel__outcome_payload", 176),
    "rangelib_peek": (["&[u64]", "usize", "&mut [u64]"], "pel__outcome_payload", 144),
    "rangelib_replace": (["&mut [u8]", "usize", "usize", "usize"], "s", 288),
    "rangelib_store": (["&mut [u64]", "usize", "usize"], "s", 160),
}
PAIRS = {
    "rangelib_lookup": "Result<usize, usize> (payload, tag)",
    "rangelib_peek": "Result<u64, usize> (payload, tag)",
}
CALLS = {
    "rangelib_first": ["fit__pel_u8_u64"],
    "rangelib_lookup": ["crop__pel_u8"],
    "rangelib_peek": ["take__pel_u64"],
    "rangelib_replace": ["before__pel_u8", "window__pel_u8"],
    "rangelib_store": ["slot__pel_u64"],
}
for width in ("8", "64"):
    kind = "u" + width
    name = "rangelib_change" + width
    SPECS[name] = ([f"&mut [{kind}]", "usize", "usize", "usize"], "s", 144)
    CALLS[name] = ["window__pel_" + kind]
    name = "rangelib_find" + width
    SPECS[name] = ([f"&[{kind}]", "usize"], "", 208)
    CALLS[name] = ["before__pel_" + kind]


def failed(name="main", what="return"):
    return ("proof", name + ": no proof on the new path", [name, what])


EDITS = {
    "source": ("first", "fit.pel", "return &s[extra..s.len()]", "return &cap[0..cap.len()]",
               ("build", "returned range must borrow s with its declared permission")),
    "lifetime": ("first", "fit.pel", "part: &'a [B]", "part: &'c [B]",
                 ("build", "the return lifetime must identify exactly one input slice")),
    "ambiguous": ("first", "fit.pel", "cap: &'b", "cap: &'a",
                  ("build", "the return lifetime must identify exactly one input slice")),
    "mutable": ("change8", "window.pel", "s: &'a mut", "s: &'a",
                ("build", "the returned slice changes element type or borrowing permission")),
    "write": ("change64", "window.pel", "return &mut s[start..s.len()]", "return &s[start..s.len()]",
              ("build", "returned range must borrow s with its declared permission")),
    "bare": ("find8", "before.pel", "part.offset() == 0", "part == 0",
             ("build", "use part.offset() and part.len()")),
    "escape": ("find64", "before.pel", "return &s[0..i]; }", "return i; }", ("build", "return a range of s")),
    "local": ("lookup", "crop.pel", "return &s[i..s.len()]", "let mut temp: [u8; 4]; return &temp[0..4]",
              ("build", "returned range must borrow s with its declared permission")),
    "parent": ("change64", "main.pel", "let previous =", "s[start] = value as u64; let previous =", failed("main", "assert")),
    "child": ("replace", "main.pel", "let n = part.len();", "span[0] = value as u8; let n = part.len();", failed("main", "assert")),
    "borrow": ("change8", "main.pel", "let previous =", "let second = window::<u8>(start, s, count); let previous =", failed("main", "assert")),
    "readonly": ("find8", "main.pel", "return prefix.len();", "prefix[0] = 0; return prefix.len();",
                 ("build", "cannot write through the read-only borrow prefix")),
    "end": ("change64", "window.pel", "start + count]", "start + count + 1]", failed("window__pel_u64")),
    "past": ("change8", "window.pel", "start..s.len()]", "start..s.len() + 1]", failed("window__pel_u8", "assert")),
    "offset": ("lookup", "crop.pel", "return &s[i..s.len()]", "return &s[0..s.len()]", failed("crop__pel_u8")),
    "search": ("find8", "before.pel", "== delimiter { return", "!= delimiter { return", failed("before__pel_u8", "after_body")),
    "key": ("find64", "main.pel", "(s, delimiter);", "(s, 0);", failed()),
    "nested": ("replace", "main.pel", "span[n] = value", "span[0] = value", failed()),
    "position": ("first", "main.pel", "(cap, s, extra)", "(cap, s, 0)", failed()),
    "peek_value": ("peek", "main.pel", "return Ok(p[0]);", "return Ok((p[0] as u8) as u64);", failed()),
    "take_error": ("peek", "take.pel", "return Err(1);", "return Err(2);", failed("take__pel_u64")),
    "store_value": ("store", "main.pel", "p[0] = value as u64", "p[0] = (value as u8) as u64", failed()),
    "slot_permission": ("store", "slot.pel", "return Ok(&mut s[at..at + 1]);", "return Ok(&s[at..at + 1]);",
                        ("build", "returned range must borrow s with its declared permission")),
}


def rangelib(s):
    return H["exercise"](s, record_project, "rangelib", "rangelib", PACKAGES, EDITS, (),
                         {"PEL_FAST": "1", "PEL_NO_DIAGNOSE": "1"}, pairs=PAIRS)


def release_rangelib(root, system, logs):
    return H["validate"](root, system, logs, "rangelib", "rangelib", PACKAGES, SPECS, CALLS, EDITS, ["digits"], pairs=PAIRS)
