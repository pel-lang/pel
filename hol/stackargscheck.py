from pathlib import Path
import runpy


ROOT = Path(__file__).resolve().parents[1]
H = runpy.run_path(str(ROOT / "hol/heapcheck.py"))
PACKAGES = ["checked", "fallible"]
SPECS = {
    "stackargs_flags": (["&[u8]", "usize", "usize"], "", 176),
    "stackargs_weigh": (["&[u8]"], "", 160),
    "stackargs_roundtrip": (["&[u8]"], "", 208),
}
CALLS = {"stackargs_flags": {"weigh_flags"}, "stackargs_weigh": {"weighted"}, "stackargs_roundtrip": {"weighted"}}
for width in ("8", "64"):
    suffix = "__pel_u" + width
    read, write = "&[u" + width + "]", "&mut [u" + width + "]"
    for op, middle, writes, bound, names in (
        ("choose", H["WRITE"], "data,size", 368, ("get_at", "append", "gather_at")),
        ("place", read, "data", 256, ("place_pair",)),
    ):
        symbol = "stackargs_" + op + width
        SPECS[symbol] = ([write, middle, read, "usize", "usize"], writes, bound)
        CALLS[symbol] = {name + suffix for name in names}

EDITS = {
    "reserved": ("weigh", "weighted.pel", "l: usize)", "pel__arguments_words: usize)", ("build", "reserved")),
    "shadow": ("weigh", "main.pel", "return weighted", "let pel__arguments_call_0 = 1; return weighted", ("build", "reserved")),
    "missing": ("weigh", "main.pel", ", src[11] as usize);", ");", ("build", "weighted takes 12 arguments")),
    "type": ("flags", "main.pel", "lo as u16, hi as u32", "hi as u32, lo as u16", ("build", "expected U16, found U32")),
    "narrow": ("flags", "main.pel", "hi as u32", "(hi as u8) as u32", ("build", "the postcondition does not follow")),
    "position": ("weigh", "main.pel", "src[7] as usize", "src[8] as usize", ("proof", "the postcondition does not follow")),
    "second": ("roundtrip", "main.pel", "src[1] as usize, src[0] as usize);", "src[1] as usize, 256);", ("proof", "what weighted requires does not follow")),
    "limit": ("weigh", "weighted.pel", "k <= 255", "k <= 254", ("proof", "what weighted requires does not follow")),
    "count": ("flags", "main.pel", ">= 7", ">= 6", ("build", "a condition is not provable")),
    "unchecked": ("place8", "main.pel", "i < a.len()", "i <= a.len()", ("build", "what place_pair")),
    "swap": ("place64", "main.pel", "a, i, data, 0, b, j", "a, j, data, 0, b, i", ("proof", "what place_pair")),
    "store": ("place8", "place_pair.pel", "dst[end] = right[j]", "dst[at] = right[j]", ("build", "the postcondition does not follow")),
    "immutable": ("place64", "place_pair.pel", "dst[end] = right[j]", "right[j] = left[i]", ("build", "read-only slice right")),
    "owner": ("choose8", "gather_at.pel", "move next, z", "move b, z", ("build", "cannot use b after owner b was moved")),
    "restore": ("choose64", "main.pel", "size[0] = d.len() as u64;", "", ("build", "the postcondition does not follow")),
    "fit": ("choose8", "gather_at.pel", "src, second, 3)?", "src, second, 4)?", ("build", "the postcondition does not follow")),
}


def stackargs(s):
    return H["exercise"](s, record_project, "stackargs", "stackargs", PACKAGES, EDITS, (), {"PEL_FAST": "0"})


def release_stackargs(root, system, logs):
    return H["validate"](root, system, logs, "stackargs", "stackargs", PACKAGES, SPECS, CALLS, EDITS, ["digits"])
