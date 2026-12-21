from pathlib import Path
import runpy


ROOT = Path(__file__).resolve().parents[1]
H = runpy.run_path(str(ROOT / "hol/heapcheck.py"))
PACKAGES = ["integers"]
SPECS = {}
CALLS = {}
for bits in ("8", "16", "32", "64"):
    name = "limitlib_extent" + bits
    SPECS[name] = (["&mut [u64]", "usize", "usize"], "out", 208)
    CALLS[name] = [f"try_{op}__pel_u{bits}" for op in ("add", "number", "extent")]
for bits in ("16", "32"):
    name = "limitlib_fetch" + bits
    SPECS[name] = (["&mut [u64]", "&[u8]", "usize", "usize"], "out", 144)
    CALLS[name] = ["take_be" + bits]


def failed(name="main"):
    return ("proof", name + ": no proof on the new path", [name, "return"])


EDITS = {
    "limit": ("extent16", "try_number.pel", "if x >", "if x >=", failed("try_number__pel_u16")),
    "truncate": ("extent32", "try_number.pel", "if x > T::max()", "if x > u64::max()", failed("try_number__pel_u32")),
    "cast": ("extent32", "try_number.pel", "x as T", "x as u16", ("build", "returned value has the wrong type")),
    "add": ("extent8", "try_add.pel", "(y as usize) >", "(y as usize) >=", failed("try_add__pel_u8")),
    "wrap": ("extent64", "try_add.pel", " - (x as usize)", "", failed("try_add__pel_u64")),
    "order": ("extent16", "try_extent.pel", "start, 1", "start, 2", failed("try_extent__pel_u16")),
    "sum": ("extent32", "try_extent.pel", "lo, size, 3", "lo, lo, 3", failed("try_extent__pel_u32")),
    "lost": ("extent64", "try_extent.pel", "lo, size, 3", "lo, size, 0", failed("try_extent__pel_u64")),
    "error_write": ("extent16", "main.pel", "return code;", "out[0] = 0; return code;", failed()),
    "success_write": ("extent32", "main.pel", "end as u64", "(end as u16) as u64", failed()),
    "short": ("fetch16", "take_be16.pel", "b.len() - i < 2", "b.len() - i <= 2", failed("take_be16")),
    "index": ("fetch32", "take_be32.pel", "b[i + 3] as usize", "b[i + 2] as usize", failed("take_be32")),
    "tag": ("fetch16", "main.pel", "return 0;", "return 1;", failed()),
    "code": ("fetch32", "main.pel", "code as u64", "(code as u32) as u64", failed()),
}


def limitlib(s):
    return H["exercise"](s, record_project, "limitlib", "limitlib", PACKAGES, EDITS, (), {"PEL_NO_DIAGNOSE": "1"})


def release_limitlib(root, system, logs):
    return H["validate"](root, system, logs, "limitlib", "limitlib", PACKAGES, SPECS, CALLS, EDITS, ["digits"])
