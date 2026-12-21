from pathlib import Path
import runpy


ROOT = Path(__file__).resolve().parents[1]
H = runpy.run_path(str(ROOT / "hol/heapcheck.py"))
PACKAGES = ["checkedviews", "checked", "combine", "fallible"]
SPECS = {}
CALLS = {}
for width in ("8", "64"):
    suffix = "__pel_u" + width
    read, write, number = "&[u" + width + "]", "&mut [u" + width + "]", "usize"
    for op, params, writes, stack, helpers in (
        ("width", [read, number, number, number], "", 0, ()),
        ("write", [write, number, number, number], "dst", 128, ("fill_range",)),
        ("copy", [read, number, number, write, number], "dst", 448, ("copy_window", "copy_all", "copy_from")),
        ("append", [write, H["WRITE"], read, number, number], "data,size", 528, ("append_window", "extend_from", "get_at")),
    ):
        symbol = "windowsafe_" + op + width
        SPECS[symbol] = (params, writes, stack)
        CALLS[symbol] = {helper + suffix for helper in helpers}

POST = ("build", "the postcondition does not follow")
EDITS = {
    "lifetime": ("width8", "range.peli", "Result<&'a [T], usize>", "Result<&'b [T], usize>", ("build", "return lifetime")),
    "writable": ("width64", "range.peli", "Result<&'a [T], usize>", "Result<&'a mut [T], usize>", ("build", "permission")),
    "unguarded": ("width8", "range.peli", "return Ok(&s[lo..hi]);", "return Ok(&s[lo..hi + 1]);", ("proof", "this assert needs a proof", ["main", "assert"])),
    "before": ("width64", "range.peli", "Result<&'a [T], usize>)", "Result<&'a [T], usize>)\n    requires lo <= hi", ("proof", "this assert needs a proof", ["main", "assert"])),
    "error": ("width8", "main.pel", "return e;", "return 0;", ("proof", "the postcondition does not follow", ["main", "return"])),
    "body": ("width64", "range.peli", "return Ok(&s[lo..hi]);", "return Ok(&s[0..hi]);", ("proof", "this assert needs a proof", ["main", "assert"])),
    "missing": ("width64", "main.pel", "Err(e) => { return e; }", "", ("build", "both Ok and Err")),
    "readonly": ("width8", "main.pel", "return input.len();", "input[0] = 0; return input.len();", ("build", "read-only")),
    "upgrade": ("write8", "main.pel", "checked_target::<u8>(dst,", "checked_target::<u8>(&dst,", ("build", "permission")),
    "collision": ("write64", "main.pel", "fill_range::<u64>(", "dst[0] = 1; fill_range::<u64>(", ("proof", "non-overlap of dst and the live borrow part", ["main", "assert"])),
    "unbound": ("write8", "main.pel", "return e;", "return part.len();", ("build", "borrowed part part is out of scope")),
    "fill": ("write64", "main.pel", "part, 0, part.len()", "part, 1, part.len()", ("build", "what fill_range__pel_u64 requires does not follow")),
    "propagate": ("copy8", "copy_window.pel", "src, lo, hi, 1)?", "src, lo, hi, 1)", ("build", "match the Result")),
    "count": ("copy64", "range.peli", "count > dst.len() - at", "count >= dst.len() - at", POST),
    "priority": ("copy8", "copy_window.pel", "at, n, 2)?", "at, n, 1)?", POST),
    "position": ("copy64", "copy_window.pel", "dst, at, n, 2", "dst, 0, n, 2", POST),
    "stale": ("append8", "append_window.pel", "return Ok(next);", "return Ok(b);", ("build", "owner b was moved")),
    "invalid": ("append64", "append_window.pel", "src, lo, hi, 1)?", "src, lo, hi, 2)?", ("proof", "the postcondition does not follow", ["append_window__pel_u64", "return"])),
    "owner": ("append8", "main.pel", "size[0] = d.len() as u64;", "", POST),
    "length": ("append64", "append_window.pel", "let n = part.len();", "let n = src.len();", POST),
}


def windowsafe(s):
    return H["exercise"](s, record_project, "windowsafe", "windowsafe", PACKAGES, EDITS, (), {"PEL_FAST": "0"})


def release_windowsafe(root, system, logs):
    return H["validate"](root, system, logs, "windowsafe", "windowsafe", PACKAGES, SPECS, CALLS, EDITS, ["digits"])
