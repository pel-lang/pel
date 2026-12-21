from pathlib import Path
import runpy


ROOT = Path(__file__).resolve().parents[1]
H = runpy.run_path(str(ROOT / "hol/heapcheck.py"))
PACKAGES = H["PACKAGES"] + ["granules"]
VOCAB = H["VOCAB"] + ["spans"]
READ, WRITE = H["READ"], H["WRITE"]
SPECS = {}
CALLS = {}
for width in ("8", "64"):
    suffix = "__pel_u" + width
    shared = "&[u" + width + "]"
    data = "&mut [u" + width + "]"
    SPECS["extents_span" + width] = (["usize"], "", 96)
    SPECS["extents_allocate" + width] = ([WRITE, "usize"], "tags", 384)
    SPECS["extents_check" + width] = ([READ] + ["usize"] * 3, "", 192)
    SPECS["extents_release" + width] = ([WRITE] + ["usize"] * 3, "tags", 288)
    SPECS["extents_resize" + width] = ([WRITE, data] + ["usize"] * 4, "tags,data", 496)
    SPECS["extents_read" + width] = ([READ, shared] + ["usize"] * 3, "", 96)
    SPECS["extents_write" + width] = ([READ, data] + ["usize"] * 3, "data", 96)
    count = {"span_count" + suffix}
    CALLS["extents_span" + width] = count
    CALLS["extents_allocate" + width] = count | H["CALLS"]["heap_allocate"] | {"acquire_span" + suffix}
    CALLS["extents_check" + width] = count | {"inspect", "check_span" + suffix}
    CALLS["extents_release" + width] = count | H["CALLS"]["heap_release"] | {"release_span" + suffix}
    CALLS["extents_resize" + width] = count | H["RELOCATE"] | {"move_span" + suffix, "copy_within" + suffix}
    CALLS["extents_read" + width] = {"read_span" + suffix}
    CALLS["extents_write" + width] = {"write_span" + suffix}

EDITS = {
    "empty": ("span8", "span_count.pel", "return 0;", "return 1;", ("proof", "the ensures of span_count")),
    "round_down": ("span64", "span_count.pel", "return 1 + (n - 1)", "return n", ("proof", "the ensures of span_count")),
    "overflow": ("span8", "span_count.pel", "return 1 + (n - 1)", "return (n + 63)", ("proof", "overflow")),
    "stride": ("allocate64", "acquire_span.pel", "span_count::<T>", "span_count::<u8>", ("proof", "the ensures of acquire_span")),
    "counter": ("allocate8", "acquire_span.pel", "claim(tags, units)", "claim(tags, count)", ("proof", "the ensures of acquire_span")),
    "stale": ("check8", "check_span.pel", "inspect(tags, p, units, id)", "inspect(tags, p, units, 1)", ("proof", "the ensures of check_span")),
    "partial": ("release64", "release_span.pel", "retire(tags, p, units, id)", "retire(tags, p, 1, id)", ("proof", "the ensures of release_span")),
    "reuse": ("resize8", "move_span.pel", "renew(tags, p, was, id, need)", "renew(tags, p, need, id, need)", ("build", "the postcondition does not follow")),
    "source": ("resize64", "move_span.pel", "let from = (p - 1)", "let from = p", ("build", "this is asserted here")),
    "origin": ("resize8", "move_span.pel", "let dest = (q - 1)", "let dest = q", ("build", "this is asserted here")),
    "copy": ("resize64", "move_span.pel", "data, from, dest, count", "data, from, dest, 0", ("build", "the postcondition does not follow")),
    "tail": ("read64", "read_span.pel", "index >= data.len() || slot", "slot", ("build", "could not show: index < data.len()")),
    "adjacent": ("write8", "write_span.pel", "let slot = 1 + index", "let slot = index", ("proof", "the ensures of write_span")),
    "retired": ("read8", "read_span.pel", "if id == 0 || index", "if index", ("proof", "the ensures of read_span")),
    "extent": ("resize64", "main.pel", "(tags.len() - 1) * 8 <= data.len()", "(tags.len() - 1) * 4 <= data.len()",
               ("proof", "the requires of move_span")),
}


def extents(s):
    return H["exercise"](s, record_project, "extents", "extents", PACKAGES, EDITS, (), {"PEL_FAST": "0"})


def release_extents(root, system, logs):
    return H["validate"](root, system, logs, "extents", "extents", PACKAGES, SPECS, CALLS, EDITS, VOCAB)
