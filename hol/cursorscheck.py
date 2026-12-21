from pathlib import Path
import runpy


ROOT = Path(__file__).resolve().parents[1]
H = runpy.run_path(str(ROOT / "hol/heapcheck.py"))
G = runpy.run_path(str(ROOT / "hol/gveccheck.py"))
READ = H["READ"]
WRITE = H["WRITE"]
PACKAGES = G["PACKAGES"] + ["iteration"]
SPECS = {}
CALLS = {}
for width in ("8", "64"):
    suffix = "__pel_u" + width
    data = "&[u" + width + "]"
    SPECS["cursors_index" + width] = ([READ, READ, data, "usize", "usize"], "", 144)
    SPECS["cursors_position" + width] = ([READ, READ, data, "usize"], "", 240)
    SPECS["cursors_overwrite" + width] = ([READ, READ, data.replace("&", "&mut "), "usize"], "data", 240)
    SPECS["cursors_drain" + width] = ([WRITE, WRITE, data, "usize"], "v,tags", 432)
    CALLS["cursors_index" + width] = {"inspect"}
    CALLS["cursors_position" + width] = {"inspect", "position" + suffix}
    CALLS["cursors_overwrite" + width] = {"inspect", "overwrite" + suffix}
    CALLS["cursors_drain" + width] = {"inspect", "consume_first" + suffix, "retire", "vec_drop", "fill_range__pel_u64"}
FIRST = """    if part.len() > 0 {
        first = part[0] as usize;
    }
"""
DROP = "    let released = vec_drop(v, tags);\n"
EDITS = {
    "after_drop": ("drain8", "consume_first.pel", FIRST + DROP, DROP + FIRST,
                   ("proof", "non-overlap of v and the live borrow part")),
    "descriptor": ("drain64", "consume_first.pel", FIRST, "    v[3] = v[3];\n" + FIRST,
                   ("proof", "non-overlap of v and the live borrow part")),
    "generation": ("drain8", "consume_first.pel", FIRST, "    tags[0] = tags[0];\n" + FIRST,
                   ("proof", "non-overlap of tags and the live borrow part")),
    "exclusive": ("overwrite64", "overwrite.pel", "cell[0] = x;", "data[v[0] + i] = x;",
                  ("proof", "non-overlap of data and the live borrow")),
    "adjacent": ("overwrite8", "overwrite.pel", "cell[0] = x;", "cell[1] = x;", ("build", "bounds of cell")),
    "stale": ("index8", "main.pel", "if ok != 1", "if ok == 1", ("proof", "this assert")),
    "unproved": ("index64", "main.pel", "    if ok != 1 { return absent; }\n    assert current(tags, v[0], v[1], v[2]);",
                 "", ("proof", "this assert")),
    "length": ("position8", "elements.peli", "ensures items.len() == (v[3] as usize)\n{\n    return &data",
               "ensures items.len() == (v[1] as usize)\n{\n    return &data", ("proof", "bounds of items")),
    "counter": ("position64", "position.pel", "return i;", "i = 0; return i;", ("build", "counter i")),
    "write": ("position8", "position.pel", "in &items", "in &mut items", ("build", "read-only items")),
    "element": ("index64", "main.pel", "elements::<u64>", "elements::<u8>", ("build", "incompatible element type")),
    "writable_lender": ("drain64", "elements.peli", "view fn elements<T>(v: &'a [u64]", "view fn elements<T>(v: &'a mut [u64]",
                ("build", "must be shared")),
    "type": ("position64", "elements.peli", "view fn elements<T>", "view fn elements<T, U>",
             ("build", "one element type")),
    "hidden": ("overwrite8", "overwrite.pel", "(i, cell)", "(i, items)", ("build", "distinct names")),
}


def cursors(s):
    return H["exercise"](s, record_project, "cursors", "cursors", PACKAGES, EDITS, (), {"PEL_FAST": "0"})


def release_cursors(root, system, logs):
    return H["validate"](root, system, logs, "cursors", "cursors", PACKAGES, SPECS, CALLS, EDITS, G["VOCAB"])
