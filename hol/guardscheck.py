from pathlib import Path
import runpy


ROOT = Path(__file__).resolve().parents[1]
H = runpy.run_path(str(ROOT / "hol/heapcheck.py"))
PACKAGES = H["PACKAGES"] + ["fallible", "lease"]
VOCAB = H["VOCAB"] + ["release"]
WRITE = H["WRITE"]
SPECS = {"guards_reserve_once": ([WRITE, "usize"], "tags", 288)}
POOL = {"claim", "find_run", "dispose", "fill_range__pel_u64", "retire", "inspect"}
CALLS = {"guards_reserve_once": POOL}
for width in ("8", "64"):
    suffix = "__pel_u" + width
    data = "&mut [u" + width + "]"
    SPECS["guards_clear" + width] = ([data, "usize", WRITE, "usize"], "data,tags", 544)
    SPECS["guards_nested" + width] = ([data, "usize", "usize", "usize"], "data", 256)
    SPECS["guards_walk" + width] = ([data, "usize", "usize"], "data", 192)
    CALLS["guards_clear" + width] = POOL | {"guarded" + suffix, "update" + suffix}
    CALLS["guards_nested" + width] = {"restore" + suffix, "scoped_store" + suffix}
    CALLS["guards_walk" + width] = {"restore" + suffix, "walk" + suffix}
DISPOSE = "defer dispose(&mut tags, p, 1, tags[0] as usize) == 1;"
WALK = "defer restore::<T>(&mut data, i, data[i]) == 1;"
EDITS = {
    "unchecked": ("clear8", "guarded.pel", DISPOSE, DISPOSE.replace(" == 1", ""), ("build", "checked result")),
    "computed": ("clear64", "guarded.pel", DISPOSE, DISPOSE.replace(" == 1", " == at"), ("build", "literal success")),
    "wrong_status": ("clear8", "guarded.pel", DISPOSE, DISPOSE.replace(" == 1", " == 0"), ("build", "this is asserted here")),
    "forgotten": ("clear64", "guarded.pel", DISPOSE, "", ("build", "the postcondition does not follow")),
    "twice": ("clear8", "guarded.pel", DISPOSE, DISPOSE + "\n    " + DISPOSE, ("build", "what dispose requires")),
    "generation": ("reserve_once", "main.pel", "tags[0] as usize", "0", ("proof", "the requires of dispose")),
    "partial": ("reserve_once", "main.pel", "dispose(&mut tags, p, count", "dispose(&mut tags, p, 1",
                ("proof", "the requires of dispose")),
    "late": ("clear8", "guarded.pel", DISPOSE + "\n    let next = update::<T>(move b, at, 0)?;",
             "let next = update::<T>(move b, at, 0)?;\n    " + DISPOSE, ("build", "the postcondition does not follow")),
    "scalar": ("walk8", "walk.pel", "restore::<T>(&mut data", "restore::<T>(&mut i", ("build", "live slice")),
    "binding": ("walk64", "walk.pel", WALK, WALK + "\n        let data = i;", ("build", "needed by the deferred call")),
    "address": ("walk8", "walk.pel", "i, data[i]", "i + 1, data[i]", ("proof", "the requires of restore")),
    "implicit": ("walk64", "walk.pel", "restore::<T>(&mut data", "restore::<T>(data", ("build", "explicitly pass")),
    "reversed": ("nested64", "scoped_store.pel", "let mut saved = data[at];", "let mut saved = x;",
                 ("build", "the postcondition does not follow")),
    "shared": ("nested8", "scoped_store.pel", "    defer restore::<T>(&mut data, at, saved) == 1;\n    data[at] = x;",
               "    defer restore::<T>(&data, at, saved) == 1;\n    data[at] = x;", ("build", "as &mut")),
    "visible": ("nested8", "scoped_store.pel", "return data[at] as usize;", "return saved as usize;",
                ("proof", "the ensures of scoped_store")),
}


def guards(s):
    return H["exercise"](s, record_project, "guards", "guards", PACKAGES, EDITS, (), {"PEL_FAST": "0"})


def release_guards(root, system, logs):
    return H["validate"](root, system, logs, "guards", "guards", PACKAGES, SPECS, CALLS, EDITS, VOCAB)
