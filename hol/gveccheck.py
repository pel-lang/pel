from pathlib import Path
import runpy


ROOT = Path(__file__).resolve().parents[1]
H = runpy.run_path(str(ROOT / "hol/heapcheck.py"))
READ = H["READ"]
WRITE = H["WRITE"]
SPECS = {
    "gvec_start": ([WRITE, WRITE, "usize"], "v,tags", 384),
    "gvec_drop": ([WRITE, WRITE], "v,tags", 288),
}
CALLS = {
    "gvec_start": H["CALLS"]["heap_allocate"] | {"vec_start"},
    "gvec_drop": H["CALLS"]["heap_release"] | {"vec_drop"},
}
for width in ("8", "64"):
    suffix = "__pel_u" + width
    shared = f"&[u{width}]"
    data = f"&mut [u{width}]"
    SPECS["gvec_get" + width] = ([READ, READ, shared, "usize", "usize"], "", 224)
    SPECS["gvec_pop" + width] = ([WRITE, READ, shared, "usize"], "v", 96)
    SPECS["gvec_remove" + width] = ([WRITE, READ, data, "usize"], "v,data", 240)
    CALLS["gvec_get" + width] = {"read_block" + suffix, "vec_get" + suffix}
    CALLS["gvec_pop" + width] = {"vec_pop" + suffix}
    CALLS["gvec_remove" + width] = {"inspect", "copy_within" + suffix, "vec_remove" + suffix}
    for op, frame in [("resize", 576), ("push", 624), ("insert", 768)]:
        key = "gvec_" + op + width
        SPECS[key] = ([WRITE, WRITE, data] + ["usize"] * (2 if op == "insert" else 1), "v,tags,data", frame)
        CALLS[key] = H["CALLS"]["heap_resize" + width] | {"vec_" + op + suffix}
        if op == "insert":
            CALLS[key].add("vec_push" + suffix)
EDITS = {
    "initial": ('start', 'vec_start.pel', 'v[1] = count;', 'v[1] = 0;', 'vec_start'),
    "return": ('drop', 'vec_drop.pel', 'v[2] = 0;', 'v[2] = 1;', 'vec_drop'),
    "epoch": ('resize64', 'vec_resize.pel', 'v[2] = tags[0];', 'v[2] = 1;', 'vec_resize__pel_u64'),
    "resize": ('push64', 'vec_push.pel', 'let count = size + size;', 'let count = size;', 'vec_push__pel_u64'),
    "stale": ('push8', 'vec_push.pel', 'if tags[p + n] != id {', 'if tags[p + n] == id {', 'vec_push__pel_u8'),
    "shift": ('insert8', 'vec_insert.pel', 'q + index + 1, n - index);', 'q + index, n - index);', 'vec_insert__pel_u8'),
    "shrink": ('remove64', 'vec_remove.pel', 'v[3] = n - 1;', 'v[3] = n;', 'vec_remove__pel_u64'),
    "empty": ('pop8', 'vec_pop.pel', 'v[3] = n - 1;', 'v[3] = n;', 'vec_pop__pel_u8'),
    "range": ('get64', 'vec_get.pel', 'if index >= v[3] {', 'if index > v[3] {', 'vec_get__pel_u64'),
    "lemma": ('insert64', 'expand.peli', '    ensures a == b\n{\n    insert_result', '    ensures a < b\n{\n    insert_result', 'unique_insert'),
}
PACKAGES = H["PACKAGES"] + "growth".split()
VOCAB = H["VOCAB"] + "expand".split()


def gvec(s):
    return H["exercise"](s, record_project, "gvec", "growing", PACKAGES, EDITS,
                         "lemma stale".split())


def release_gvec(root, system, logs):
    return H["validate"](root, system, logs, "gvec", "growing", PACKAGES, SPECS, CALLS, EDITS, VOCAB)
