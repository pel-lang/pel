from pathlib import Path
import runpy


ROOT = Path(__file__).resolve().parents[1]
H = runpy.run_path(str(ROOT / "hol/heapcheck.py"))
READ = H["READ"]
WRITE = H["WRITE"]
SPECS = {
    "collections_find": ([READ, READ, "usize"], "", 192),
    "collections_erase": ([WRITE, READ, "usize"], "tags", 288),
    "collections_front": ([READ], "", 192),
    "collections_resolve": ([READ, "usize"], "", 192),
    "collections_detach": ([WRITE, "usize", "usize"], "tags", 96),
    "collections_connect": ([READ, WRITE, WRITE, "usize", "usize"], "edges,pairs", 432),
    "collections_target": ([READ, READ, READ, "usize", "usize"], "", 352),
    "collections_prune": ([READ, WRITE, READ, "usize", "usize"], "edges", 448),
}
ALLOCATE = H["CALLS"]["heap_allocate"]
CALLS = {
    "collections_find": {"cell_find"},
    "collections_erase": {"cell_find", "cell_erase"},
    "collections_front": {"cell_front"},
    "collections_resolve": {"cell_resolve"},
    "collections_detach": {"cell_detach"},
    "collections_connect": ALLOCATE | {"cell_connect", "cell_resolve"},
    "collections_target": {"cell_target", "cell_resolve"},
    "collections_prune": {"cell_prune", "cell_target", "cell_resolve", "cell_detach"},
}
for width in ("8", "64"):
    read = f"&[u{width}]"
    write = f"&mut [u{width}]"
    for op, args, out, frame, helpers in [
        ("put", [WRITE, WRITE, write, "usize", "usize"], "tags,keys,data", 416, ALLOCATE | {"cell_find"}),
        ("enqueue", [WRITE, write, "usize"], "tags,data", 384, ALLOCATE),
        ("dequeue", [WRITE, read, write], "tags,out", 288, {"cell_front"}),
        ("read", [READ, read, "usize", "usize", "usize"], "", 192, H["CALLS"]["heap_read" + width]),
        ("change", [READ, write, "usize", "usize", "usize"], "data", 192, H["CALLS"]["heap_write" + width]),
    ]:
        symbol = "collections_" + op + width
        SPECS[symbol] = (args, out, frame)
        CALLS[symbol] = helpers | {"cell_" + op + "__pel_u" + width}
EDITS = {
    'epoch': ('resolve', 'cell_resolve.pel', 'tags[i] == id && id != 0', 'tags[i] == id || id != 0', 'cell_resolve'),
    'stale': ('detach', 'cell_detach.pel', 'if tags[slot] != id {', 'if tags[slot] == id {', 'cell_detach'),
    'absent': ('find','cell_find.pel','if tags[i] != 0 && keys[i] == key {','if keys[i] == key {','cell_find'),
    'key': ('put64','cell_put.pel','keys[q] = key as u64;', 'keys[q] = 0;', 'cell_put__pel_u64'),
    'update': ('put8','cell_put.pel','data[p] = value;', 'data[p] = data[p];', 'cell_put__pel_u8'),
    'erase': ('erase','cell_erase.pel','tags[p] = 0;', 'tags[p] = 1;', 'cell_erase'),
    'order': ('front','cell_front.pel','id < tags[best]', 'id > tags[best]', 'cell_front'),
    'reuse': ('dequeue64','cell_dequeue.pel','tags[p] = 0;', 'tags[p] = 7;', 'cell_dequeue__pel_u64'),
    'output': ('dequeue8','cell_dequeue.pel','out[0] = data[p];', 'out[0] = data[0];', 'cell_dequeue__pel_u8'),
    'endpoint': ('connect','cell_connect.pel','pairs[pos + 1] = dst as u64;', 'pairs[pos + 1] = src as u64;', 'cell_connect'),
    'target': ('target','cell_target.pel','return dst;', 'return src;', 'cell_target'),
    'prune': ('prune','cell_prune.pel','if dst != 0 {', 'if dst == 0 {', 'cell_prune'),
    'lemma': ('front','serial.peli','    ensures a == b\n', '    ensures a < b\n', 'unique_head'),
}
PACKAGES = H["PACKAGES"] + "handles".split()
VOCAB = H["VOCAB"] + "binding serial endpoints".split()


def collections(s):
    return H["exercise"](s, record_project, "collections", "collections", PACKAGES, EDITS,
                         "lemma".split())


def release_collections(root, system, logs):
    return H["validate"](root, system, logs, "collections", "collections", PACKAGES, SPECS, CALLS, EDITS, VOCAB)
