from pathlib import Path
import runpy


ROOT = Path(__file__).resolve().parents[1]
O = runpy.run_path(str(ROOT / "hol/ownedslotscheck.py"))
H = O["H"]
PACKAGES = O["PACKAGES"] + ["blobs"]
VOCAB = O["VOCAB"] + ["selection"]
READ, WRITE = H["READ"], H["WRITE"]
SPECS = {}
CALLS = {}
for width in ("8", "64"):
    suffix = "__pel_u" + width
    count = {"span_count" + suffix}
    read, write = "&[u" + width + "]", "&mut [u" + width + "]"
    load = {"inspect", "load_blob" + suffix, "copy_from" + suffix}
    save = H["RELOCATE"] | {"claim", "replace_run", "save_blob" + suffix, "copy_from" + suffix}
    erase = O["CALLS"]["ownedslots_close_slot" + width]
    shift = O["CALLS"]["ownedslots_move_slot" + width]
    for op, args, writes, frame, names in (
        ("save", [WRITE, WRITE, write, read], "v,tags,data", 544, save),
        ("load", [READ, READ, read, write], "dst", 240, load),
        ("take", [WRITE, WRITE, read, write], "v,tags,dst", 496, load | erase | {"take_blob" + suffix}),
        ("erase", [WRITE, WRITE], "v,tags", 384, erase),
        ("shift", [WRITE, WRITE, "usize", "usize"], "book,tags", 416, shift),
    ):
        symbol = "bloblib_" + op + width
        SPECS[symbol] = (args, writes, frame)
        CALLS[symbol] = names | count

def failed(function, kind):
    return ("proof", function + ": no proof on the new path", [function, kind])


EDITS = {
    "logical": ("save8", "save_blob.pel", "v[1] = src.len() as u64;", "v[1] = need as u64;", failed("save_blob__pel_u8", "return")),
    "id": ("save64", "save_blob.pel", "v[2] = tags[0];", "v[2] = v[2];", failed("save_blob__pel_u64", "return")),
    "abort": ("save8", "save_blob.pel", "if q == 0 { return 0;", "if q == 0 { v[0] = 0; return 0;", failed("save_blob__pel_u8", "return")),
    "selection": ("save64", "selection.peli", "    ensures a == b", "    ensures a != b", ("build", "the proof fn unique_replacement could not be proved")),
    "generation": ("save64", "replace_run.pel", "renew(tags, p, size, id, need)", "renew(tags, p, size, 0, need)", failed("replace_run", "return")),
    "bounds": ("save8", "main.pel", "(tags.len() - 1) * (64) <= data.len()", "tags.len() > 0", failed("main", "call.save_blob__pel_u8")),
    "source": ("save64", "save_blob.pel", "src, 0, data, to", "src, 1, data, to", failed("save_blob__pel_u64", "call.copy_from__pel_u64")),
    "partial": ("load8", "load_blob.pel", "if n > dst.len()", "if n == dst.len()", failed("load_blob__pel_u8", "call.copy_from__pel_u8")),
    "stale": ("load64", "load_blob.pel", "if ok == 0", "if ok == 1", failed("load_blob__pel_u64", "assert")),
    "stride": ("load64", "window.peli", "return &data[((v[0] as usize) - 1) * (64 / T::size())", "return &data[((v[0] as usize) - 1) * 4", failed("load_blob__pel_u64", "assert")),
    "copy": ("load8", "load_blob.pel", "src, 0, dst, 0, n", "src, 0, dst, 0, 0", failed("load_blob__pel_u8", "return")),
    "owner": ("load8", "load_blob.pel", "copy_from::<T>", "v[0] = 1; copy_from::<T>", ("build", "read-only slice v")),
    "leak": ("take64", "take_blob.pel", "let freed = close_slot::<T>(v, tags);", "let freed: usize = 1;", failed("take_blob__pel_u64", "return")),
    "premature": ("take8", "take_blob.pel", "if n == 0 { return 0; }", "if n == 0 { close_slot::<T>(v, tags); return 0; }", failed("take_blob__pel_u8", "return")),
    "prefix": ("take64", "take_blob.pel", "assert freed == 1;", "assert freed == 0;", failed("take_blob__pel_u64", "assert")),
    "wrong": ("take8", "main.pel", "(v, tags, data, dst)", "(tags, v, data, dst)", failed("main", "call.take_blob__pel_u8")),
    "overlap": ("shift8", "move_slot.pel", "src + 3 <= dst || dst + 3 <= src,", "", failed("move_slot__pel_u8", "assert")),
    "leave": ("erase64", "close_slot.pel", "v[2] = 0;", "", failed("close_slot__pel_u64", "return")),
}


def bloblib(s):
    return H["exercise"](s, record_project, "bloblib", "bloblib", PACKAGES, EDITS, (), {"PEL_FAST": "1"})


def release_bloblib(root, system, logs):
    return H["validate"](root, system, logs, "bloblib", "bloblib", PACKAGES, SPECS, CALLS, EDITS, VOCAB)
