from pathlib import Path
import runpy


ROOT = Path(__file__).resolve().parents[1]
E = runpy.run_path(str(ROOT / "hol/extentscheck.py"))
H = E["H"]
PACKAGES = E["PACKAGES"] + ["tickets"]
VOCAB = E["VOCAB"] + ["ticket"]
READ, WRITE = H["READ"], H["WRITE"]
SPECS = {"ownedslots_refresh": ([WRITE] + ["usize"] * 3, "tags", 288)}
ISSUE = {"inspect", "fill_range__pel_u64", "exchange_id", "reissue"}
CALLS = {"ownedslots_refresh": ISSUE}
for width in ("8", "64"):
    suffix = "__pel_u" + width
    count = {"span_count" + suffix}
    for op, args, writes, bound, callees in (
        ("open_slot", [WRITE, WRITE, "usize"], "v,tags", 384, H["CALLS"]["heap_allocate"]),
        ("close_slot", [WRITE, WRITE], "v,tags", 384, H["CALLS"]["heap_release"] | {"expire"}),
        ("read_slot", [READ, READ, "&[u" + width + "]", "usize", "usize"], "", 256, {"inspect"}),
        ("write_slot", [READ, READ, "&mut [u" + width + "]", "usize", "usize"], "data", 256, {"inspect"}),
        ("transfer", [WRITE, WRITE, WRITE], "src,dst,tags", 592, ISSUE | {"prepare_move" + suffix}),
        ("move_slot", [WRITE, WRITE, "usize", "usize"], "book,tags", 416, ISSUE),
    ):
        symbol = "ownedslots_" + op + width
        SPECS[symbol] = (args, writes, bound)
        CALLS[symbol] = count | callees | {op + suffix}

EDITS = {
    "reuse": ("transfer8", "transfer.pel", "dst[0] = c[0];", "dst[0] = b[0];", ("build", "cannot use b after owner b was moved")),
    "returned": ("transfer64", "transfer.pel", "return code;", "d[2] = 0; return code;", ("build", "the postcondition does not follow")),
    "source": ("transfer8", "transfer.pel", "c[2] = 0;", "c[2] = 1;", ("build", "the postcondition does not follow")),
    "destination": ("transfer64", "transfer.pel", "dst[1] = c[1];", "dst[1] = c[2];", ("build", "the postcondition does not follow")),
    "occupied": ("transfer8", "prepare_move.pel", "if occupied != 0", "if occupied == 0", ("build", "the postcondition does not follow")),
    "stale": ("transfer64", "prepare_move.pel", "b[2] as usize", "1", ("build", "the postcondition does not follow")),
    "counter": ("refresh", "exchange_id.pel", "let fresh = tags[0] + 1;", "let fresh = tags[0];", ("build", "this is asserted here and does not follow")),
    "exhausted": ("refresh", "exchange_id.pel", "== 18446744073709551615", "== 0", ("proof", "the ensures of exchange_id")),
    "id": ("close_slot8", "close_slot.pel", "units, v[2]);\n    if ok", "units, v[0]);\n    if ok", ("proof", "the ensures of close_slot")),
    "clear": ("close_slot64", "close_slot.pel", "v[0] = 0;", "v[0] = 1;", ("proof", "the ensures of close_slot")),
    "owner": ("open_slot64", "open_slot.pel", "v[2] = tags[0];", "v[2] = 0;", ("proof", "the ensures of open_slot")),
    "extent": ("open_slot8", "open_slot.pel", "claim(tags, units)", "claim(tags, count)", ("proof", "the ensures of open_slot")),
    "read_tail": ("read_slot8", "read_slot.pel", "if index >= v[1]", "if index > v[1]", ("proof", "the ensures of read_slot")),
    "write_tail": ("write_slot64", "write_slot.pel", "if index >= v[1]", "if index > v[1]", ("proof", "the bounds of items")),
    "active_tag": ("close_slot64", "close_slot.pel", "let ok = expire(tags, v[0], units, v[2]);", "let loan = &tags[0..tags.len()]; let ok = expire(tags, v[0], units, v[2]); let used = loan[0]; assert used == tags[0];", ("proof", "non-overlap of tags")),
    "active_item": ("write_slot64", "write_slot.pel", "items[index] = x;", "data[0] = x; items[index] = x;", ("proof", "non-overlap of data")),
    "live": ("read_slot64", "read_slot.pel", "return items[index]", "let again = reissue(tags, v[0], units, v[2]); return items[index]", ("proof", "no piece for an argument of reissue")),
    "stride": ("read_slot64", "window.peli", "return &data[((v[0] as usize) - 1) * (64 / T::size())", "return &data[((v[0] as usize) - 1) * 4", ("proof", "this assert")),
    "overlap": ("move_slot8", "move_slot.pel", "src + 3 <= dst || dst + 3 <= src,", "", ("proof", "non-overlap")),
    "other": ("move_slot64", "move_slot.pel", "a[2] = 0;", "a[2] = 0; book[0] = 0;", ("build", "the postcondition does not follow")),
}


def ownedslots(s):
    return H["exercise"](s, record_project, "ownedslots", "ownedslots", PACKAGES, EDITS, (), {"PEL_FAST": "0"})


def release_ownedslots(root, system, logs):
    return H["validate"](root, system, logs, "ownedslots", "ownedslots", PACKAGES, SPECS, CALLS, EDITS, VOCAB)
