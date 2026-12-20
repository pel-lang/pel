from pathlib import Path
import runpy


ROOT = Path(__file__).resolve().parents[1]
H = runpy.run_path(str(ROOT / "hol/heapcheck.py"))
PACKAGES = H["PACKAGES"] + ["checked", "fallible", "lease", "scopedvalues"]
VOCAB = H["VOCAB"] + ["release"]
WRITE = H["WRITE"]
SPECS = {}
CALLS = {}
for width in ("8", "64"):
    suffix = "__pel_u" + width
    shared = "&[u" + width + "]"
    data = "&mut [u" + width + "]"
    fetch = {"get_at" + suffix}
    cleanup = {"leased_get" + suffix, "try_claim", "dispose"} | H["CALLS"]["heap_allocate"] | H["CALLS"]["heap_release"]
    for op, args, writes, bound, callees in (
        ("fetch", [shared, "usize", "usize", WRITE], "out", 144, fetch),
        ("replace", [data] + ["usize"] * 4 + [WRITE], "data,out", 320, fetch | {"copy_at" + suffix, "put_at" + suffix}),
        ("lease", [WRITE, shared, "usize", "usize", WRITE], "tags,out", 624, fetch | cleanup),
    ):
        symbol = "results_" + op + width
        SPECS[symbol] = (args, writes, bound)
        CALLS[symbol] = callees

EDITS = {
    "empty": ("fetch8", "get_at.pel", "if index >= data.len()", "if index > data.len()", ("build", "a condition is not provable")),
    "error_zero": ("fetch64", "get_at.pel", "return Err(reason);", "return Err(0);", ("proof", "the ensures of get_at")),
    "wrong_tag": ("fetch8", "get_at.pel", "return Err(reason);", "return Ok(0);", ("proof", "the ensures of get_at")),
    "wrong_value": ("fetch64", "get_at.pel", "return Ok(data[index]);", "return Ok(0);", ("proof", "the ensures of get_at")),
    "ok_error": ("fetch64", "main.pel", "return 1;", "return 0;", ("build", "the postcondition does not follow")),
    "error_ok": ("fetch8", "main.pel", "return 0;", "return 1;", ("build", "the postcondition does not follow")),
    "missing": ("fetch8", "main.pel", "Err(code) => { out[0] = code as u64; return 0; }", "", ("build", "handle both Ok and Err")),
    "twice": ("fetch64", "main.pel", "Err(code)", "Ok(code)", ("build", "match Ok(value) and Err(code) once each")),
    "hidden": ("fetch64", "get_at.pel", "return Ok(data[index]);", "pel__outcome_payload[0] = 0; return Ok(data[index]);", ("build", "reserved")),
    "unchecked": ("replace8", "copy_at.pel", "from_error)?;", "from_error);", ("build", "Result")),
    "effects": ("replace64", "put_at.pel", "data[index] = x;", "data[index] = previous;", ("proof", "the ensures of put_at")),
    "old": ("replace8", "put_at.pel", "return Ok(previous);", "return Ok(x);", ("proof", "the ensures of put_at")),
    "error_from": ("replace64", "copy_at.pel", "src, from_error)?;", "src, to_error)?;", ("build", "the postcondition does not follow")),
    "error_to": ("replace8", "copy_at.pel", "item, to_error)?;", "item, from_error)?;", ("build", "the postcondition does not follow")),
    "payload": ("replace64", "copy_at.pel", "return Ok(previous);", "return Ok(item);", ("build", "the postcondition does not follow")),
    "data_error": ("replace8", "copy_at.pel", "return Ok(previous);", "return Err(previous as usize);", ("build", "the postcondition does not follow")),
    "leak": ("lease8", "leased_get.pel", "defer dispose(&mut tags, p, 1, tags[0] as usize) == 1;", "", ("build", "the postcondition does not follow")),
    "release": ("lease64", "leased_get.pel", "tags[0] as usize) == 1;", "0) == 1;", ("build", "what dispose requires does not follow")),
    "claim": ("lease8", "try_claim.pel", "return Err(18446744073709551615);", "return Ok(0);", ("proof", "the ensures of try_claim")),
    "early": ("lease64", "leased_get.pel", "let value = get_at", "if index >= data.len() { return Err(0); } let value = get_at", ("build", "the postcondition does not follow")),
}


def results(s):
    return H["exercise"](s, record_project, "results", "results", PACKAGES, EDITS, (), {"PEL_FAST": "0"})


def release_results(root, system, logs):
    return H["validate"](root, system, logs, "results", "results", PACKAGES, SPECS, CALLS, EDITS, VOCAB)
