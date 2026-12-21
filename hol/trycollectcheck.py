from pathlib import Path
import runpy


ROOT = Path(__file__).resolve().parents[1]
H = runpy.run_path(str(ROOT / "hol/heapcheck.py"))
PACKAGES = ["checked", "fallible", "combine"]
SPECS = {}
CALLS = {}
for width in ("8", "64"):
    suffix = "__pel_u" + width
    params = ["&mut [u" + width + "]", H["WRITE"], "&[u" + width + "]", "usize"]
    for op, helpers, bound in (("two", ("append", "gather_two"), 320), ("extend", ("extend_from",), 336)):
        symbol = "trycollect_" + op + width
        SPECS[symbol] = (params, "data,size", bound)
        CALLS[symbol] = {helper + suffix for helper in ("get_at", *helpers)}

EDITS = {
    "reuse": ("two8", "gather_two.pel", "move next, z", "move b, z", ("build", "cannot use b after owner b was moved")),
    "moved": ("two64", "gather_two.pel", "return Ok(done);", "return Ok(next);", ("build", "cannot use next after owner next was moved")),
    "promise": ("two8", "gather_two.pel", "src, first, 1)?", "src, first, 0)?", ("build", "the postcondition does not follow")),
    "full": ("two64", "gather_two.pel", "b, a, 2)?", "b, a, 3)?", ("build", "the postcondition does not follow")),
    "second": ("two64", "gather_two.pel", "src, first + 1, 3)?", "src, first, 3)?", ("build", "the postcondition does not follow")),
    "wrong": ("two8", "gather_two.pel", "move next, z, 4", "move next, a, 4", ("build", "the postcondition does not follow")),
    "implicit": ("two64", "gather_two.pel", "append::<T>(move b, a", "append::<T>(b, a", ("build", "owner")),
    "adopt": ("two8", "main.pel", "data.adopt(size[0] as usize)", "data.adopt(0)", ("build", "the postcondition does not follow")),
    "rollback": ("two64", "main.pel", "size[0] = d.len() as u64;", "", ("build", "the postcondition does not follow")),
    "return": ("two8", "main.pel", "return code;", "return 0;", ("build", "the postcondition does not follow")),
    "miss": ("extend8", "extend_from.pel", "src, i, 1)?", "src, i, 2)?", ("build", "could not prove the postcondition on return from the loop")),
    "bound": ("extend64", "extend_from.pel", "while i < count", "while i <= count", ("build", "could not prove the postcondition on return from the loop")),
    "copy": ("extend8", "extend_from.pel", "b.try_push(x)", "b.try_push(0)", ("build", "invariant")),
    "spare": ("extend64", "extend_from.pel", "b.keeps_spare()", "src.keeps_spare()", ("build", "must own the entire incoming buffer")),
    "overflow": ("extend8", "extend_from.pel", "return Err(b, 2);", "return Ok(b);", ("build", "could not prove the postcondition on return from the loop")),
    "returned": ("extend64", "main.pel", "size[0] = c.len() as u64;", "size[0] = 0;", ("build", "the postcondition does not follow")),
}


def trycollect(s):
    return H["exercise"](s, record_project, "trycollect", "trycollect", PACKAGES, EDITS, (), {"PEL_FAST": "0"})


def release_trycollect(root, system, logs):
    return H["validate"](root, system, logs, "trycollect", "trycollect", PACKAGES, SPECS, CALLS, EDITS, ["digits"])
