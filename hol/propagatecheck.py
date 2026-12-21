from pathlib import Path
import runpy


ROOT = Path(__file__).resolve().parents[1]
H = runpy.run_path(str(ROOT / "hol/heapcheck.py"))
BYTE = "&mut [u8]"
SPECS = {
    "propagate_consume": ([BYTE, "usize", BYTE, "usize"], "data,stash", 320),
    "propagate_pair64": (["&mut [u64]", *["usize"] * 4], "data", 304),
    "propagate_pair8": ([BYTE, *["usize"] * 4], "data", 336),
}
CALLS = {
    "propagate_consume": {"update__pel_u8", "staged"},
    "propagate_pair8": {"append__pel_u8", "append_pair__pel_u8"},
    "propagate_pair64": {"append__pel_u64", "append_pair__pel_u64"},
}
PACKAGES = ("fallible", "attempts")
EDITS = {
    "moved": ("pair8", "append_pair.pel", "move next, last", "move b, last", "moved"),
    "spent": ("pair64", "append_pair.pel", "return Ok(done);", "return Ok(next);", "moved"),
    "discard": ("pair8", "append_pair.pel", "move b, first, 0)?", "move b, first, 0)", "match the returned owner"),
    "missing": ("pair64", "append_pair.pel", "move b, first, 0", "b, first, 0", "one moved owner"),
    "multiple": ("pair8", "append_pair.pel", "move b, first, 0", "move b, move b, 0", "one moved owner"),
    "typed": ("consume", "staged.pel", "let next =", "let next: usize =", "use let owner"),
    "repeated": ("consume", "staged.pel", "stash.free(tmp);", "stash.free(tmp); stash.free(tmp);", "scheduled for release"),
    "forged": ("consume", "staged.pel", "tmp[0] = 0;", "pel__outcome_status[0] = 0;", "reserved"),
    "escape": ("consume", "staged.pel", "return Ok(next);", "return Ok(tmp);", "scheduled for release"),
    "unhandled": ("pair8", "main.pel", "let mut b = data.adopt(n);", "let mut b = data.adopt(n); let c = f(move b)?;", "? requires an owning Result"),
    "partial": ("pair8", "append_pair.pel", "move next, last, partial", "move next, last, 0", "append_pair__pel_u8"),
    "zero": ("pair64", "append_pair.pel", "move b, first, 0", "move b, first, partial", "append_pair__pel_u64"),
    "order": ("pair64", "append_pair.pel", "move next, last, partial", "move next, first, partial", "append_pair__pel_u64"),
    "cleanup": ("consume", "staged.pel", "tmp[0] = 0;", "tmp[0] = 1;", "staged: no proof on the new path"),
}
BUILD = {k: v[-1] for k, v in EDITS.items() if k not in ("partial", "zero", "order")}


def propagate(s):
    return H["exercise"](s, record_project, "propagate", "propagate", PACKAGES, EDITS, BUILD)


def release_propagate(root, system, logs):
    return H["validate"](root, system, logs, "propagate", "propagate", PACKAGES, SPECS, CALLS, EDITS, (), BUILD)
