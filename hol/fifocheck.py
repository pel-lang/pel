from pathlib import Path
import runpy


ROOT = Path(__file__).resolve().parents[1]
H = runpy.run_path(str(ROOT / "hol/heapcheck.py"))
PACKAGES = ["ring"]
SPECS = {}
CALLS = {}
for width in ("8", "64"):
    suffix = "__pel_u" + width
    read = "&[u" + width + "]"
    write = "&mut [u" + width + "]"
    for op, params, outputs, stack, helpers in (
        ("offer", [write, "usize"], "state,data", 192, {"advance_index"}),
        ("poll", [read, write], "state,out", 288, {"advance_index"}),
        ("expand", [write, "usize"], "state,data", 224, {"copy_within" + suffix}),
        ("drain", [read, write], "state,dst", 240, {"contiguous", "advance_index", "copy_from" + suffix}),
    ):
        name = "fifo_" + op + width
        SPECS[name] = ([H["WRITE"], *params], outputs, stack)
        CALLS[name] = {"ring_" + op + suffix, *helpers}

def failed(name, mark="return"):
    return ("proof", name + ": no proof on the new path", [name, mark])


EDITS = {
    "advance": ("offer8", "advance_index.pel", "return step - room;", "return step;", failed("advance_index")),
    "overwrite": ("offer64", "ring_offer.pel", "data[slot] = value;", "data[0] = value;", failed("ring_offer__pel_u64")),
    "full": ("offer8", "ring_offer.pel", "return 0;", "return 1;", failed("ring_offer__pel_u8")),
    "empty": ("poll64", "ring_poll.pel", "return Err(1);", "return Err(0);", failed("ring_poll__pel_u64")),
    "order": ("poll8", "ring_poll.pel", "let first = data[at];", "let first = data[0];", ("build", "the ensures of ring_poll__pel_u8 at this return")),
    "rotate": ("poll64", "ring_poll.pel", "state[0] = next as u64;", "state[0] = 0;", failed("ring_poll__pel_u64")),
    "before": ("expand8", "main.pel", "state, data, before);", "state, data, data.len());", failed("main")),
    "relocate": ("expand64", "ring_expand.pel", "data, head, to, room", "data, 0, to, room", failed("ring_expand__pel_u64")),
    "head": ("expand8", "ring_expand.pel", "state[0] = to as u64;", "state[0] = 0;", failed("ring_expand__pel_u8")),
    "prefix": ("drain64", "ring_front.peli", "return &data[(state[0] as usize)..", "return &data[0..", failed("ring_drain__pel_u64", "assert")),
    "live": ("drain8", "ring_drain.pel", "copy_from::<T>(src,", "state[0] = 0; copy_from::<T>(src,", failed("ring_drain__pel_u8", "assert")),
    "scope": ("drain8", "ring_front.peli", "items: &'q", "items: &'z", ("build", "the return lifetime must identify the source data")),
    "count": ("drain64", "ring_drain.pel", "(count - n) as u64", "count as u64", failed("ring_drain__pel_u64")),
    "span": ("drain8", "contiguous.pel", "return room;", "return limit;", failed("contiguous")),
    "exact": ("drain64", "main.pel", "r != 0 ==> state ==", "r > 1 ==> state ==", ("build", "could not prove uniqueness of state")),
}


def fifo(s):
    return H["exercise"](s, record_project, "fifo", "fifo", PACKAGES, EDITS, ())


def release_fifo(root, system, logs):
    return H["validate"](root, system, logs, "fifo", "fifo", PACKAGES, SPECS, CALLS, EDITS, ["digits"])
