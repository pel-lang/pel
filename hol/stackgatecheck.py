import json
from pathlib import Path
import runpy
import shutil


ROOT = Path(__file__).resolve().parents[1]
H = runpy.run_path(str(ROOT / "hol/heapcheck.py"))
F = H["FW"]["F"]
SPECS = {"stackgate_adjust": (["usize"] * 2, "", 0)}
TAILS = {}
CALLS = {"stackgate_adjust": ()}
for name, tail, frame, calls in (
    ("stripe", 1, 32, ()), ("border", 2, 32, ()), ("exchange", 8, 336, ("stripe",)), ("offset", 12, 304, ("adjust",)),
):
    symbol = "stackgate_" + name
    TAILS[symbol] = tail
    SPECS[symbol] = (["usize"] * 6 + ["&[u64]"], "", frame)
    CALLS[symbol] = calls

FAIL = ("build", "main: no proof on the new path")
RETURN = ("proof", FAIL[1], ["main", "return"])
EDITS = {
    "first": ("stripe", "main.pel", "return a + 2*b", "return b + 2*a", FAIL),
    "crossover": ("stripe", "main.pel", "8*h + 9*i;", "8*i + 9*h;", FAIL),
    "narrow": ("border", "main.pel", "f: usize", "f: u32", ("build", "the ARM64 function target takes usize or i32")),
    "order": ("border", "main.pel", "if g == i", "if g == h", RETURN),
    "branch": ("border", "main.pel", "return j as", "return i as", RETURN),
    "nested": ("exchange", "main.pel", "stripe(p, b, n", "stripe(n, b, p", RETURN),
    "reload": ("exchange", "main.pel", "g, i, h);", "g, h, i);", RETURN),
    "bounds": ("exchange", "main.pel", "p < 256", "p <= 256", ("proof", FAIL[1], ["main", "call.stripe"])),
    "last": ("offset", "main.pel", "adjust(u, t)", "adjust(s, t)", RETURN),
}
ALTER = {
    "more": ("stack_argument_words", 3, "stack argument count differs from policy"),
    "limit": ("stack_argument_words", 255, "invalid public stack argument layout"),
    "frame": ("stack_bytes", 48, "stack requirement differs from policy"),
    "write": ("parameters", ["usize"] * 6 + ["&mut [u64]"], "invalid public stack argument layout"),
    "plain": ("abi", "arm64-registers-1", "expected a canonical Pel ARM64 library policy"),
}


def mutations(raw):
    for case, (key, value, reason) in ALTER.items():
        policy = json.loads(raw)
        item = policy if key == "abi" else policy["exports"]["stackgate_border"]
        item[key] = value
        yield case, F["canonical"](policy), reason


def stackgate(s):
    result = H["exercise"](s, record_project, "stackgate", "stackgate", (), EDITS, (),
                           {"PEL_FAST": "1", "PEL_NO_DIAGNOSE": "1"}, tails=TAILS)
    folder = s.work / "stackgate-altered"
    folder.mkdir()
    shutil.copytree(s.work / "stackgate.kit/proofs", folder / "proofs")
    rejected = {}
    for case, data, reason in mutations((s.share / "hol/clients/stackgate.policy").read_bytes()):
        altered = s.work / ("stackgate-" + case + ".policy")
        altered.write_bytes(data)
        s.run(s.verifier, "--assemble-library", folder, "--policy", altered, env={"PATH": "/no-tools"},
              reject=reason, name="stackgate policy " + case)
        H["require"]([f.name for f in folder.iterdir()] == ["proofs"], "emitted rejected stack library")
        rejected[case] = F["digest"](data)
    return dict(result, rejected=rejected)


def release_stackgate(root, system, logs):
    changed = list(mutations((root / "hol/clients/stackgate.policy").read_bytes()))
    H["require"](system["stackgate"]["rejected"] == {k: F["digest"](b) for k, b, _ in changed},
                 "different rejected stack arguments")
    return H["validate"](root, system, logs, "stackgate", "stackgate", (), SPECS, CALLS, EDITS, ["digits"], tails=TAILS,
                         extra=[("stackgate policy " + k, r) for k, _, r in changed])
