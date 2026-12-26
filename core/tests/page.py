from pathlib import Path
import re

CORE = Path(__file__).resolve().parents[1]
CHECKER = CORE / "examples/checker"
FOLDER = CORE.parent / "prover/theories/provable"
PROVABLE = """
    rules store unfold kids parts props unique copy same copied cases inject lists equations
    same_tree built moves steps recast rest typed cover made typing binders instances types three
    whole text words opened alike keys kinds refs names spelling entries reads forms lines meant step
    refer crown letters fixed cells told sorts order maker maketype typeline consts trees sorted back
    backs backty backdef backcon only given said
""".split()
READ = ("rules", "text")
IN_IMAGE = {"macos": {"within": "terms", "clean": "vouch", "stands": "vouch"}, "linux": {"within": "terms", "stands": "vouch"}}
APPLIES = {
    system: b"\ntheorem applies: policy body\nproof apply " + name + b"; apply delivered qed\n"
    for system, name in (("macos", b"fits"), ("linux", b"process_fits"))
}
PAGES = {"macos": "policy.thy", "linux": "process.thy"}
MADE = rb"^(?:define|primrec|inductive|theorem|datatype)\s+(\w+)|^specify\s+(\w+)\s+(\w+)"
KNOWN = {b"fits", b"process_fits"}
STARTED = 880
DECODED = 384
CALLS = (44, 92, 140, 188, 300, 372)


def theories(names):
    return b"\n".join((FOLDER / f"{name}.thy").read_bytes() for name in names)


def page(system="macos", code=b""):
    """What a stranger reads: the rules, the reading of a line, and the promise."""
    text = b"\n".join((theories(READ), (CHECKER / "sha256.thy").read_bytes(), (CHECKER / PAGES[system]).read_bytes()))
    return text if system == "macos" else text + b"\n" + before(code)


def bound_names(text, system, source=None):
    for name, module in IN_IMAGE[system].items():
        bound = f"{name}_in_{module}".encode()
        if source is not None and not re.search(rb"\bspec\s+fn\s+" + bound + rb"\s*\(", source):
            continue
        old = rf"\bspec_{name}(?=\b|_def\b)".encode()
        text = re.sub(old, b"spec_" + bound, text)
    return text


def proof(system="macos", code=b""):
    """The proof of the page from the contract of the image, for the names of the image."""
    text = bound_names(theories(name for name in PROVABLE if name not in READ), system)
    if system == "macos":
        return apart(b"\n".join((text, (CHECKER / "process/names.thy").read_bytes(), (CHECKER / "process/hash.thy").read_bytes(), (CHECKER / "join.thy").read_bytes())), page(system))
    names, hash, arrive, start, end = ((CHECKER / f"process/{name}.thy").read_bytes() for name in ("names", "hash", "arrive", "start", "end"))
    return apart(b"\n".join((text, names, hash, arrive, start, started(code), end)), page(system, code))


def made(text):
    return {name for found in re.findall(MADE, text, re.M) for name in found if name}


def apart(text, read):
    """The proof under names of its own: the proof of the image has many names too."""
    names = made(text) - KNOWN
    if both := names & made(read):
        raise ValueError(f"the page and its proof both have {sorted(both)}")
    whole = re.compile(rb"\b(\w+?)((?:_def|_exists|_induct|_cases|_rule\d+)?)\b")

    def own(found):
        for name, end in ((found[0], b""), (found[1], found[2])):
            if name in names:
                return b"own_" + name + end
        return found[0]

    return whole.sub(own, text)


def nest(code, end):
    return "".join(f"(Byte {b} " for b in code) + end + ")" * len(code)


def before(code):
    """The page for a file: the bytes in front of the image, and the promise about both."""
    if len(code) != STARTED:
        raise ValueError(f"the proof is about {STARTED} bytes in front of the image, not {len(code)}")
    return f"""define start_code_bytes (rest:bytes) = {nest(code[:DECODED], "rest")};
define start_text_bytes (rest:bytes) = {nest(code[DECODED:], "rest")};
define start (rest:bytes) = start_code_bytes (start_text_bytes rest);
define policy image = process (start image);
""".encode()


def started(code):
    """What a loaded copy of these bytes gives: the image behind them, and the places of the calls."""
    marks = [0, *(x for at in CALLS for x in (at, at + 4)), DECODED, STARTED]
    cuts = list(zip(marks, marks[1:]))
    lines = [f'define part{k} = {nest(code[a:b], "End")};' for k, (a, b) in enumerate(cuts)]
    tails = ["rest"]
    for k in reversed(range(len(cuts))):
        tails.insert(0, f"(join part{k} {tails[0]})")
    rings = " /\\ ".join(f"rings 0 h (p + {at})" for at in CALLS)
    parts = ", ".join(f"part{k}_def" for k in range(len(cuts)))
    lines.append(f"""theorem start_parts: !h p rest. loaded (start rest) h p ==>
  loaded rest h (p + {STARTED}) /\\ (!x. p <= x ==> x < p + {STARTED} ==> h x < 256) /\\ {rings}
proof
  intro
  have same "{tails[0]} = start rest" {{ simp [start_def, start_code_bytes_def, start_text_bytes_def, {parts}, join_def] }}
  have ready "loaded {tails[0]} h p" {{ rewrite [same]; assumption }}""")
    for k, (a, b) in enumerate(cuts):
        here = f"p + {a}" if a else "p"
        lines.append(f"""  have size{k} "extent part{k} = {b - a}" {{ simp [part{k}_def, extent_def] }}
  have cut{k} "loaded part{k} h ({here}) /\\ loaded {tails[k + 1]} h (({here}) + extent part{k})" {{ apply grouped_load; assumption }}
  have move{k} "({here}) + extent part{k} = p + {b}" {{ rewrite [size{k}]; arith }}
  unfold_at cut{k} [move{k}]
  have small{k} "!x. {here} <= x ==> x < p + {b} ==> h x < 256"
  {{ intro; apply small_loaded "part{k}" "h" "{here}" >> {{ assumption | {{ simp [part{k}_def, small_def] }} | {{ rewrite [size{k}]; arith }} }} }}""")
        if a in CALLS:
            lines.append(f"""  have ring{k} "rings 0 h ({here})" {{ have at "loaded part{k} h ({here})" {{ assumption }}; unfold_at at [part{k}_def]; apply ring_bytes; assumption }}""")
    tests = " ".join(f'by_cases "x < p + {b}" {{ apply small{k} >> {{ assumption | arith }} }}' for k, (a, b) in enumerate(cuts))
    lines.append(f"""  conjs >> {{ assumption | {{ intro; {tests} have no "F" {{ arith }}; absurd }} }}
qed
""")
    return "\n".join(lines).encode()


def theorem(name):
    """The text of one theorem, with its proof."""
    found = re.search(rf"^theorem {name}:.*?\bqed$".encode(), theories(PROVABLE), re.M | re.S)
    return found[0] + b"\n"


def loosened(reference, old, by, constant, *above):
    """`constant` with `by` in place of the condition `old`, and the definitions above it, under new names."""
    lines = {}
    for line in reference.splitlines():
        if made := re.match(rb"define (\w+)", line):
            lines[made[1].decode()] = line
    line = lines[constant].decode()
    if old not in line:
        raise ValueError(f"{constant} has no {old}")
    lines[constant] = line.replace(old, by).encode()
    names = (constant, *above)
    text = b"\n".join(lines[name] for name in names) + b"\n"
    for name in names:
        text = loose(text, name)
    return text


def loose(text, name):
    return re.sub(rf"\b{name}(?=\b|_def\b)".encode(), f"loose_{name}".encode(), text)
