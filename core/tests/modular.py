import re

HEAD = re.compile(r"(pub )?(fn|const|spec fn|lemma|struct) (\w+)")
PARAMETER = re.compile(r"(\w+): (&mut \[u32\]|&\[u32\]|usize)")
STORE = (
    "forall zz in 0..{0}: placed(h, a, zz) == true, "
    "forall zz in 0..{0}: new(a, zz, zz) == true, "
    "forall zz in 0..{0}: fine(a, zz) == true"
)
REFUSALS = {
    "usize": "NONE",
    "bool": "false",
    "(usize, usize)": "(NONE, NONE)",
    "(usize, usize, usize)": "(NONE, 0, 0)",
    "admit": "(NONE, 0)",
    "add": "(NONE, n)",
    "rebuild": "(NONE, n)",
}
REAL = {"seal_store", "poke", "hold"}
KERNEL = {"admit", "add", "fits", "rebuild"}
CELLS = 405275648


def items(source):
    source = re.sub(r"^((?:pub )?fn [^\n{]*\S) \{$", r"\1\n{", source, flags=re.M)
    parts = re.split(
        r"\n(?=(?:pub )?(?:fn|const|spec fn|lemma|struct) )", "\n" + source
    )
    return [x for x in parts if HEAD.match(x)]


def name_of(item):
    return HEAD.match(item)[3]


def result_of(item):
    return re.search(r"-> (.+)", item)[1].strip()


def functions(source):
    whole = re.compile(r"\b(b|d|g): &")
    found = [x for x in items(source) if x.startswith("fn ")]
    return [name_of(x) for x in found if not whole.search(x.split("\n", 1)[0])]


def refusing(item):
    top = item.split("\n{", 1)[0]
    value = REFUSALS.get(name_of(item)) or REFUSALS[result_of(item)]
    return f"{top}\n{{\n    return {value};\n}}\n"


def renamed(text, names, cell):
    for i, name in enumerate(names):
        text = re.sub(rf"\b{name}\b(?!\()", f"{cell[0]}[{cell[1] + i}]", text)
    return text


def wrapper(item):
    name, top = name_of(item), item.split("\n{", 1)[0]
    parameters = PARAMETER.findall(top.split("->")[0])
    shared = any(p == "s" for p, _ in parameters)
    inner = ("input", "w") if shared else ("input",)
    slices = [
        f"{p}: {t}" for p, t in parameters if t != "usize" and p not in inner
    ]
    scalars = [p for p, t in parameters if t == "usize"]
    if not shared and "input: " in top:
        slices.append("input: &[u32]")
    cell = ("s", CELLS) if shared else ("v", 0)
    found = re.search(r"requires (.*?)(?=\n    ensures|\Z)", top, re.S)
    needs, lead = found[1] if found else "", ""
    for size in ("s[NODES]", "n"):
        if f"store(h, a, {size}) == true" in needs:
            needs = needs.replace(f"store(h, a, {size}) == true", STORE.format(size))
            lead += f"    storing(h, a, {size}, {size});\n"
    ages = re.search(r"calm\(q, (.+?), q\.len\(\)\) == true", needs)
    if ages:
        aged = f"forall zz in 0..q.len(): aged(q, {ages[1]}, zz) == true"
        needs = needs.replace(ages[0], aged)
        lead += f"    calming(q, {ages[1]}, q.len());\n"
    if shared:
        needs = needs.replace("w.len() == 8388608, ", "")
        needs = needs.replace("input.len()", "(s.len() - TABLE)")
        if "input: " in top:
            needs = "s.len() > TABLE, " + needs
    clauses = [renamed(needs, scalars, cell)] if needs else []
    if scalars and not shared:
        slices.append("v: &[u32]")
        clauses.append(f"v.len() >= {len(scalars)}")
    if scalars and shared:
        clauses.append("s.len() > 864027648")
    reads = "".join(
        f"    let {p} = {cell[0]}[{cell[1] + i}];\n" for i, p in enumerate(scalars)
    )
    kind = result_of(item)
    count = kind.count(",") + 1
    names = ", ".join(f"r{i}" for i in range(count))
    names = f"({names})" if count > 1 else names
    back, shown = (kind, names) if count < 3 else ("usize", "r0")
    needs = "    requires " + ",\n        ".join(clauses) + "\n" if clauses else ""
    given = ", ".join(p for p, _ in parameters)
    if shared and "input: " in top:
        given = given.replace("s, input", "s[0..TABLE], s[TABLE..]")
    if shared and "w: " in top:
        given = given.replace("s, w", "s[0..WORDS], s[WORDS..TABLE]")
        given = given.replace("s[0..TABLE], s[TABLE..], w", "s[0..WORDS], s[TABLE..], s[WORDS..TABLE]")
    return (
        f"\npub fn probe({', '.join(slices)}) -> {back}\n    stack 2048\n{needs}{{\n"
        f"{renamed(lead, scalars, cell)}{reads}"
        f"    let {names} = {name}({given});\n    return {shown};\n}}\n"
    )


def emptied(terms, replay):
    found = set()
    for item in items(terms) + items(replay):
        top = item.split("\n{", 1)[0]
        if HEAD.match(item)[2] == "fn" and "ensures" in top:
            if "h: &mut" in top or name_of(item) in KERNEL:
                found.add(name_of(item))
    return found - REAL


def isolated(terms, replay, name):
    kernel, own = items(terms), items(replay)
    known = {name_of(x): x for x in kernel + own if HEAD.match(x)[2] == "fn"}
    body = known[name].split("\n{", 1)[1]
    calls = {c for c in re.findall(r"\b(\w+)\(", body) if c in known} - REAL - {name}

    def reduced(item):
        if name_of(item) not in calls or HEAD.match(item)[2] != "fn":
            return item
        top = item.split("\n{", 1)[0]
        writes = "h: &mut" in top or name_of(item) in KERNEL
        return refusing(item) if writes and "ensures" in top else item

    public = known[name].startswith("pub ")
    text = "use terms;\nuse trace;\n\n" + "\n".join(
        reduced(x) for x in own if public or not x.startswith("pub ")
    )
    if not public:
        text += wrapper(known[name])
    chosen = name if public else "probe"
    return "\n".join(map(reduced, kernel)).encode(), text.encode(), chosen
