from pathlib import Path
import runpy
import sys


loop = runpy.run_path(str(Path(__file__).with_name("loopcheck.py")))
require = loop["require"]

REGISTERS = {"Mov": (0, 1), "Movz": (0,), "Add": (0, 1, 2), "Sub": (0, 1, 2), "Mul": (0, 1, 2), "Udiv": (0, 1, 2),
             "Andx": (0, 1, 2), "Orr": (0, 1, 2), "Eor": (0, 1, 2), "Addi": (0, 1), "Subi": (0, 1), "Lsr8": (0, 1),
             "Cmp": (0, 1), "CsetEq": (0,), "CsetLo": (0,), "Ldrb": (0, 1, 2), "Strb": (0, 1, 2), "Ldrq": (0, 1, 2),
             "Strq": (0, 1, 2), "Strx": (0,), "Ldrx": (0,), "Cbz": (0,), "Adr": (0,), "Spadd": (0,), "Blr": (0,),
             "Branch": (), "Bne": (), "Blo": (), "Bhs": (), "Subsp": (), "Addsp": (), "Ret": ()}
HIGH = range(19, 29)
FLIP = {"Blo": "Bhs", "Bhs": "Blo"}


def program(text, unit):
    head = "define pel_" + unit + "_code = "
    lines = [line for line in text.splitlines() if line.startswith(head)]
    require(len(lines) == 1 and lines[0].endswith(";"), "expected one instruction list for " + unit)
    body = lines[0][len(head):-1]
    items, at = [], 0
    while body.startswith("Cons ", at):
        at += 5
        if body[at] == "(":
            depth, end = 0, at
            while True:
                depth += {"(": 1, ")": -1}.get(body[end], 0)
                if depth == 0:
                    break
                end += 1
            items.append(body[at + 1:end])
            at = end + 1
        else:
            end = body.index(" ", at)
            items.append(body[at:end])
            at = end
        require(body.startswith(" (", at), "malformed instruction list for " + unit)
        at += 2
    require(body[at:] == "Nil" + ")" * len(items) and render(items) == body, "unexpected instruction list for " + unit)
    return items


def render(items):
    out = "Nil"
    for item in reversed(items):
        out = "Cons " + ("(" + item + ")" if " " in item else item) + " (" + out + ")"
    return out


def replace(text, unit, items):
    head = "define pel_" + unit + "_code = "
    old = head + render(program(text, unit)) + ";"
    new = head + render(items) + ";"
    require(text.count(old) == 1 and old != new, "unchanged instruction list for " + unit)
    return text.replace(old, new)


def opcode(item):
    return item.split()[0]


def operands(item):
    return [int(w) for w in item.split()[1:]]


def registers(item):
    args = operands(item)
    return [args[i] for i in REGISTERS[opcode(item)]]


def conditional(item):
    return opcode(item) in ("Bne", "Blo", "Bhs", "Cbz") or item.startswith("Ext (Bcond ")


def frame(code, unit):
    require(code[0].startswith("Subsp ") and code[-1] == "Ret" and code[-2].startswith("Addsp "), "no frame in " + unit)
    saves, restores = {}, {}
    lo = 1
    while opcode(code[lo]) == "Strx":
        reg, slot = operands(code[lo])
        saves[reg] = slot
        lo += 1
    hi = len(code) - 2
    while opcode(code[hi - 1]) == "Ldrx":
        hi -= 1
        reg, slot = operands(code[hi])
        restores[reg] = slot
    return saves, restores, lo, hi


def homes(code, unit):
    saves, restores, lo, hi = frame(code, unit)
    used = {r for item in code[lo:hi] for r in registers(item) if r in HIGH}
    require(used == {r for r in saves if r in HIGH} == {r for r in restores if r in HIGH}
            and all(saves[r] == restores[r] for r in used), "frame does not save exactly the homes of " + unit)
    return saves, restores, lo, hi, used


def classified(code):
    return all(opcode(item) in REGISTERS for item in code)


def materialized(code, i):
    return (opcode(code[i]) == "Cbz" and opcode(code[i - 1]) in ("CsetEq", "CsetLo")
            and registers(code[i])[0] == registers(code[i - 1])[0])


def cset_branches(code):
    return sum(materialized(code, i) for i in range(1, len(code)))


def features(before, after):
    leaf = "copy_from__pel_u8"
    require(before.keys() <= after.keys() and leaf in after, "missing modules in the register build")
    chosen, counts = None, {}
    for unit in sorted(before):
        code, old = program(after[unit], unit), program(before[unit], unit)
        counts[unit] = dict(default=len(old), registers=len(code), default_fused=cset_branches(old),
                            registers_fused=cset_branches(code))
        if not classified(code) or "Blr" in map(opcode, code) or not code[0].startswith("Subsp "):
            continue
        used = homes(code, unit)[4]
        if used and chosen is None:
            require(classified(old) and not any(r in HIGH for item in old for r in registers(item)),
                    "default build already uses x19-x28 in " + unit)
            chosen = unit
    require(chosen is not None, "no function keeps locals in x19-x28")
    code, old = program(after[chosen], chosen), program(before[chosen], chosen)
    saves, restores, lo, hi, used = homes(code, chosen)
    branches = [[i for i, item in enumerate(c) if conditional(item)] for c in (old, code)]
    require(len(branches[0]) == len(branches[1]), "different branch structure in " + chosen)
    pairs = [(i, j) for i, j in zip(*branches) if materialized(old, i)]
    fused = [j for _, j in pairs]
    require(pairs and all(opcode(code[j]) in ("Bne", "Blo", "Bhs") and opcode(code[j - 1]) == "Cmp" for j in fused)
            and any(opcode(code[j]) in FLIP for j in fused)
            and sum(c["default_fused"] for c in counts.values()) > sum(c["registers_fused"] for c in counts.values()),
            "no fused branch in " + chosen)
    copy = program(after[leaf], leaf)
    wide = [i for i, item in enumerate(copy) if item.startswith("Ext (Ldsr 3 ")]
    require(not {"Subsp", "Addsp", "Strx", "Ldrx", "Adr"} & set(map(opcode, copy))
            and [operands(copy[i].removeprefix("Ext (").removesuffix(")"))[1] for i in wide] == [1, 0]
            and wide[1] == wide[0] + 1 and [opcode(x) for x in copy].count("Ldrb") == 1
            and [opcode(x) for x in copy].count("Strb") == 1, "standard copy is not an 8 byte leaf")
    counts[leaf] = dict(registers=len(copy), wide=len(wide))
    return dict(chosen=chosen, homes=sorted(used), fused=fused, temporary=registers(old[pairs[0][0]])[0], leaf=leaf,
                counts=counts)


def edits(after, found):
    unit, leaf = found["chosen"], found["leaf"]
    code = program(after[unit], unit)
    saves, restores, lo, hi, used = homes(code, unit)
    home = max(used)
    taken = {r for item in code for r in registers(item)}
    spare = min(r for r in HIGH if r not in taken)

    def frame_edit(store):
        altered = list(code)
        at = next(i for i in (range(1, lo) if store else range(hi, len(code) - 2))
                  if operands(altered[i])[0] == home)
        altered[at] = f"Mov {home} {home}"
        return altered

    unsaved = list(code)
    for i in range(lo, hi):
        if home in registers(unsaved[i]):
            args = operands(unsaved[i])
            positions = REGISTERS[opcode(unsaved[i])]
            unsaved[i] = " ".join([opcode(unsaved[i]), *(str(spare if k in positions and a == home else a)
                                                         for k, a in enumerate(args))])
    flipped, stale = list(code), list(code)
    at = next(j for j in found["fused"] if opcode(code[j]) in FLIP)
    flipped[at] = FLIP[opcode(code[at])] + " " + str(operands(code[at])[0])
    at = found["fused"][0]
    temp = found["temporary"]
    require(code[at - 1] == f"Cmp {temp} 11" and code[at - 2] == "Movz 11 2"
            and code[at - 3] == f"Add {temp} {temp} 11" and code[at].startswith("Bne ")
            and "Cmp 3 2" in code[lo:at] and "Cmp 1 3" in code[lo:at], "expected the entry test of n <= k <= size")
    zero = f"Cbz {temp} {operands(code[at])[0]}"
    equivalent = list(code)
    equivalent[at] = zero
    stale[at - 1:at + 1] = [f"Mov {temp} 2", zero]
    copy = program(after[leaf], leaf)

    def one(predicate, label):
        hits = [i for i, item in enumerate(copy) if predicate(item)]
        require(len(hits) == 1, "expected one instruction for " + label)
        return hits[0]

    def change(at, item):
        altered = list(copy)
        altered[at] = item
        return replace(after[leaf], leaf, altered)

    guard = one(lambda x: opcode(x) == "Movz" and operands(x)[1] == 8, "guard")
    load = one(lambda x: x.startswith("Ext (Ldsr 3 1 "), "load")
    store = one(lambda x: x.startswith("Ext (Ldsr 3 0 "), "store")
    byte_load, byte_store = one(lambda x: opcode(x) == "Ldrb", "byte load"), one(lambda x: opcode(x) == "Strb", "byte store")
    compare = guard + 2
    sz, kd, t, n, m, opt, sh = operands(copy[load].removeprefix("Ext (").removesuffix(")"))
    require(opcode(copy[compare - 1]) == "Sub" and copy[compare] == f"Cmp {operands(copy[compare - 1])[0]} {operands(copy[guard])[0]}"
            and opcode(copy[compare + 1]) == "Blo" and sh == 0 and [t, n, m] == operands(copy[byte_load])
            and operands(copy[store].removeprefix("Ext (").removesuffix(")"))[2:5] == operands(copy[byte_store]),
            "different wide and byte copy accesses")
    ret = "the postcondition does not follow at the return"
    wide, tail = (f"a condition is not provable at q + {4 * at} (" for at in (load, byte_load))
    return {
        "frame_save": (unit, replace(after[unit], unit, frame_edit(True)), ret),
        "frame_restore": (unit, replace(after[unit], unit, frame_edit(False)), ret),
        "unsaved": (unit, replace(after[unit], unit, unsaved), "the saved registers are not shown to be kept"),
        "fused_flip": (unit, replace(after[unit], unit, flipped), "the measure of the loop is not shown to go down"),
        "fused_valid": (unit, replace(after[unit], unit, equivalent), None),
        "fused_temp": (unit, replace(after[unit], unit, stale), ret),
        "guard": (leaf, change(guard, f"Movz {operands(copy[guard])[0]} 1"), wide),
        "remaining": (leaf, change(compare, f"Cmp {operands(copy[compare - 1])[1]} {operands(copy[compare])[1]}"), wide),
        "tail_load": (leaf, change(byte_load, copy[load]), tail),
        "tail_store": (leaf, change(byte_store, copy[store]),
                       f"the value of an 8-byte store at q + {4 * byte_store} is not 8 known bytes"),
        "tail_copy": (leaf, replace(after[leaf], leaf, [copy[load] if i == byte_load else copy[store] if i == byte_store
                                                        else item for i, item in enumerate(copy)]), tail),
    }


def evidence(s, roots, found):
    after = sources(roots)
    folders = {}
    for unit in (found["chosen"], found["leaf"]):
        folders[unit] = next(folder for _, folder in sorted(roots.items()) if (folder / (unit + "_code.thy")).is_file())
    rejected = {}
    root = s.work / "altered-homes"
    root.mkdir()

    def prove(label, build, unit, text, reject=None, update=None):
        directory = root / label
        directory.mkdir(exist_ok=True)
        source = directory / (unit + ".thy")
        output = source.with_suffix(".lib")
        trace = source.with_suffix(".holproof")
        source.write_text(text)
        inputs = [Path(p) for p in (build / (unit + ".uses")).read_text().splitlines()]
        if update:
            expected = (build / update.name).resolve(strict=True)
            matches = [i for i, p in enumerate(inputs) if p.resolve(strict=True) == expected]
            require(len(matches) == 1, "expected a single dependency on " + update.name)
            inputs[matches[0]] = update
        source.with_suffix(".uses").write_text("".join(str(p.resolve()) + "\n" for p in inputs))
        paths = [arg for p in inputs for arg in ("--use", p)]
        s.run(s.bin / "pel-prover", *paths, "--save", output, source, "--export", trace,
              env={"PEL_GIVEN_CHECK": "1"}, reject=reject, name="homes " + label + " " + unit)
        require((output.is_file() and trace.is_file()) if not reject else (not output.exists() and not trace.exists()),
                "unexpected proof output " + label)
        return output

    replay = None
    for label, (unit, text, reason) in edits(after, found).items():
        build = folders[unit]
        fresh = prove(label, build, unit + "_code", text)
        prove(label, build, unit + "_body", (build / (unit + "_body.thy")).read_text(), reason, fresh)
        if reason is None:
            replay = s.run(sys.executable, "-IB", s.share / "hol/checkall.py", "--go", s.bin / "pel-check",
                           "--py", "all", "--log", root / "checked", fresh.parent,
                           name="replay homes " + label).decode().strip().splitlines()[-1]
            runpy.run_path(str(s.share / "hol/loopbudget.py"))["check_replay"](label, replay, "all")
        else:
            rejected[label] = dict(unit=unit + "_body", reason=reason)
    require(replay, "missing valid branch variant")
    return rejected, replay


def sources(roots):
    found = {}
    for folder in roots.values():
        for path in folder.glob("*_code.thy"):
            unit = path.name.removesuffix("_code.thy")
            if unit == "main":
                continue
            text = path.read_text()
            require(found.setdefault(unit, text) == text, "different code for " + unit)
    return found
