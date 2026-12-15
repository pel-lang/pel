import hashlib
from pathlib import Path
import re
import runpy


loop = runpy.run_path(str(Path(__file__).with_name("loopcheck.py")))
require = loop["require"]


def check_fill(code, head, start, split, fast, tail, reg, counter, width, left, layout):
    require(head == 5 and split - start in (3, 4) and fast == split + 3 and tail == fast + 3,
            "wrong guarded fill layout")
    wide, scalar = code[split + 1], code[fast + 1]
    dst, at, value = scalar >> 5 & 31, scalar >> 16 & 31, scalar & 31
    packed = wide & 31
    require(scalar == 0x38206800 | at << 16 | dst << 5 | value
            and wide == 0xF8206800 | at << 16 | dst << 5 | packed, "wrong fill store")
    expected = [0xD2800000 | reg, 0xD3401C00 | value << 5 | packed, 0xB200C3E0 | width,
                0x9B007C00 | width << 16 | packed << 5 | packed, 0xD2800100 | width]
    require(code[:head] == expected, "wrong fill initialization")
    regs = {dst, value, packed, reg, counter, width, left}
    require(len(regs) == 7 and max(regs) < 16, "aliased fill registers")
    offset = None
    if split == start + 4:
        add = code[start + 1]
        x, y = add >> 5 & 31, add >> 16 & 31
        require(add == 0x8B000000 | y << 16 | x << 5 | at and (x == reg) != (y == reg), "wrong fill offset")
        offset = x if y == reg else y
        require(len(regs | {at, offset}) == 9 and max(at, offset) < 16, "aliased fill offset")
    else:
        require(at == reg, "wrong fill index")
    if layout is not None:
        require(layout == (dst, offset, counter, value), "wrong fill arguments")


def linear(code, layout, fill, same=False):
    require(len(code) >= 12, "truncated loop")
    back = {}
    edges = {}
    for pos, word in enumerate(code):
        edge = loop["branch"](word, pos)
        if edge:
            kind, dest, _ = edge
            if dest < pos:
                require(kind == "b", "unexpected conditional back edge")
                back[pos] = dest
            else:
                require(kind == "cond" and pos < dest < len(code), "unexpected copy branch")
                edges[pos] = dest
    require(len(back) == len(edges) == 2 and len(set(back.values())) == 1, "expected two guarded loops")
    head = next(iter(back.values()))
    fast, tail = sorted(back)
    start, split = sorted(edges)
    require(start == head + 1 and edges[start] == tail + 1 and edges[split] == fast + 1
            and code[start] & 15 == 2 and code[split] & 15 == 3
            and head < start < split < fast < tail, "wrong copy guards")
    strides = []
    for pos in back:
        word = code[pos - 1]
        require(word & 0xFFC00000 == 0x91000000 and (word & 31) == (word >> 5 & 31), "missing advance")
        strides.append((word & 31, word >> 10 & 4095))
    reg, step = strides[0]
    require(2 <= step <= 8 and strides[1] == (reg, 1), "incorrect advances")
    paths = loop["paths"](code, head)
    counter = (code[head] >> 16) & 31
    require((code[head] >> 5 & 31) == reg and code[head] & 0xFFE0FC1F == 0xEB00001F, "wrong count comparison")
    require(step in (2, 4, 8) and split >= start + 3
            and code[tail + 1:] == [0xAA0003E0 | counter << 16, 0xD65F03C0], "wrong loop exit")
    marker = head - 1 if fill else split - 3
    stride_reg, left = code[marker] & 31, code[split - 2] & 31
    require(len({reg, counter, stride_reg, left}) == 4 and max(reg, counter, stride_reg, left) < 16
            and code[marker] == 0xD2800000 | step << 5 | stride_reg
            and code[split - 2] == 0xCB000000 | reg << 16 | counter << 5 | left
            and code[split - 1] == 0xEB00001F | stride_reg << 16 | left << 5, "wrong remaining length check")
    if fill:
        require(step == 8, "wrong fill width")
        check_fill(code, head, start, split, fast, tail, reg, counter, stride_reg, left, layout)
    else:
        require(head == 1 and code[0] == 0xD2800000 | reg and split >= start + 4 and fast == split + 4
                and tail == fast + 4, "wrong guarded copy layout")
        word, byte = code[split + 1:split + 3], code[fast + 1:fast + 3]
        size_bits = (step.bit_length() - 1) << 30
        require(byte[0] & 0xFFE0FC00 == 0x38606800 and byte[1] & 0xFFE0FC00 == 0x38206800
                and byte[0] & 31 == byte[1] & 31 and word == [op | size_bits for op in byte],
                "different scalar and wide copy accesses")
        source, dest = ((op >> 5) & 31 for op in byte)
        loaded = byte[0] & 31
        fixed = {source, dest, counter, reg, stride_reg, left}
        read, write = ((op >> 16) & 31 for op in byte)
        require((source == dest) == same and len(fixed) == 6 - int(same)
                and max(fixed | {loaded}) < 16 and loaded not in fixed | {write}, "aliased copy registers")
        offsets, bases = {}, set()
        for op in code[start + 1:split - 3]:
            target, x, y = op & 31, (op >> 5) & 31, (op >> 16) & 31
            require(op & 0xFFE0FC00 == 0x8B000000 and max(target, x, y) < 16
                    and (x == reg) != (y == reg) and target not in offsets.keys() | fixed, "wrong copy offset")
            offsets[target] = x if y == reg else y
            bases.add(offsets[target])
        require(offsets.keys() == {read, write} - {reg} and not bases & (offsets.keys() | {loaded, stride_reg, left}),
                "incorrect offset dependency")
        if layout is not None:
            require(layout == (source, offsets.get(read), dest, offsets.get(write), counter), "wrong slice argument")
    return dict(paths, stride=step), counter


def both_directions(code, layout):
    require(len(code) >= 24, "truncated two-way copy")
    branch = loop["branch"]
    split = branch(code[1], 1)
    require(split and split[0] == "cond" and split[2] == 0x54000002 and 3 < split[1] < len(code) - 1,
            "wrong direction branch")
    pivot = split[1]
    src, dst = code[0] >> 5 & 31, code[0] >> 16 & 31
    base, count = code[12] >> 5 & 31, code[2] >> 16 & 31
    current, zero, stride = code[2] & 31, code[3] & 31, code[6] & 31
    fixed = {src, dst, base, count, current, stride}
    require(len(fixed) == 6 and max(fixed | {zero}) < 16 and zero not in fixed
            and code[0] == 0xEB00001F | src << 5 | dst << 16
            and code[2] == 0xAA0003E0 | count << 16 | current
            and code[3] == 0xD2800000 | zero and code[4] == 0xEB00001F | zero << 5 | current << 16
            and branch(code[5], 5) == ("cond", len(code) - 2, 0x54000002)
            and code[6] == 0xD2800100 | stride
            and code[7] == 0xEB00001F | current << 5 | stride << 16
            and branch(code[8], 8) == ("cond", 15, 0x54000003) and pivot == 21,
            "invalid direction or reverse guard")
    if layout is not None:
        require(layout == (base, src, dst, count), "wrong two-way copy parameters")
    forward, counter = linear(code[pivot:], (base, src, base, dst, count), False, True)
    require(count == counter, "different copy lengths")
    require(code[10:12] == code[16:18] and code[12:14] == [w | 3 << 30 for w in code[18:20]],
            "different reverse accesses")
    load, store = code[18:20]
    read, write = load >> 16 & 31, store >> 16 & 31
    value = load & 31
    scratch = {read, write, value}
    require(read != write and value != write and not fixed & scratch and max(scratch) < 16
            and load == 0x38606800 | read << 16 | base << 5 | value
            and store == 0x38206800 | write << 16 | base << 5 | value, "wrong reverse memory operation")
    offsets = {}
    for word in code[10:12]:
        reg, x, y = word & 31, word >> 5 & 31, word >> 16 & 31
        require(word & 0xFFE0FC00 == 0x8B000000 and (x == current) != (y == current), "wrong descending offset")
        offsets[reg] = x if y == current else y
    require(offsets == {read: src, write: dst}, "wrong descending addresses")
    for pos, amount in ((9, 8), (15, 1)):
        require(code[pos] == 0xD1000000 | amount << 10 | current << 5 | current
                and branch(code[pos + 5], pos + 5) == ("b", 3, 0x14000000), "wrong descending path")
    backward = loop["paths"](code[2:], 1)
    require(forward["stride"] == 8 and forward["entry"] == backward["entry"] == 1, "different loop guards")
    paths = {k: max(forward[k], backward[k]) for k in ("entry", "cycle", "exit")}
    paths["entry"] += 2
    return dict(paths, forward=forward, backward=backward, stride=8), count


def checked_image(info, digest, size, layout=None, *, fill=False, within=False):
    code = loop["decode"](info, digest, size)
    require(not (fill and within), "ambiguous loop type")
    if within:
        paths, counter = both_directions(code, layout)
    else:
        paths, counter = linear(code, layout, fill)
    step = paths["stride"]
    rate, prefix = max(paths["cycle"], paths["exit"]), paths["entry"]
    per = (rate + step - 1) // step
    slack = (step - 1) * (rate - per)
    value = f"(r {counter})"
    expected = f"({prefix} + ((if {value} < {step} then {rate} * {value} else {per} * {value} + {slack}) + {rate}))"
    require(info["bound"] == expected, "wrong piecewise step bound")
    return dict(paths, per_element=per, tail_allowance=slack)


def edits(text, *, fill=False):
    def one(pattern):
        results = list(re.finditer(pattern, text))
        require(len(results) == 1, "expected one instruction for " + pattern)
        return results[0]
    def change(pattern, replace):
        hit = one(pattern)
        altered = text[:hit.start()] + hit.expand(replace) + text[hit.end():]
        require(altered != text, "unchanged loop mutation")
        return altered
    edits = {
        "exit": (change(r"\(Bhs (\d+)\)", r"(Blo \1)"), "the next state needs"),
        "cut": (change(r"\(Movz (\d+) 8\)", r"(Movz \1 7)"), "the loop invariant on entry" if fill else "the next state needs"),
        "branch": (change(r"\(Blo (\d+)\)", r"(Bhs \1)"), "the next state needs"),
        "write": (change(r"\(Ldsr 3 0 ", "(Ldsr 2 0 "), "loop invariant after the body"),
        "advance": (change(r"\(Addi (\d+) \1 8\)", r"(Addi \1 \1 7)"), "loop invariant after the body"),
        "tail": (change(r"\(Addi (\d+) \1 1\)", r"(Addi \1 \1 2)"), "loop invariant after the body"),
    }
    if fill:
        edits.update({
            "mask": (change(r"\(LogI 1 1 (\d+) 31 0 0 48\)", r"(LogI 1 1 \1 31 0 0 56)"), "does not give a state"),
            "broadcast": (change(r"\(Mul (\d+) \1 (\d+)\)", r"(Mul \1 \1 \1)"), "the loop invariant on entry"),
            "scalar": (change(r"\(Strb (\d+) ", "(Strb 3 "), "loop invariant after the body"),
        })
    else:
        edits["read"] = (change(r"\(Ldsr 3 1 ", "(Ldsr 2 1 "), "loop invariant after the body")
    return edits


def direction_edits(text):
    def replace(pattern, target, expected, index):
        hits = list(re.finditer(pattern, text))
        require(len(hits) == expected, "wrong number of two-way instructions for " + pattern)
        hit = hits[index]
        altered = text[:hit.start()] + hit.expand(target) + text[hit.end():]
        require(altered != text, "unchanged two-way copy mutation")
        return altered

    edits = {"direction": (replace(r"\(Bhs (\d+)\)", r"(Blo \1)", 3, 0), "loop invariant on entry")}
    for index, (name, op) in enumerate((("back", "Subi"), ("front", "Addi"))):
        edits[name + "_exit"] = (replace(r"\(Bhs (\d+)\)", r"(Blo \1)", 3, index + 1), "the next state needs")
        edits[name + "_guard"] = (replace(r"\(Blo (\d+)\)", r"(Bhs \1)", 2, index), "the next state needs")
        for kind, bit in (("read", 1), ("write", 0)):
            change = replace(rf"\(Ldsr 3 {bit} ", f"(Ldsr 2 {bit} ", 2, index)
            edits[name + "_" + kind] = (change, "loop invariant after the body")
        for kind, step, new in (("word", 8, 7), ("byte", 1, 2)):
            change = replace(rf"\({op} (\d+) \1 {step}\)", rf"({op} \1 \1 {new})", 1, 0)
            reason = "the next state needs" if name == "back" else "loop invariant after the body"
            edits[name + "_" + kind] = (change, reason)
    return edits


def evidence(s, build, leaf, steps, *, fill=False, within=False):
    operation = "within" if within else "fill" if fill else "copy"
    image = (build / "program.bin").read_bytes()
    info = dict(bytes=image.hex(), bound=steps["bound"])
    costs = checked_image(info, hashlib.sha256(image).hexdigest(), len(image), fill=fill, within=within)
    code = leaf + "_code"
    body = leaf + "_body"
    count = leaf + "_steps"
    reasons = {}
    root = s.work / ("altered-" + operation)
    root.mkdir()

    def prove(label, unit, text, reject=None, update=None, omit=None):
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
        if omit:
            item, = (p for p in inputs if p.stem == omit)
            inputs.remove(item)
        paths = [arg for p in inputs for arg in ("--use", p)]
        s.run(s.bin / "pel-prover", *paths, "--save", output, source, "--export", trace,
              env={"PEL_GIVEN_CHECK": "1"}, reject=reject, name=operation + " " + label + " " + unit)
        require((output.is_file() and trace.is_file()) if not reject else (not output.exists() and not trace.exists()),
                "unexpected proof output " + label)
        if reject:
            reasons[label] = reject
        return output

    def text(unit):
        return (build / (unit + ".thy")).read_text()

    cases = direction_edits(text(code)) if within else edits(text(code), fill=fill)
    for name, (altered, reason) in cases.items():
        fresh = prove(name, code, altered)
        prove(name, body, text(body), reason, fresh)
    if within:
        prove("missing", body, text(body), "loop invariant after the body", omit="bulk_suffix")
    elif fill:
        prove("missing", body, text(body), "bulk_repeat_value", omit="repeat_byte")
    else:
        prove("missing", body, text(body), "bulk_limit_8", omit="bulk")
    bound = info["bound"]
    short = bound.replace(f"else {costs['per_element']} *", f"else {costs['per_element'] - 1} *")
    require(bound in text(count) and bound != short, "missing cost proof")
    prove("budget", count, text(count).replace(bound, short), "arith cannot prove this")
    return dict(info, costs=costs, rejections=reasons)
