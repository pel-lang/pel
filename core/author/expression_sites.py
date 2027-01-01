import ast
from itertools import chain, permutations, product
import re

import component
from author import discover, window
from verify import Rejected


BINARY = {ast.Add: "+", ast.Sub: "-", ast.Mult: "*", ast.Div: "/", ast.BitAnd: "&",
          ast.BitOr: "|", ast.BitXor: "^", ast.LShift: "<<", ast.RShift: ">>"}
WRAPPING = {"wrapping_add": "+", "wrapping_sub": "-", "wrapping_mul": "*"}


def _expression(node, names, width, ops):
    def part(child):
        return _expression(child, names, width, ops)

    if isinstance(node, ast.Name) and node.id in names:
        return ("var", names.index(node.id))
    if isinstance(node, ast.Constant) and type(node.value) is int and 0 <= node.value < 1 << width:
        return ("num", node.value)
    if isinstance(node, ast.BinOp) and type(node.op) in BINARY:
        op = BINARY[type(node.op)]
        ops.append(op)
        return (op, part(node.left), part(node.right))
    if isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute) and not node.keywords:
        method = node.func.attr
        arg = part(node.func.value)
        if width == 64 and method in WRAPPING and len(node.args) == 1:
            op = WRAPPING[method]
            ops.append(op)
            return (op, arg, part(node.args[0]))
        if not node.args and width == 64 and method in ("leading_zeros", "trailing_zeros"):
            if method == "trailing_zeros":
                ops.append("rbit")
                arg = ("rbit", arg)
            ops.append("clz")
            return ("clz", arg)
    raise ValueError


def _equations(page):
    slots = window.parameters(page)
    names = [name for name, _ in page.parameters]
    results = page.row["results"]
    types = set(results) | {kind for _, kind in page.parameters}
    if slots > 3 or not (types <= {"usize", "u64"} or types == {"u32"}):
        return None
    width = 32 if types == {"u32"} else 64
    equations, ops = {}, []
    labels = ["result"] if len(results) == 1 else ["result.0", "result.1"]
    for clause in page.ensures:
        label, _, rhs = clause.partition("==")
        label = label.strip()
        if label not in labels or label in equations or not re.fullmatch(r"[a-zA-Z_0-9.() +*/|&<>^-]{1,512}", rhs):
            return None
        try:
            equations[label] = _expression(ast.parse(rhs.strip(), mode="eval").body, names, width, ops)
        except (SyntaxError, ValueError, RecursionError):
            return None
    if len(equations) != len(labels) or not 1 <= len(ops) <= 12:
        return None
    return slots, width, ops, [equations[label] for label in labels]


def _form(op, parts):
    if op in ("+", "*", "&", "^", "|"):
        parts = sorted(item for x in parts for item in (x[1:] if x[0] == op else (x,)))
    return (op, *parts)


def _bind(term, inputs):
    if term[0] == "var":
        return ("var", inputs[term[1]])
    if term[0] == "num":
        return term
    return _form(term[0], [_bind(t, inputs) for t in term[1:]])


def _operation(w, width):
    if (32 << (w >> 31)) != width or (w & 31) >= 16:
        return None
    d, n, m = w & 31, w >> 5 & 31, w >> 16 & 31
    if n >= 16:
        return None
    if w & 0x3F800000 == 0x11000000:
        imm = (w >> 10 & 4095) << (12 * (w >> 22 & 1))
        return ("-" if w >> 30 & 1 else "+"), d, (n, ("num", imm))
    if w & 0x1F800000 == 0x12000000 and w >> 29 & 3 != 3:
        ones, rotate = w >> 10 & 63, w >> 16 & 63
        length = ((w >> 22 & 1) << 6 | (ones ^ 63)).bit_length() - 1
        if length < 1 or 1 << length > width or (ones + 1) % (1 << length) == 0:
            return None
        size = 1 << length
        rotate %= size
        bits = (1 << (ones % size + 1)) - 1
        part = (bits >> rotate | bits << (size - rotate)) & ((1 << size) - 1)
        imm = sum(part << i for i in range(0, width, size))
        return ("&", "|", "^")[w >> 29 & 3], d, (n, ("num", imm))
    if w & 0xFFFFFC00 in (0xDAC00000, 0xDAC01000):
        return ("clz" if w & 4096 else "rbit"), d, (n,)
    if w & 0x7F800000 == 0x53000000 and w >> 22 & 1 == w >> 31:
        r, s = w >> 16 & 63, w >> 10 & 63
        if r < width and s == width - 1:
            return ">>", d, (n, ("num", r))
        if r < width and r == s + 1:
            return "<<", d, (n, ("num", width - r))
    if m >= 16:
        return None
    if w & 0x3FE0FC00 == 0x0B000000:
        return ("-" if w >> 30 & 1 else "+"), d, (n, m)
    if w & 0x1FE0FC00 == 0x0A000000 and w >> 29 & 3 != 3:
        return ("&", "|", "^")[w >> 29 & 3], d, (n, m)
    if w & 0x7FE0FC00 == 0x1B007C00:
        return "*", d, (n, m)
    if w & 0x7FE0FC00 == 0x1AC00800:
        return "/", d, (n, m)
    return None


def _outputs(values, expressions, coverage):
    matches = [[r for r in values if values[r][0] == term] for term in expressions]
    for regs in product(*matches):
        used = 0
        for reg in regs:
            used |= values[reg][1]
        if len(set(regs)) == len(regs) and used == coverage:
            yield regs[0] if len(regs) == 1 else list(regs)


def _ranges(words, slots, width, ops, equations):
    roots = {term[0] for term in equations}
    decoded = [_operation(w, width) for w in words]
    for start, first in enumerate(decoded):
        if first is None or first[0] not in ops:
            continue
        values, live = {}, set()
        targets = None
        for i, step in enumerate(decoded[start:start + len(ops)]):
            if step is None or step[0] not in ops:
                break
            op, dest, operands = step
            parts, used, cost = [], 1 << i, 1
            for reg in operands:
                if isinstance(reg, tuple):
                    parts.append(reg)
                    continue
                if reg not in values:
                    live.add(reg)
                    values[reg] = ("var", reg), 0, 0
                term, mask, weight = values[reg]
                parts.append(term)
                used |= mask
                cost += weight
            if len(live) > slots or cost > len(ops):
                break
            term = _form(op, parts)
            values[dest] = term, used, cost
            if len(live) != slots or op not in roots:
                continue
            if targets is None:
                targets = [(args, [_bind(e, args) for e in equations]) for args in permutations(sorted(live))]
            for args, outputs in targets:
                if term not in outputs:
                    continue
                for output in _outputs(values, outputs, (1 << (i + 1)) - 1):
                    yield dict(offset=4 * start, bytes=4 * (i + 1), inputs=list(args), output=output)


def proposals(program: bytes, page, within: str | None = None) -> list[dict]:
    rule = _equations(page)
    if rule is None:
        return []
    names = [within] if within is not None else sorted(component.retained_names(program))
    found = []
    budget = 256 * 1024
    for name in names:
        try:
            _, body = component.extract(program, name, True)
        except Rejected:
            if within is not None:
                raise
            continue
        if len(body) > 16384:
            continue
        budget -= len(body)
        if budget < 0:
            raise Rejected("limit the expression search to one symbol with --within")
        matches = _ranges(discover._words(body), *rule)
        first = next(matches, None)
        if first is None:
            continue
        try:
            placement = component.match(program, name, body)
        except Rejected:
            if within is not None:
                raise
            continue
        if page.macos and placement["platform"] != "macos-arm64":
            continue
        for match in chain((first,), matches):
            found.append(dict(symbol=name, **match, program=placement["sha256"]))
            if len(found) > 32:
                raise Rejected("too many possible expressions in the selected code")
    return found
