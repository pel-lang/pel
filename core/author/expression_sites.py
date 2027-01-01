import ast
from functools import lru_cache
from itertools import chain, permutations, product
import re

import component
from author import discover, loop_sites, window
from verify import Rejected


BINARY = {ast.Add: "+", ast.Sub: "-", ast.Mult: "*", ast.Div: "/", ast.Mod: "%", ast.BitAnd: "&",
          ast.BitOr: "|", ast.BitXor: "^", ast.LShift: "<<", ast.RShift: ">>"}
WRAPPING = {"wrapping_add": "+", "wrapping_sub": "-", "wrapping_mul": "*"}
MAX_STEPS = 12
WIDTHS = {"u8": 32, "u16": 32, "u32": 32, "u64": 64, "usize": 64}
CONDITIONS = {ast.Eq: 0, ast.NotEq: 1, ast.GtE: 2, ast.Lt: 3, ast.Gt: 8, ast.LtE: 9}
REVERSED = {0: 0, 1: 1, 2: 9, 3: 8, 8: 3, 9: 2}
REGISTERS = {*range(16), *range(19, 29)}
VECTORS = {*range(8), *range(16, 32)}
BYTE_COMPARISONS = {"==": 0x6E208C00, ">": 0x6E203400, ">=": 0x6E203C00}
FLAGS = -1


def _expression(node, names, width, ops):
    def part(child):
        return _expression(child, names, width, ops)

    if isinstance(node, ast.Name) and node.id in names:
        return ("var", names.index(node.id))
    if isinstance(node, ast.Constant) and type(node.value) is int and 0 <= node.value < 1 << width:
        ops.append("mov")
        return ("num", node.value)
    if isinstance(node, ast.BinOp) and type(node.op) in BINARY:
        op = BINARY[type(node.op)]
        left, right = part(node.left), part(node.right)
        if op in ("/", "%") and right == ("num", 0):
            raise ValueError
        if op == "%":
            ops.extend(("-", "*", "/"))
            return ("-", left, ("*", ("/", left, right), right))
        ops.append(op)
        return (op, left, right)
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


def _equations(page, slots):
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
        if label not in labels:
            continue
        if label in equations or not re.fullmatch(r"[a-zA-Z_0-9.() +*/%|&<>^-]{1,512}", rhs):
            return None
        try:
            equations[label] = _expression(ast.parse(rhs.strip(), mode="eval").body, names, width, ops)
        except (SyntaxError, ValueError, RecursionError):
            return None
    if len(equations) != len(labels) or not 1 <= len(ops) - ops.count("mov") <= MAX_STEPS:
        return None
    return slots, width, ops, [equations[label] for label in labels]


def _form(op, parts):
    if op == "mov":
        return parts[0]
    if op in ("madd", "msub"):
        return _form("+" if op == "madd" else "-", [parts[2], _form("*", parts[:2])])
    if op == "/" and parts[1][0] == "num" and parts[1][1].bit_count() == 1:
        return (">>", parts[0], ("num", parts[1][1].bit_length() - 1))
    if op in ("+", "*", "&", "^", "|"):
        parts = sorted(item for x in parts for item in (x[1:] if x[0] == op else (x,)))
    return (op, *parts)


def _bind(term, inputs):
    if term[0] == "var":
        return ("var", inputs[term[1]])
    if term[0] == "num":
        return term
    return _form(term[0], [_bind(t, inputs) for t in term[1:]])


def _operation(w, width, *, allow_flags=False):
    if (32 << (w >> 31)) != width or (w & 31) not in REGISTERS:
        return None
    d, n, m = w & 31, w >> 5 & 31, w >> 16 & 31
    if w & 0x7F800000 == 0x52800000:
        shift = (w >> 21 & 3) * 16
        if shift < width:
            return "mov", d, (("num", (w >> 5 & 65535) << shift),)
        return None
    if allow_flags and w & 0x1F000000 in (0x11000000, 0x0B000000):
        w &= ~(1 << 29)
    if n not in REGISTERS:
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
    if m not in REGISTERS:
        return None
    if w & 0x3FE0FC00 == 0x0B000000:
        return ("-" if w >> 30 & 1 else "+"), d, (n, m)
    if w & 0x1FE0FC00 == 0x0A000000 and w >> 29 & 3 != 3:
        return ("&", "|", "^")[w >> 29 & 3], d, (n, m)
    if w & 0x7FE0FC00 == 0x1B007C00:
        return "*", d, (n, m)
    a = w >> 10 & 31
    if w & 0x7FE00000 == 0x1B000000 and a in REGISTERS:
        return ("msub" if w & 0x8000 else "madd"), d, (n, m, a)
    if w & 0x7FE0FC00 == 0x1AC00800:
        return "/", d, (n, m)
    return None


def _outputs(values, expressions, coverage):
    matches = [[r for r, (value, used, _) in values.items() if (r < 16 or used) and value == term]
               for term in expressions]
    for regs in product(*matches):
        used = 0
        for reg in regs:
            used |= values[reg][1]
        if len(set(regs)) == len(regs) and used == coverage:
            yield regs[0] if len(regs) == 1 else list(regs)


def _ranges(words, slots, width, ops, equations):
    @lru_cache(maxsize=32)
    def bindings(registers):
        return [(args, [_bind(e, args) for e in equations]) for args in permutations(registers)]

    roots = {_bind(term, range(slots))[0] for term in equations}
    allowed = set(ops)
    if "/" in ops:
        allowed.add(">>")
    if "*" in ops:
        allowed.update(("madd", "msub"))
    decoded = [_operation(w, width, allow_flags=True) for w in words]
    for start, first in enumerate(decoded):
        if first is None or first[0] not in allowed:
            continue
        values, live = {}, set()
        targets = None
        for i, step in enumerate(decoded[start:start + min(MAX_STEPS, len(ops))]):
            if step is None or step[0] not in allowed:
                break
            op, dest, operands = step
            parts, used, cost = [], 1 << i, int(op != "mov")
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
            if len(live) != slots or term[0] not in roots:
                continue
            if targets is None:
                targets = bindings(tuple(sorted(live)))
            for args, outputs in targets:
                if term not in outputs:
                    continue
                for output in _outputs(values, outputs, (1 << (i + 1)) - 1):
                    match = dict(offset=4 * start, bytes=4 * (i + 1), inputs=list(args), output=output)
                    if clobbers := sorted(r for r in values if r >= 19 and values[r][1]):
                        match["clobbers"] = clobbers
                    yield match


def _guard(width, condition, left, right):
    if right[0] == "load":
        condition = REVERSED[condition]
        left, right = right, left
    if left[0] != "load" or right[0] == "load":
        raise ValueError
    return ("cmp", width, condition & ~1, left, right), condition & 1


def _indexed_equations(page, slots):
    results = page.row["results"]
    if not 2 <= len(page.ensures) <= 8 or not set(results) <= WIDTHS.keys():
        return None
    names, views = {}, {}
    slot = 0
    for name, kind in page.parameters:
        if kind.startswith("&[u"):
            views[name] = slot, int(kind[3:-1])
            slot += 2
        elif kind in WIDTHS:
            names[name] = WIDTHS[kind], ("var", slot)
            slot += 1
        else:
            return None

    def value(node):
        if isinstance(node, ast.Name) and node.id in names:
            return names[node.id]
        if isinstance(node, ast.Constant) and type(node.value) is int and 0 <= node.value < 1 << 64:
            return 0, ("num", node.value)
        if isinstance(node, ast.Subscript) and isinstance(node.value, ast.Name) and node.value.id in views:
            base, bits = views[node.value.id]
            width, index = value(node.slice)
            if width == 64:
                return max(32, bits), ("load", bits, ("var", base), index)
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute) and node.func.attr == "len":
            name = node.func.value
            if isinstance(name, ast.Name) and name.id in views and not node.args and not node.keywords:
                return 64, ("var", views[name.id][0] + 1)
        if isinstance(node, ast.BinOp):
            op = BINARY.get(type(node.op))
            a, left = value(node.left)
            b, right = value(node.right)
            if op == "/" and right[0] == "num" and right[1].bit_count() == 1:
                op, right = ">>", ("num", right[1].bit_length() - 1)
            if op in ("+", "-", ">>") and a == 64 and b in (0, 64):
                return 64, (op, left, right)
        raise ValueError

    def comparison(test):
        node = ast.parse(test.strip(), mode="eval").body
        if not isinstance(node, ast.Compare) or len(node.ops) != 1 or type(node.ops[0]) not in CONDITIONS:
            raise ValueError
        a, left = value(node.left)
        b, right = value(node.comparators[0])
        return _guard(max(a, b), CONDITIONS[type(node.ops[0])], left, right)

    labels = ["result"] if len(results) == 1 else ["result.0", "result.1"]
    widths = {label: WIDTHS[kind] for label, kind in zip(labels, results)}
    arms = {label: {} for label in labels}
    try:
        for clause in page.ensures:
            if not re.fullmatch(r"[a-zA-Z_0-9.()\[\] +*/&<>=!-]{1,512}", clause):
                return None
            test, _, body = clause.partition("==>")
            guards = test.split("&&")
            if len(guards) > 2:
                return None
            tests, path = zip(*(comparison(g) for g in guards))
            for equation in body.split("&&"):
                label, _, rhs = equation.partition("==")
                label = label.strip()
                if label not in arms or path in arms[label]:
                    return None
                width, term = value(ast.parse(rhs.strip(), mode="eval").body)
                if width != widths[label]:
                    return None
                arms[label][path] = tests, term
    except (SyntaxError, ValueError, RecursionError):
        return None
    equations = []
    for label, width in widths.items():
        cases = arms[label]
        if not cases:
            return None
        depth = len(next(iter(cases)))
        if len(cases) != 1 << depth or any(len(path) != depth for path in cases):
            return None
        equations.append((width, depth, cases))
    return slots, {base + 1 for base, _ in views.values()}, equations


def _indexed_operation(w):
    width = 32 << (w >> 31)
    d, n, m = w & 31, w >> 5 & 31, w >> 16 & 31
    if n not in REGISTERS:
        return None
    if w & 0x7FE0FC1F == 0x6B00001F and m in REGISTERS:
        return ("cmp", width), FLAGS, (n, m)
    if w & 0x7F80001F == 0x7100001F:
        imm = (w >> 10 & 4095) << (12 * (w >> 22 & 1))
        return ("cmp", width), FLAGS, (n, ("num", imm))
    if d not in REGISTERS:
        return None
    if m in REGISTERS:
        if w & 0x3FE0EC00 == 0x38606800 and (w >> 30 == 0 or w & 0x1000):
            return ("load", 8 << (w >> 30)), d, (n, m)
        condition = w >> 12 & 15
        if w & 0x7FE00800 == 0x1A800000 and condition in REVERSED:
            return ("select", width, condition, w >> 10 & 1), d, (FLAGS, n, m)
    operation = _operation(w, 64)
    if operation is not None and operation[0] in ("+", "-", ">>"):
        op, dest, operands = operation
        return (op,), dest, operands
    return None


def _unify(pattern, term, inputs, choices):
    while isinstance(term, tuple) and term[0] == "choice":
        term = term[2 + choices[term[1]]]
    if not isinstance(pattern, tuple):
        return pattern == term
    if not isinstance(term, tuple) or pattern[0] != term[0] or len(pattern) != len(term):
        return False
    if pattern[0] == "var":
        i = pattern[1]
        if inputs[i] is None:
            inputs[i] = term[1]
        return inputs[i] == term[1]
    return all(_unify(p, t, inputs, choices) for p, t in zip(pattern[1:], term[1:]))


def _matches(equation, value, selections, inputs):
    width, depth, cases = equation
    term, used = value
    tests = [(i, bits, guard) for i, (bits, guard) in selections.items() if used >> i & 1]
    if len(tests) != depth or any(bits != width for _, bits, _ in tests):
        return False
    for path, (guards, result) in cases.items():
        choices = {}
        for (i, _, test), expected, side in zip(tests, guards, path, strict=True):
            if not _unify(expected, test, inputs, choices):
                return False
            choices[i] = side
        if not _unify(result, term, inputs, choices):
            return False
    return True


def _indexed_ranges(words, slots, lengths, equations):
    decoded = [_indexed_operation(word) for word in words]
    limit = MAX_STEPS * max(depth for _, depth, _ in equations)
    count = sum(depth for _, depth, _ in equations)
    for start, first in enumerate(decoded):
        if first is None or first[0][0] in ("cmp", "select"):
            continue
        values, selections = {}, {}
        for i, step in enumerate(decoded[start:start + limit]):
            if step is None:
                break
            op, dest, operands = step
            if op[0] == "select" and FLAGS not in values:
                break
            parts, used = [], 1 << i
            for reg in operands:
                if isinstance(reg, tuple):
                    parts.append(reg)
                else:
                    term, mask = values.get(reg, (("var", reg), 0))
                    parts.append(term)
                    used |= mask
            if op[0] != "select":
                values[dest] = (*op, *parts), used
                continue
            _, width, condition, increment = op
            (_, compared, left, right), yes, no = parts
            try:
                guard, side = _guard(compared, condition, left, right)
            except ValueError:
                break
            if increment:
                no = ("+", no, ("num", 1))
            if side:
                yes, no = no, yes
            values[dest] = ("choice", i, yes, no), used
            selections[i] = width, guard
            outputs = sorted((term[1], r) for r, (term, _) in values.items() if term[0] == "choice")
            for regs in permutations([r for _, r in outputs], len(equations)):
                coverage = 0
                for r in regs:
                    coverage |= values[r][1]
                if coverage != (1 << (i + 1)) - 1:
                    continue
                inputs = [None] * slots
                if not all(_matches(e, values[r], selections, inputs) for e, r in zip(equations, regs)):
                    continue
                assigned = [r for r in inputs if r is not None]
                if len(set(assigned)) != len(assigned):
                    continue
                if any(r is None and j not in lengths for j, r in enumerate(inputs)):
                    continue
                match = dict(offset=4 * start, bytes=4 * (i + 1), inputs=inputs,
                             output=regs[0] if len(regs) == 1 else list(regs))
                if clobbers := sorted(r for r in values if r >= 19):
                    match["clobbers"] = clobbers
                yield match
            if len(selections) == count:
                break


def _tokens(text):
    token = r"""b'(?:\\x[0-9a-fA-F]{2}|\\[0nrt\\'"]|[^'\\])'|\w+(?:\.\d+)?|==>|==|!=|>=|<=|->|&&|\S"""
    return re.findall(token, text) if len(text) <= 2048 else []


def _octet(token):
    if token.startswith("b'"):
        value, = ast.literal_eval(token)
        return value
    value = int(token, 0)
    if not 0 <= value < 256:
        raise ValueError
    return value


def _bytewise(page):
    match _tokens(page.ensures[0]):
        case ["result", "==", name, "(", data, ")"]:
            index = None
        case ["result", "==", name, "(", data, ",", index, ")"] if (index, "usize") in page.parameters:
            pass
        case _:
            return None
    definition, = (d for d in page.row.get("definitions", ()) if d["kind"] == "spec" and d["name"] == name)
    tokens = _tokens(definition["text"])
    if tokens[:1] == ["pub"]:
        tokens = tokens[1:]
    match tokens:
        case ["spec", "fn", func, "(", source, ":", "&", "[", "u8", "]", ")", "->", "bool", "{", *body, "}"] if index is None:
            pos = None
        case ["spec", "fn", func, "(", source, ":", "&", "[", "u8", "]", ",", pos, ":", "usize", ")",
              "->", "bool", "{", *body, "}"] if index is not None and pos != source:
            pass
        case _:
            return None
    if func != name:
        return None
    tests = [[]]
    for token in body:
        if token == "&&":
            tests.append([])
        else:
            tests[-1].append(token)
    if len(tests) not in (2, 4, 8):
        return None
    mask = target = 0
    for i, test in enumerate(tests):
        match test:
            case ["(", array, "[", *at, "]", "&", bits, ")", "==", value] if array == source:
                mask |= _octet(bits) << (8 * i)
                target |= _octet(value) << (8 * i)
            case _:
                return None
        if pos is None:
            offset, = at
            if i == 0:
                index = offset
            if int(offset, 0) != int(index, 0) + i:
                return None
        elif at != [pos, "+", str(i)] and not (i == 0 and at == [pos]):
            return None
    return data, index, 8 * len(tests), mask, target, True


def _packed_terms(page):
    cases = {}
    for clause in page.ensures:
        match _tokens(clause):
            case ["(", data, "[", index, ":", "le", "u16" | "u32" | "u64" as kind, "]", "&", mask, ")",
                  "==" | "!=" as op, literal, "==>", "result", "==", "true" | "false" as answer]:
                equal = answer == ("true" if op == "==" else "false")
                cases[op] = data, index, int(kind[1:]), int(mask, 0), int(literal, 0), equal
            case _:
                return None
    if len(cases) != 2 or cases["=="] != cases["!="]:
        return None
    return cases["=="]


def _packed_equation(page):
    if tuple(page.row["results"]) != ("bool",) or len(page.ensures) not in (1, 2):
        return None
    bytewise = len(page.ensures) == 1
    try:
        terms = _bytewise(page) if bytewise else _packed_terms(page)
        if terms is None:
            return None
        data, index, width, mask, target, equal = terms
        if not 0 < mask < 1 << 64 or not 0 <= target < 1 << width or target & mask != target:
            return None
        view, position = (data, "&[u8]"), (index, "usize")
        bounds = [_tokens(text) for text in page.requires]
        span = _tokens(f"{data}.len()")
        if page.parameters == [view]:
            offset = int(index, 0)
        elif page.parameters in ([view, position], [position, view]):
            offset = None
            bounds.remove([index, "<=", *span])
            span += ["-", index]
        else:
            return None
        limit, = bounds
        if limit[:-2] != span or limit[-2] not in (">=", "=="):
            return None
        if not (offset or 0) + width // 8 <= int(limit[-1], 0) < 1 << 63:
            return None
        return page.parameters.index(view), offset, width, mask, target, equal, bytewise
    except (ValueError, SyntaxError):
        return None


def _packed_compare(words, width, masked, target, equal):
    cset = 0x1A9F17E0 if equal else 0x1A9F07E0
    literal, value, lanes = None, 0, 0
    for i, w in enumerate(words[:-1]):
        step = _indexed_operation(w)
        if step and step[0] == ("cmp", width):
            if literal is None:
                if step[2] != (masked, ("num", target)):
                    return None
            elif value != target or set(step[2]) != {masked, literal}:
                return None
            select = words[i + 1]
            dest = select & 31
            if select & 0x7FFFFFE0 == cset and dest in REGISTERS:
                return i + 2, dest, literal
            return None
        d, lane = w & 31, w >> 21 & 3
        if d not in REGISTERS or d == masked or 32 << (w >> 31) != width or 16 * lane >= width:
            return None
        part = (w >> 5 & 65535) << (16 * lane)
        op = w & 0x7F800000
        if literal is None and op in (0x52800000, 0x12800000):
            literal = d
            value = part if op == 0x52800000 else part ^ ((1 << width) - 1)
        elif op == 0x72800000 and d == literal and not lanes >> lane & 1:
            place = 65535 << (16 * lane)
            if value & place == part:
                return None
            value = value & ~place | part
        else:
            return None
        lanes |= 1 << lane
    return None


def _packed_ranges(words, view, offset, bits, mask, target, equal, bytewise):
    for start, w in enumerate(words[:-3]):
        loaded, base, index = w & 31, w >> 5 & 31, w >> 16 & 31
        if 8 << (w >> 30) != bits or loaded not in REGISTERS or base not in REGISTERS:
            continue
        if offset is None:
            if w & 0x3FE0FC00 != 0x38606800 or index not in REGISTERS or base == index:
                continue
        else:
            index = None
            if w & 0x3FC00000 == 0x39400000:
                if (w >> 10 & 4095) * (bits // 8) != offset:
                    continue
            elif w & 0x3FE00C00 != 0x38400000 or offset >= 256 or w >> 12 & 511 != offset:
                continue
        width = 32 << (words[start + 1] >> 31)
        match _operation(words[start + 1], width):
            case ("&", masked, (src, ("num", constant))) if width >= bits and src == loaded:
                if bytewise:
                    constant &= (1 << bits) - 1
                if constant != mask:
                    continue
            case _:
                continue
        result = _packed_compare(words[start + 2:start + 8], width, masked, target, equal)
        if result:
            size, dest, literal = result
            yield _byte_result(start, 1 + size, view, base, index, dest, loaded, masked, literal)


def _count_predicate(definition):
    tokens = _tokens(definition["text"])
    if tokens[:1] == ["pub"]:
        tokens = tokens[1:]
    match tokens:
        case ["spec", "fn", name, "(", data, ":", "&", "[", "u8", "]", ",", key, ":", "u8", ",",
              size, ":", "usize", ")", "->", "usize", "{", *body, "}"]:
            if name != definition["name"] or len({data, key, size}) != 3:
                return None
        case _:
            return None
    previous = f"{name}({data}, {key}, {size} - 1)"
    item = f"{data}[{size} - 1]"
    for op, reverse in (("==", "=="), (">", "<"), (">=", "<=")):
        for test in (f"{item} {op} {key}", f"{key} {reverse} {item}"):
            step = f"{previous} + if {test} {{ 1 }} else {{ 0 }}"
            if body == _tokens(f"if {size} == 0 {{ 0 }} else {{ {step} }}"):
                return BYTE_COMPARISONS[op]
    return None


def _byte_count(page, parameters, name, data, key, length):
    view = (data, "&[u8]")
    try:
        size = int(length, 0)
        if not 0 < size < 256 or size % 16:
            return None
        if parameters == [view]:
            value = int(key, 0)
            if not 0 <= value < 256:
                return None
        elif parameters in ([view, (key, "u8")], [(key, "u8"), view]):
            value = None
        else:
            return None
    except ValueError:
        return None
    for definition in page.row.get("definitions", ()):
        if definition["kind"] == "spec" and definition["name"] == name:
            if predicate := _count_predicate(definition):
                return size // 16, value, parameters.index(view), predicate
    return None


def _count_equation(page):
    if len(page.ensures) == 1 and tuple(page.row["results"]) == ("usize",):
        match _tokens(page.ensures[0]):
            case ["result", "==", name, "(", data, ",", key, ",", length, ")"]:
                return _byte_count(page, page.parameters, name, data, key, length)
    return None


def _marked_byte(definition):
    tokens = _tokens(definition["text"])
    if tokens[:1] == ["pub"]:
        tokens = tokens[1:]
    match tokens:
        case ["spec", "fn", name, "(", data, ":", "&", "[", "u8", "]", ",", n, ":", "usize", ")",
              "->", "usize", "{", *body, "}"] if name == definition["name"] and data != n:
            previous = f"{name}({data}, {n} - 1)"
        case _:
            return None
    before = _tokens(f"if {n} == 0 {{ 0 }} else {{ {previous} + if {data}[{n} - 1] == ")
    after = _tokens(f"{{ 1 << ({n} - 1) }} else {{ 0 }} }}")
    if body[:len(before)] == before and body[len(before) + 1:] == after:
        value = int(body[len(before)], 0)
        if 0 <= value < 256:
            return value
    return None


def _mask_equation(page):
    parameters = page.parameters
    if len(parameters) != 2 or len(page.ensures) != 1 or tuple(page.row["results"]) != ("usize",):
        return None
    match _tokens(page.ensures[0]):
        case ["result", "==", name, "(", data, ",", length, ")"] if (data, "&[u8]") in parameters:
            view = parameters.index((data, "&[u8]"))
        case _:
            return None
    match sorted(map(_tokens, page.requires), key=len):
        case [[weights, "==", word], [xs, ".", "len", "(", ")", ">=" | "==", limit]]:
            if xs != data or weights == data or parameters[1 - view] != (weights, "usize"):
                return None
        case _:
            return None
    try:
        size = int(length, 0)
        if size not in (16, 64) or not size <= int(limit, 0) < 1 << 63 or int(word, 0) != 0x8040201008040201:
            return None
        definition, = (d for d in page.row.get("definitions", ()) if d["kind"] == "spec" and d["name"] == name)
        value = _marked_byte(definition)
        if value is not None:
            return size // 16, value, view
    except ValueError:
        return None
    return None


def _strided_equation(page):
    if len(page.ensures) != 4 or tuple(page.row["results"]) != ("usize", "usize"):
        return None
    match sorted(map(_tokens, page.ensures)):
        case [["result.0", "==", *rhs], ["result.1", "%", width, "==", "0"],
              ["result.1", "<=", limit, "+", extra], ["result.1", ">=", stop]] if limit == stop:
            parameters = list(page.parameters)
        case _:
            return None
    seed = "0"
    if rhs[1:2] == ["+"]:
        seed, rhs = rhs[0], rhs[2:]
    elif rhs[-2:-1] == ["+"]:
        seed, rhs = rhs[-1], rhs[:-2]
    try:
        initial = int(seed, 0)
        if int(extra, 0) != int(width, 0) - 1 or not 0 <= initial < 1 << 64:
            return None
        slot = parameters.index((stop, "usize"))
        parameters.pop(slot)
    except ValueError:
        return None
    match rhs:
        case [name, "(", data, ",", key, ",", "result.1", ")"]:
            rule = _byte_count(page, parameters, name, data, key, width)
            if rule is not None:
                return rule, initial, slot + int((data, "&[u8]") in parameters[:slot])
    return None


def _byte_load(word, base, groups, live, loaded):
    n, d = word >> 5 & 31, word & 31
    if n not in REGISTERS or base not in (None, n):
        return None
    if word & 0xFFC00000 == 0xAD400000:
        offset = word >> 15 & 127
        dest = d, word >> 10 & 31
    elif word & 0xFFC00000 == 0x3DC00000:
        offset = word >> 10 & 4095
        dest = (d,)
    else:
        return None
    blocks = range(offset, offset + len(dest))
    if blocks.stop > groups or not loaded.isdisjoint(blocks):
        return None
    if len(set(dest)) != len(dest) or any(r not in VECTORS or r in live for r in dest):
        return None
    loaded.update(blocks)
    return dest, blocks


def _byte_literal(value):
    return 0x4F00E400 | (value >> 5) << 16 | (value & 31) << 5


def _byte_result(start, end, view, base, key, dest, *temps):
    inputs = [] if key is None else [key]
    inputs[view:view] = [base, None]
    match = dict(offset=4 * start, bytes=4 * (end + 1), inputs=inputs, output=dest)
    if clobbers := sorted({r for r in (dest, *temps) if r is not None and r >= 19}):
        match["clobbers"] = clobbers
    return match


def _mask_ranges(words, groups, value, view):
    literal = _byte_literal(value)
    transfer = 0x9E660000 if groups == 4 else 0x0E023C00
    expected = tuple(range(groups)) * (8 // groups)
    pairs = 4 if groups == 4 else 3
    limit = 3 * groups + pairs + 3
    for start in range(len(words)):
        live, loaded = {}, set()
        base = weights = None
        for i, w in enumerate(words[start:start + limit]):
            d, n, m = w & 31, w >> 5 & 31, w >> 16 & 31
            if w & 0xFFFFFC00 == transfer:
                if d in REGISTERS and base != weights and live.get(n) == ("packed", expected):
                    yield _byte_result(start, i, view, base, weights, d)
                break
            if d not in VECTORS:
                break
            if load := _byte_load(w, base, groups, live, loaded):
                base = n
                dest, blocks = load
                for reg, block in zip(dest, blocks):
                    live[reg] = ("bytes", (block,))
                continue
            if w & 0xFFFFFFE0 == literal and ("key",) not in live.values():
                result = ("key",)
            elif w & 0xFFFFFC00 == 0x4E080C00 and n in REGISTERS and weights is None:
                weights = n
                result = ("weights",)
            elif w & 0xFFE0FC00 in (BYTE_COMPARISONS["=="], 0x4E201C00):
                compare = w & 0xFFE0FC00 == BYTE_COMPARISONS["=="]
                constant = ("key",) if compare else ("weights",)
                if live.get(n) == constant:
                    n, m = m, n
                source = live.pop(n, None)
                if live.get(m) != constant or not source or source[0] != ("bytes" if compare else "test"):
                    break
                result = ("test" if compare else "packed", source[1])
            elif w & 0xFFE0FC00 == 0x4E20BC00:
                left = live.pop(n, None)
                right = left if n == m else live.pop(m, None)
                if not left or not right or left[0] != "packed" or right[0] != "packed":
                    break
                if len(left[1]) != len(right[1]) or len(left[1]) > 4:
                    break
                result = ("packed", left[1] + right[1])
            else:
                break
            if d in live:
                break
            live[d] = result


def _count_ranges(words, groups, value, view, predicate, *, whole=False):
    literal = None if value is None else _byte_literal(value)
    starts = (0,) if whole else range(len(words) - 5)
    for start in starts:
        live, loaded = {}, set()
        base = key = None
        remaining = groups
        for i, w in enumerate(words[start:start + 3 * groups + 3]):
            d, n, m = w & 31, w >> 5 & 31, w >> 16 & 31
            if w & 0xFFFFFC00 == 0x0E013C00:
                if d not in REGISTERS or remaining or live != {n: "sum"} or base == key:
                    break
                if whole and i + 1 != len(words):
                    break
                yield _byte_result(start, i, view, base, key, d)
                break
            if d not in VECTORS:
                break
            if load := _byte_load(w, base, groups, live, loaded):
                base = n
                dest, _ = load
                live.update(dict.fromkeys(dest, "bytes"))
                continue
            if w & 0xFFFFFFE0 == literal:
                kind = "key"
            elif value is None and w & 0xFFFFFC00 == 0x4E010C00 and n in REGISTERS:
                key, kind = n, "key"
            elif w & 0xFFE0FC00 == predicate:
                if predicate == BYTE_COMPARISONS["=="] and live.get(n) == "key":
                    n, m = m, n
                if live.get(m) != "key" or live.pop(n, None) != "bytes":
                    break
                remaining -= 1
                if not remaining:
                    del live[m]
                kind = "mask"
            elif w & 0xFFE0FC00 == 0x4E208400:
                if live.pop(n, None) != "mask" or live.pop(m, None) != "mask":
                    break
                kind = "mask"
            elif w & 0xFFFFFC00 == 0x6E20B800 and live == {n: "mask"} and not remaining:
                del live[n]
                kind = "count"
            elif w & 0xFFFFFC00 == 0x4E31B800 and live.pop(n, None) == "count":
                kind = "sum"
            else:
                break
            if d in live:
                break
            live[d] = kind


def _strided_ranges(words, rule, initial, slot):
    groups, _, view, _ = rule
    for head, _, first, back in loop_sites._loops(words):
        if head < 2 or first != head + 2 or words[head + 1] & 15 not in (2, 9):
            continue
        cursor, limit = words[head] >> 5 & 31, words[head] >> 16 & 31
        if words[head + 1] & 15 == 9:
            cursor, limit = limit, cursor
        body = words[first + 1:back - 2]
        block = next(_count_ranges(body, *rule, whole=True), None)
        if block is None:
            continue
        inputs, amount = block["inputs"], block["output"]
        pointer = inputs[view]
        address = _operation(words[first], 64)
        if not address or address[:2] != ("+", pointer) or cursor not in address[2]:
            continue
        a, b = address[2]
        inputs[view] = b if a == cursor else a
        inputs.insert(slot, limit)
        updates = [_operation(w, 64) for w in words[back - 2:back]]
        advance = ("+", cursor, (cursor, ("num", groups * 16)))
        if advance not in updates:
            continue
        updates.remove(advance)
        add, = updates
        if not add or add[0] != "+" or set(add[2]) != {add[1], amount}:
            continue
        total = add[1]
        regs = [r for r in inputs if r is not None] + [total, cursor, pointer]
        if pointer != amount:
            regs.append(amount)
        if len(set(regs)) != len(regs) or not set(regs) <= REGISTERS:
            continue
        start = head - 2
        setup = {_operation(w, 64) for w in words[start:head]}
        if setup != {("mov", total, (("num", initial),)), ("mov", cursor, (("num", 0),))}:
            continue
        match = dict(offset=4 * start, bytes=4 * (back + 1 - start), inputs=inputs, output=[total, cursor])
        if clobbers := sorted(r for r in {total, cursor, pointer, amount} if r >= 19):
            match["clobbers"] = clobbers
        yield match


def proposals(program: bytes, page, within: str | None = None) -> list[dict]:
    slots = window.parameters(page)
    if any(kind.startswith("&[") for _, kind in page.parameters):
        rule, ranges = _packed_equation(page), _packed_ranges
        if rule is None:
            rule, ranges = _indexed_equations(page, slots), _indexed_ranges
        if rule is None:
            rule, ranges = _count_equation(page), _count_ranges
        if rule is None:
            rule, ranges = _strided_equation(page), _strided_ranges
        if rule is None:
            rule, ranges = _mask_equation(page), _mask_ranges
    else:
        rule, ranges = _equations(page, slots), _ranges
    if rule is None and page.row["results"] == ["bool"]:
        from author import decision_sites

        rule, ranges = decision_sites.equation(page, slots), decision_sites.ranges
    if rule is None:
        from author import lookup_sites

        return lookup_sites.proposals(program, page, within)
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
        matches = ranges(discover._words(body), *rule)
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
