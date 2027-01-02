import ast
import re
from functools import lru_cache

from author.expression_sites import BINARY, CONDITIONS, REGISTERS, REVERSED, _form, _indexed_operation, _operation, _unify


def _parse(text):
    if len(text) > 4096:
        raise ValueError
    return ast.parse("(" + text.replace("&&", " and ").replace("||", " or ") + ")", mode="eval").body


def _value(node, values, arrays):
    if isinstance(node, ast.Name):
        return values[node.id]
    if isinstance(node, ast.Constant) and type(node.value) is int and 0 <= node.value < 1 << 64:
        return ("num", node.value)
    if isinstance(node, ast.Subscript) and isinstance(node.value, ast.Name):
        slot, size, count = arrays[node.value.id]
        if isinstance(node.slice, ast.Constant) and type(node.slice.value) is int and 0 <= node.slice.value < count:
            return ("read", size, size * node.slice.value, ("var", slot))
    if isinstance(node, ast.BinOp):
        return _form(BINARY[type(node.op)], [_value(child, values, arrays) for child in (node.left, node.right)])
    raise ValueError


def _chain(node, values, arrays, exit=None):
    if isinstance(node, ast.BoolOp):
        for child in node.values[:-1]:
            if isinstance(child, ast.BoolOp):
                raise ValueError
            yield from _chain(child, values, arrays, isinstance(node.op, ast.Or))
        yield from _chain(node.values[-1], values, arrays, exit)
    elif isinstance(node, ast.Compare) and len(node.ops) == 1:
        yield (CONDITIONS[type(node.ops[0])], _value(node.left, values, arrays),
               _value(node.comparators[0], values, arrays)), exit
    else:
        raise ValueError


WORD = 1 << 64


def _union(parts):
    result = []
    for lo, hi in sorted(parts):
        if lo >= hi:
            continue
        if result and lo <= result[-1][1]:
            prev, upper = result.pop()
            result.append((prev, max(upper, hi)))
        else:
            result.append((lo, hi))
    return tuple(result)


def _invert(parts):
    start, gaps = 0, []
    for lo, hi in parts:
        if start < lo:
            gaps.append((start, lo))
        start = hi
    if start < WORD:
        gaps.append((start, WORD))
    return tuple(gaps)


def _taken(cond, n, base=0):
    if cond & 1:
        return _invert(_taken(cond ^ 1, n, base))
    lo, hi = {0: (n, n + 1), 2: (n, WORD), 8: (n + 1, WORD)}[cond]
    start = (base + lo) % WORD
    end = start + (hi - lo)
    return _union(((start, min(end, WORD)), (0, end - WORD)))


def _domain(node, values):
    if isinstance(node, ast.BoolOp):
        children = (_domain(child, values) for child in node.values)
        if isinstance(node.op, ast.And):
            return _invert(_union(item for part in children for item in _invert(part)))
        return _union(item for part in children for item in part)
    (cond, left, right), _ = next(_chain(node, values, {}))
    if left[0] == "num":
        cond, left, right = REVERSED[cond], right, left
    if left != ("var", 0) or right[0] != "num":
        raise ValueError
    return _taken(cond, right[1])


def _domain_for(root, slots, values):
    if slots != 1 or sum(isinstance(n, ast.Compare) for n in ast.walk(root)) > 32:
        return None
    try:
        return _domain(root, values)
    except (KeyError, RecursionError, ValueError):
        return None


def equation(page, slots):
    if page.row["results"] != ["bool"] or slots != len(page.parameters):
        return None
    arrays, values = {}, {}
    for i, (name, kind) in enumerate(page.parameters):
        if match := re.fullmatch(r"&\[u(8|16|32|64); ([0-9]+)\]", kind):
            arrays[name] = i, int(match[1]) // 8, int(match[2])
        elif kind in ("usize", "u64"):
            values[name] = ("var", i)
        else:
            return None
    try:
        clause, = page.ensures
        if not (match := re.fullmatch(r"result\s*==\s*(.*)", clause, re.S)):
            return None
        root = _parse(match[1])
        if isinstance(root, ast.Call) and isinstance(root.func, ast.Name) and not root.keywords:
            body = page.known[root.func.id]["text"]
            match = re.fullmatch(r"\s*spec\s+fn\s+\w+\s*\(([^()]*)\)\s*->\s*bool\s*\{([^{}]+)\}\s*", body)
            if not match:
                return None
            names = [token.split(":")[0].strip() for token in match[1].split(",") if token.strip()]
            values = dict(zip(names, [_value(arg, values, arrays) for arg in root.args], strict=True))
            root, arrays = _parse(match[2]), {}
    except (KeyError, RecursionError, SyntaxError, ValueError):
        return None
    domain = _domain_for(root, slots, values)
    try:
        tests = tuple(_chain(root, values, arrays))
    except (KeyError, RecursionError, ValueError):
        tests = ()
    if 1 <= len(tests) <= 32 or domain:
        return slots, tests, domain


def _branch(i, word):
    if word & 0xFF000010 == 0x54000000 or word & 0x7E000000 == 0x34000000:
        return i + ((word >> 5 & 0x7FFFF) ^ 0x40000) - 0x40000


@lru_cache(maxsize=2048)
def _decode(w):
    d, n, m = w & 31, w >> 5 & 31, w >> 16 & 31
    if w & 0x3FC00000 == 0x39400000:
        size = 1 << (w >> 30)
        return ("load", size, size * (w >> 10 & 4095)), (d,), (n,)
    if w & 0xFFC00000 == 0xA9400000:
        return ("load", 8, 8 * (((w >> 15 & 127) ^ 64) - 64)), (d, w >> 10 & 31), (n,)
    if w & 0x7FFF0FE0 == 0x1A9F07E0:
        return ("test", (w >> 12 & 15) ^ 1), (d,), ()
    if w & 0xFFE0FFE0 == 0xAA0003E0:
        return ("mov",), (d,), (m,)
    if w & 0xFFE0FC00 == 0x9BC07C00:
        return ("upper",), (d,), (n, m)
    indexed = _indexed_operation(w)
    if indexed and indexed[0][0] == "cmp":
        return ("cmp",), (), indexed[2]
    if op := _operation(w, 64):
        name, to, args = op
        return (name,), (to,), args


def _trace(words, start, end, guards):
    regs, flags, live, clobbers, tests = {}, None, set(), set(), []
    costs = {}

    def read(key):
        if isinstance(key, tuple):
            return key
        if key not in regs:
            live.add(key)
            return ("var", key)
        return regs[key]

    for i in range(start, end):
        word = words[i]
        if (target := _branch(i, word)) is not None:
            if i not in guards:
                if start <= target < end:
                    return None
                continue
            if word & 0xFF000010 == 0x54000000:
                if flags is None:
                    return None
                test = (word & 15, *flags)
            else:
                arg = read(word & 31)
                take = word >> 24 & 1
                if arg[0] == "test":
                    test = (arg[1] ^ (take ^ 1), *arg[2:])
                else:
                    test = (take, arg, ("num", 0))
            tests.append((test, target))
            continue
        decoded = _decode(word)
        if not decoded:
            return None
        (name, *params), written, args = decoded
        cost = 1 + sum(costs.get(key, 1) for key in args)
        if cost > 96 or not set(written) <= REGISTERS:
            return None
        args = tuple(map(read, args))
        if name == "cmp":
            flags = args
            costs["flags"] = cost
            continue
        clobbers.update(d for d in written if d >= 19)
        if name == "load":
            size, offset = params
            for j, d in enumerate(written):
                regs[d] = ("read", size, offset + size * j, args[0])
        elif name == "test":
            if flags is None:
                return None
            cost = costs["flags"] + 1
            regs[written[0]] = ("test", params[0], *flags)
        else:
            regs[written[0]] = _form(name, args)
        for d in written:
            costs[d] = cost
    return tests, live, sorted(clobbers)


def _match(plan, tests, live, yes, slots):
    if len(live) != slots or not live <= REGISTERS:
        return None
    inputs = [None] * slots
    for (expected, stop), ((cond, a, b), to) in zip(plan, tests, strict=True):
        value = to == yes
        if stop is not None and stop != value:
            return None
        if not value:
            cond ^= 1
        if cond not in REVERSED:
            return None
        for term in ((cond, a, b), (REVERSED[cond], b, a)):
            trial = inputs.copy()
            if _unify(expected, term, trial, {}):
                inputs = trial
                break
        else:
            return None
    if set(inputs) == live:
        return inputs


@lru_cache(maxsize=512)
def _preimage(op, operand, domain):
    def apply(x):
        if op == "&":
            return x & operand
        if op == "|":
            return x | operand
        if op == "^":
            return x ^ operand
        if op == ">>":
            return x >> operand
        if op == "<<":
            return (x << operand) % WORD
        raise ValueError

    parts = []
    pending = [(0, WORD)]
    for _ in range(2048):
        if not pending:
            return _union(parts)
        start, stop = pending.pop()
        first, last = apply(start), apply(stop - 1)
        low, high = first & last, first | last
        if any(lo <= low and high < hi for lo, hi in domain):
            parts.append((start, stop))
        elif any(lo <= high and low < hi for lo, hi in domain):
            mid = (start + stop) // 2
            pending.extend(((mid, stop), (start, mid)))
    return None


def _threshold(words, at):
    if at + 1 >= len(words):
        return None
    transform = _operation(words[at], 64)
    scratch = None
    if transform is not None:
        op, scratch, args = transform
        if (op not in ("+", "-", "&", "|", "^", "<<", ">>")
                or not isinstance(args[1], tuple) or at + 2 >= len(words)):
            return None
        source, (_, operand) = args
        at += 1
    word = words[at]
    if word & 0xFF80001F != 0xF100001F:
        return None
    reg = word >> 5 & 31
    if reg not in REGISTERS or scratch is not None and reg != scratch:
        return None
    delta = (word >> 10 & 4095) << (12 * (word >> 22 & 1))
    branch = words[at + 1]
    cond = branch & 15
    if branch & 0xFF000010 != 0x54000000 or cond not in REVERSED:
        return None
    taken = _taken(cond, delta)
    if transform is not None:
        if op in ("+", "-"):
            taken = _taken(cond, delta, operand if op == "-" else -operand)
        else:
            taken = _preimage(op, operand, taken)
            if taken is None:
                return None
    return reg if scratch is None else source, scratch, at + 2, _branch(at + 1, branch), taken


def _site(start, end, inputs, no, yes, clobbers):
    site = dict(offset=4 * start, bytes=4 * (end - start), inputs=inputs,
                output={"false": 4 * no, "true": 4 * yes})
    if clobbers:
        site["clobbers"] = clobbers
    return site


def _thresholds(words, domain):
    other = _invert(domain)
    if not domain or not other:
        return
    for start, word in enumerate(words):
        if word & 0x9F800000 not in (0x91000000, 0x92000000, 0x93000000):
            continue
        first = _threshold(words, start)
        if first is None:
            continue
        arg, _, near, far, _ = first
        for stop in (near, far):
            if not start < stop < len(words):
                continue
            at, path = start, first
            found, clobbers = (), set()
            for _ in range(32):
                if not path:
                    break
                reg, scratch, end, target, taken = path
                if reg != arg or end > start + 128 or not 0 <= target < len(words) or target == end:
                    break
                if target == stop:
                    next_pc, group = end, taken
                elif end == stop:
                    next_pc, group = target, _invert(taken)
                else:
                    break
                if scratch is not None and scratch >= 19:
                    clobbers.add(scratch)
                found = _union(found + group)
                if found in (domain, other) and start < next_pc < len(words):
                    no, yes = (next_pc, stop) if found == domain else (stop, next_pc)
                    yield _site(start, end, [arg], no, yes, sorted(clobbers))
                    break
                if next_pc <= at or next_pc >= start + 128 or scratch == arg:
                    break
                at = next_pc
                path = _threshold(words, at)


def _linear(words, slots, tests):
    for last, word in enumerate(words):
        far = _branch(last, word)
        end = last + 1
        if far is None or not end < far < len(words):
            continue
        guards = set()
        for start in range(last, max(-1, end - 129), -1):
            dest = _branch(start, words[start])
            if dest in (end, far):
                guards.add(start)
                if len(guards) > len(tests):
                    break
            elif dest is None and not _decode(words[start]):
                break
            if len(guards) != len(tests):
                continue
            path = _trace(words, start, end, guards)
            if path is None:
                continue
            observed, live, clobbers = path
            for no, yes in ((end, far), (far, end)):
                if inputs := _match(tests, observed, live, yes, slots):
                    yield _site(start, end, inputs, no, yes, clobbers)
                    break
            else:
                continue
            break


def ranges(words, slots, tests, domain):
    seen = set()
    if domain:
        for site in _thresholds(words, domain):
            key = site["offset"], site["bytes"]
            if key not in seen:
                seen.add(key)
                yield site
    if tests:
        for site in _linear(words, slots, tests):
            if (site["offset"], site["bytes"]) not in seen:
                yield site
