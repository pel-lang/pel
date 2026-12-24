import argparse
import hashlib
from itertools import chain, zip_longest
from pathlib import Path
import shutil
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from compute import Compute
from compose import Namespace, image_name
from hol import (
    BOOL,
    BYTES,
    NUM,
    INSTR,
    Trace,
    abstract,
    app,
    atom,
    const,
    declarations,
    dest,
    equation,
    fun,
    lam,
    number,
    split,
    subst,
    var,
)

PRED = fun(BYTES, BOOL)
EXTENT = const("extent", fun(BYTES, NUM))
PLUS = const("+", fun(NUM, NUM, NUM))


def target(paths):
    model = []
    for name in ["base.holproof", "arm.holproof", "machine.holproof"]:
        a, b = [p / name for p in paths]
        if a.read_bytes() != b.read_bytes():
            raise ValueError("different claim targets")
        model.append(a)
    return model


class Branch(Namespace):
    def __init__(self, label, claim, same):
        super().__init__(None, label.encode() + b"_")
        name = (claim / "predicate").read_bytes().strip()
        if same:
            self.predicate = const(name.decode(), PRED)
            return
        self.statement = self.relocate((claim / "policy.holproof").read_bytes(), False)
        if name not in self.symbols:
            raise ValueError("missing component predicate")
        self.predicate = const(self.symbols[name].decode(), PRED)


def collect(*sections):
    out = bytearray(b"pel-hol-4\n")
    offset = 0
    for section in sections:
        lines = bytes(section).splitlines()
        if lines[:2] != [b"pel-hol-4", b"begin"] or lines[-1] != b"end":
            raise ValueError("expected a closed trace")
        labels = {}
        for line in lines[1:-1]:
            if line.startswith((b"seal ", b"SEALED ")):
                op, old, *rest = line.split()
                if op == b"seal":
                    if old in labels:
                        raise ValueError("duplicate seal in trace")
                    offset += 1
                    labels[old] = str(offset).encode()
                line = b" ".join([op, labels[old], *rest])
            out.extend(line + b"\n")
    return out + b"end\n"


def issue(slot, branches, model, routing, out):
    for part in model:
        shutil.copyfile(part, out / part.name)
    zero, other = branches
    t = Trace({})
    rule = atom("routes", PRED, number(slot), zero.predicate, other.predicate)
    t.line("define", "policy", t.term(rule))
    policy = collect(
        routing.read_bytes(),
        zero.statement,
        other.statement,
        t.text().encode(),
    )
    (out / "policy.holproof").write_bytes(policy)
    (out / "predicate").write_text("policy\n", encoding="ascii")


JOIN = const("join", fun(BYTES, BYTES, BYTES))


def attach(branch, parts, shared):
    if not 1 <= len(parts) <= 64:
        raise ValueError("invalid number of component proofs")
    branch.witness = image_name(parts[-1].read_bytes())
    for i, file in enumerate(parts):
        if file.name != f"{i:03}.holproof":
            raise ValueError("missing component proof")
        data = file.read_bytes()
        if hashlib.sha256(data).digest() not in shared:
            yield branch.relocate(data, i == len(parts) - 1)


def components(branches, packages, shared, slots):
    groups = [sorted(p.glob("*.holproof")) for p in packages]
    streams = [attach(b, parts, shared) for b, parts in zip(branches, groups)]
    if sum(map(len, groups)) <= slots:
        yield from chain(*streams)
    else:
        for first, second in zip_longest(*streams):
            if first is None or second is None:
                yield first or second
            else:
                yield collect(first, second)


def image_terms(traces, names):
    needed = set(names)
    library = {}
    while needed:
        found = {}
        for path in reversed(traces):
            for name, value in declarations(path, needed):
                found[name] = value
                pending = [value]
                while pending:
                    expr = pending.pop()
                    if expr[0] == "c" and expr[2] == BYTES and expr[1] != "End":
                        needed.add(expr[1])
                    elif split(expr)[0] == JOIN:
                        pending.extend(dest(expr, "join", 2))
        if not found:
            raise ValueError("missing byte fragment")
        library.update(found)
        needed.difference_update(library)
    return library


def expose(t, name):
    value = t.library[name[1]]
    return t.definition(name[1]) if split(value)[0] == JOIN else t.refl(name)


def flatten(t, term):
    def attach(a, b):
        if split(a)[0] != JOIN:
            return t.refl(app(JOIN, a, b))
        x, xs = dest(a, "join", 2)
        rule = t.spec(t.named("dispatch_join"), x, xs, b)
        right = attach(xs, b)
        shifted = t.trans(rule, t.comb(t.refl(app(JOIN, x)), right))
        return t.trans(shifted, attach(x, right.right))

    if split(term)[0] != JOIN:
        return t.refl(term)
    a, b = dest(term, "join", 2)
    rest = flatten(t, b)
    step = t.comb(t.refl(app(JOIN, a)), rest)
    return t.trans(step, attach(a, rest.right))


def size(t, machine, term, data):
    cursor = 0

    def count(x):
        nonlocal cursor
        if split(x)[0] == JOIN:
            a, b = dest(x, "join", 2)
            start = cursor
            left = count(a)
            right = count(b)
            step = t.spec(t.named("grouped_size"), a, b)
            total = t.comb(t.comb(t.refl(PLUS), left), right)
            return t.trans(
                t.trans(step, total), machine.prove(total.right, number(cursor - start))
            )
        if x[0] == "c" and x[2] == BYTES and x[1] != "End":
            fragment = t.definition(x[1])
        else:
            fragment = t.refl(x)
        rest = fragment.right
        words = []
        while rest != const("End", BYTES):
            args = []
            for _ in range(4):
                if cursor >= len(data):
                    raise ValueError("component length differs from its image")
                value, rest = dest(rest, "Byte", 2)
                if value != number(data[cursor]):
                    raise ValueError("component byte differs from its image")
                cursor += 1
                args.append(value)
            words.append((*args, rest))
        tail = t.named("dispatch_end")
        for i, args in enumerate(reversed(words), 1):
            step = t.spec(t.named("dispatch_word"), *args)
            plus = t.comb(t.comb(t.refl(PLUS), tail), t.refl(number(4)))
            tail = t.trans(
                t.trans(step, plus), machine.prove(plus.right, number(4 * i))
            )
        return t.trans(t.comb(t.refl(EXTENT), fragment), tail)

    length = count(term)
    if cursor != len(data):
        raise ValueError("component length differs from its image")
    return length


def preserve(t, policy, linked):
    slot, claim, other, image = dest(linked.term, "routes", 4)
    if claim != other:
        raise ValueError("contracts differ")
    name = claim[1]
    t.library.update(declarations(policy, {name}))
    rule = t.definition(name)
    body = var("candidate_bytes", BYTES)
    expanded = set()
    while rule.right[:2] == ("l", BYTES):
        expr = subst(rule.right[2], body)
        head, args = split(expr)
        if head[0] != "c":
            break
        if head[1] == "/\\":
            guard, full = dest(expr, "/\\", 2)
            keep, pre, post, arg = dest(full, "complete", 4)
            label, values = "dispatch_callable", (keep, pre, post, guard)
        elif head[1] == "complete":
            keep, pre, post, arg = dest(expr, "complete", 4)
            label, values = "dispatch_complete", (keep, pre, post)
        elif head[1] == "conforms":
            pre, effect, arg = dest(expr, "conforms", 3)
            label, values = "dispatch_effect", (pre, effect)
        else:
            if head[1] in expanded:
                break
            expanded.add(head[1])
            definitions = dict(declarations(policy, {head[1]}))
            if not definitions:
                break
            t.library.update(definitions)
            opened = t.reduce(t.definition(head[1]), *args)
            rhs = lam(BYTES, abstract(opened.right, body))
            f = t.fact(equation(rule.right, rhs), "ABS", t.term(body), opened.index)
            rule = t.trans(rule, f)
            continue
        if arg != body:
            break
        same = t.spec(t.named(label), slot, image, *values, claim)
        return t.mp(same, rule, linked)
    raise ValueError("expected a contract defined by complete or conforms")


def assemble(slot, branches, model, support, packages, out, policy):
    zero, other = branches
    second, first = [(p / "body.bin").read_bytes() for p in packages]
    if (
        not first
        or not second
        or (len(first) | len(second)) % 4
        or len(first) + len(second) + 4 >= 1 << 20
    ):
        raise ValueError("invalid component sizes")

    shared = set()
    traces = []

    def save(data):
        if len(traces) >= 63:
            raise ValueError("no room for a linking proof")
        f = out / f"{len(traces):03}.holproof"
        f.write_bytes(data)
        traces.append(f)

    for role in ("decoding", "bridge"):
        data = (support / (role + ".holproof")).read_bytes()
        shared.add(hashlib.sha256(data).digest())
        save(data)
    if policy:
        save((support / "routing.holproof").read_bytes())
    for proof in components(branches, packages, shared, 64 - len(traces) - 2):
        save(proof)
    right, left = [const(b.symbols[b.witness].decode(), BYTES) for b in branches]
    library = dict(declarations(model[0], {"T", "!", "==>", "/\\"}))
    library.update(image_terms(traces, {left[1], right[1]}))
    if not policy:
        library["policy"] = atom(
            "routes", PRED, number(slot), zero.predicate, other.predicate
        )
    library["zero_implementation"] = app(zero.predicate, right)
    library["other_implementation"] = app(other.predicate, left)
    t = Trace(library)
    first_code = expose(t, left)
    second_code = expose(t, right)
    dispatch = support / "dispatch.holproof"
    save(dispatch.read_bytes())
    library.update(
        declarations(
            dispatch,
            {
                "dispatch_ready",
                "dispatch_word",
                "dispatch_end",
                "dispatch_join",
                "dispatch_callable",
                "dispatch_complete",
                "dispatch_effect",
            },
        )
    )
    library.update(declarations(support / "bridge.holproof", {"grouped_size"}))
    machine = Compute(t, model[0].parent)
    n = len(first)
    gate = (0xB4000000 | (1 + n // 4) << 5 | slot).to_bytes(4, "little")
    width = machine.prove(atom("*", NUM, number(4), number(n // 4)), number(n))
    offset = machine.prove(atom("+", NUM, number(4), number(n)), number(n + 4))
    decode = machine.decode(gate, atom("Cbz", INSTR, number(slot), number(n + 4)))
    bound = size(t, machine, first_code.right, first)
    a = t.eqmp(
        t.comb(t.refl(zero.predicate), second_code), t.named("zero_implementation")
    )
    b = t.eqmp(
        t.comb(t.refl(other.predicate), first_code), t.named("other_implementation")
    )
    step = t.spec(
        t.named("dispatch_ready"),
        *map(number, (slot, n, n // 4, n + 4, *gate)),
        second_code.right,
        first_code.right,
        zero.predicate,
        other.predicate,
    )
    linked = t.mp(step, width, offset, decode, bound, a, b)
    *_, expr = dest(linked.term, "routes", 4)
    order = flatten(t, expr)
    image = t.trans(t.define("linked_code", order.right), t.sym(order))
    if policy:
        final = preserve(t, policy, linked)
        result = t.eqmp(t.comb(t.refl(zero.predicate), t.sym(image)), final)
    else:
        goal = t.comb(t.definition("policy"), t.refl(image.left))
        relocate = t.comb(t.refl(library["policy"]), image)
        result = t.eqmp(t.sym(t.trans(goal, relocate)), linked)
    t.write(out / f"{len(traces):03}.holproof", result)
    (out / "body.bin").write_bytes(gate + first + second)


def main():
    parser = argparse.ArgumentParser(
        description="Select a verified implementation by testing a register for zero"
    )
    mode = parser.add_subparsers(dest="mode", required=True)
    for name in ["claim", "link", "choose"]:
        p = mode.add_parser(name)
        p.add_argument("support", type=Path)
        p.add_argument("register", type=int, choices=range(8))
        if name == "choose":
            p.add_argument("claim", type=Path)
        else:
            p.add_argument("zero", type=Path)
            p.add_argument("other", type=Path)
        if name != "claim":
            p.add_argument("packages", type=Path, nargs=2)
        p.add_argument("output", type=Path)
    args = parser.parse_args()
    if args.output.exists():
        parser.error("choose a new output directory")
    same = args.mode == "choose"
    claims = [args.claim] * 2 if same else [args.zero, args.other]
    with tempfile.TemporaryDirectory(dir=args.output.parent) as tmp:
        dest = Path(tmp) / "stage"
        dest.mkdir()
        model = target(claims)
        branches = [
            Branch(label, claim, same)
            for label, claim in zip(("zero", "other"), claims)
        ]
        if args.mode == "claim":
            issue(
                args.register, branches, model, args.support / "routing.holproof", dest
            )
        else:
            policy = args.claim / "policy.holproof" if same else None
            assemble(
                args.register,
                branches,
                model,
                args.support,
                args.packages,
                dest,
                policy,
            )
        dest.rename(args.output)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, KeyError, IndexError, RecursionError) as e:
        sys.exit(str(e))
