import argparse
from pathlib import Path
import shutil
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from compute import Compute
from hol import (
    BOOL,
    FALSE,
    INSTR,
    NUM,
    Trace,
    atom,
    bound,
    const,
    declarations,
    dest,
    equation,
    fun,
    lam,
    normalize,
    number,
    split,
    app,
)


def instruction(word):
    d, n, m = word & 31, (word >> 5) & 31, (word >> 16) & 31
    if word & 0xFFE00000 == 0xD2800000:
        return "Movz", (d, (word >> 5) & 65535)
    if word & 0xFFE0FFE0 == 0xAA0003E0:
        return "Mov", (d, m)
    op = {0x8B000000: "Add", 0xCB000000: "Sub", 0x9B007C00: "Mul"}.get(
        word & 0xFFE0FC00
    )
    if op:
        return op, (d, n, m)
    raise ValueError(f"unsupported instruction {word:08x}")


def build(profile, library, image, output, word_law):
    if len(image) % 4 or not image.endswith(bytes.fromhex("c0035fd6")):
        raise ValueError("expected AArch64 instructions ending in RET")
    predicate = (profile / "predicate").read_text("ascii").strip()
    basis = {"T", "!", "==>", "/\\"}
    rules = {
        "set_mov",
        "set_add",
        "set_sub",
        "set_mul",
        "set_literal",
        "prepend",
        "finish",
        "checked_sum",
        "word_function",
        "register_write",
        "register_keep",
        "possible_input",
        "narrow_arg",
        "narrow_const",
    }
    local = (
        {predicate}
        if word_law
        else {predicate, "asked", "wanted", "available", "callable"}
    )
    facts = dict(declarations(profile / "base.holproof", basis))
    facts.update(declarations(library, rules))
    facts.update(declarations(profile / "policy.holproof", local))
    t = Trace(facts)
    machine = Compute(t, profile)

    def rewrite(x):
        op, args = split(x)
        if op[:2] == ("c", "UPDATE") and len(args) == 4:
            before, d, v, k = args
            if k == d:
                return t.spec(t.named("register_write"), before, d, v)
            diff = machine.prove(equation(k, d), FALSE)
            return t.mp(t.spec(t.named("register_keep"), before, d, v, k), diff)
        return None

    def simplify(f):
        return t.eqmp(normalize(t, f.term, rewrite), f)

    result = t.named("finish")
    for offset in reversed(range(0, len(image) - 4, 4)):
        raw = image[offset : offset + 4]
        operator, fields = instruction(int.from_bytes(raw, "little"))
        operands = [number(k) for k in fields]
        op = atom(operator, INSTR, *operands)
        kind = "literal" if operator == "Movz" else operator.lower()
        desc = t.spec(t.named("set_" + kind), *operands)
        decode = machine.decode(raw, op)
        _, d, value = dest(desc.term, "sets", 3)
        suffix, post = dest(result.term, "computes", 2)
        step = t.spec(t.named("prepend"), *map(number, raw), op, d, value, suffix, post)
        result = simplify(
            t.mp(step, decode, desc, machine.test("<", d, number(16)), result)
        )
    body, post = dest(result.term, "computes", 2)
    machine_image = t.define("routine", body).left
    local.add("routine")
    if word_law:
        rule = t.spec(t.named("word_function"), body, post)
        delivered = simplify(t.mp(rule, result))
    else:
        delivered = checked_sum(t, machine, result, body, post, simplify)
    wanted = atom(predicate, BOOL, machine_image)

    def unfold(x):
        if x[0] == "c" and x[1] in local:
            return t.definition(x[1])
        return None

    goal = normalize(t, wanted, unfold)
    verdict = t.eqmp(t.sym(goal), delivered)
    t.write(output, verdict)


def checked_sum(t, machine, result, body, post, simplify):
    last = post[2]
    lhs, rhs = dest(last, "WADD", 2)
    regs = fun(NUM, NUM)
    first = app(bound(0, regs), number(0))
    word = atom("<", BOOL, first, const("WORD", NUM))
    accept = lam(regs, atom("/\\", BOOL, word, atom("<", BOOL, first, number(256))))
    left, right = lam(regs, lhs), lam(regs, rhs)
    shape = simplify(t.spec(t.named("checked_sum"), accept, left, right, body))

    def small(expr):
        if expr == app(bound(0, regs), number(0)):
            arg = t.spec(t.named("narrow_arg"), number(0), number(256))
            return t.mp(arg, machine.test("<=", number(256), number(4294967296)))
        literal = t.spec(t.named("narrow_const"), accept, expr)
        return t.mp(literal, machine.test("<", expr, number(4294967296)))

    inhabited = t.mp(
        t.spec(t.named("possible_input"), number(0), number(256)),
        machine.test("<", number(0), number(256)),
    )
    return t.mp(shape, inhabited, small(lhs), small(rhs), result)


def submit(profile, support, image, output, word_law=False):
    if output.exists():
        raise ValueError(f"{output} already exists")
    output.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=output.parent) as tmp:
        work = Path(tmp) / "upload"
        work.mkdir()
        for i, name in enumerate(("execution", "algebra")):
            shutil.copyfile(support / (name + ".holproof"), work / f"{i:03}.holproof")
        build(profile, work / "001.holproof", image, work / "002.holproof", word_law)
        (work / "body.bin").write_bytes(image)
        work.rename(output)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(
        description="Write a proof using only Python and public proof files"
    )
    parser.add_argument("profile", type=Path)
    parser.add_argument("support", type=Path)
    parser.add_argument(
        "image", type=bytes.fromhex, help="little-endian instruction bytes in hex"
    )
    parser.add_argument("output", type=Path)
    parser.add_argument(
        "--word",
        action="store_true",
        help="prove a word expression over entry registers",
    )
    options = parser.parse_args()
    try:
        submit(
            options.profile,
            options.support,
            options.image,
            options.output,
            options.word,
        )
    except (ValueError, KeyError, OSError) as e:
        sys.exit(str(e))
