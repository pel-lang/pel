import argparse
from pathlib import Path
import shutil
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from hol import (
    BOOL,
    BYTES,
    NUM,
    TRUE,
    Trace,
    app,
    atom,
    bound,
    equation,
    fun,
    lam,
    number,
)


def bind(types, body):
    for ty in reversed(types):
        body = lam(ty, body)
    return body


def function(value):
    memory = regs = fun(NUM, NUM)
    permission = fun(NUM, BOOL)
    entry = bind((permission, permission, regs, memory), TRUE)
    r, before = bound(3, regs), bound(2, memory)
    answer, after = bound(1, NUM), bound(0, memory)
    expected = value(lambda i: app(r, number(i)))
    post = bind(
        (regs, memory, NUM, memory),
        atom("/\\", BOOL, equation(answer, expected), equation(after, before)),
    )
    return lam(BYTES, atom("complete", BOOL, number(16), entry, post, bound(0, BYTES)))


def issue(target, out, name, value):
    proof = Trace({})
    proof.line("define", name, proof.term(function(value)))
    out.mkdir()
    for layer in ("base", "arm", "machine"):
        file = layer + ".holproof"
        shutil.copyfile(target / file, out / file)
    (out / "predicate").write_text(name + "\n", encoding="ascii")
    (out / "policy.holproof").write_text(
        "\n".join(proof.lines) + "\n", encoding="ascii"
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(
        description="Specify a word product directly in HOL"
    )
    parser.add_argument("target", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    issue(args.target, args.out, "product", lambda r: atom("WMUL", NUM, r(0), r(1)))
