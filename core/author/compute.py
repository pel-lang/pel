from hol import BOOL, INSTR, NUM, TRUE, atom, declarations, dest, equation, number, var

RULES = {
    "arith_suc_0": "",
    "arith_suc_b0": "n",
    "arith_suc_b1": "n",
    "arith_b0_0": "",
    "arith_add_0l": "n",
    "arith_add_0r": "n",
    "arith_add_00": "mn",
    "arith_add_01": "mn",
    "arith_add_10": "mn",
    "arith_add_11": "mn",
    "arith_mult_0l": "n",
    "arith_mult_00": "mn",
    "arith_mult_11": "mn",
    "arith_lt_true": "abd",
    "arith_lt_false": "abd",
    "arith_le_true": "abd",
    "arith_le_false": "abd",
    "arith_eq_lt": "abd",
    "arith_eq_gt": "abd",
    "compute_eq_refl": "n",
    "arith_diff": "abd",
    "arith_div": "abqr",
    "arith_mod": "abqr",
    "cond_true": "ab",
    "cond_false": "ab",
    "compute_and_t": "p",
    "compute_and_f": "p",
    "compute_or_t": "p",
    "compute_or_f": "p",
    "compute_not_t": "",
    "compute_not_f": "",
}
EQUATIONS = {"understood_def": "w", "names18_def": "w", "names18_in_def": ("w", "kind"), "names18_at_def": "wk", "decode_def": "w", "reg_def": "ni", "sext_def": "uhn", "word_def": "abcd"}


def constants(t):
    if t[0] == "c":
        yield t
    elif t[0] == "l":
        yield from constants(t[2])
    elif t[0] == "a":
        yield from constants(t[1])
        yield from constants(t[2])


def generic(trace, label, args):
    f = trace.named(label)
    for name in args:
        (pred,) = dest(f.term, "!", 1)
        f = trace.spec(f, var(name, pred[1]))
    return f


class Compute:
    def __init__(self, trace, root):
        self.t = trace
        trace.library.update(declarations(root / "base.holproof", RULES))
        trace.library.update(declarations(root / "machine.holproof", EQUATIONS))
        self.rules = [
            generic(trace, label, args).index for label, args in RULES.items()
        ]
        codes = [generic(trace, label, args) for label, args in EQUATIONS.items()]
        self.codes = [f.index for f in codes]
        constructors = {
            c
            for f in codes
            for c in constants(f.right)
            if c[1] not in {"understood", "decode", "reg", "sext", "word", "COND"}
            and result(c[2]) not in (BOOL, NUM)
        }
        self.ctors = [trace.term(x) for x in sorted(constructors)]

    def prove(self, expression, value=TRUE):
        return self.t.fact(
            equation(expression, value),
            "COMPUTE",
            self.t.term(expression),
            len(self.rules),
            *self.rules,
            len(self.codes),
            *self.codes,
            len(self.ctors),
            *self.ctors,
        )

    def decode(self, data, instruction):
        word = atom("word", NUM, *map(number, data))
        return self.prove(atom("understood", INSTR, word), instruction)

    def test(self, relation, x, y):
        return self.t.eliminate(self.prove(atom(relation, BOOL, x, y)))


def result(ty):
    while ty[0] == "fun":
        ty = ty[-1]
    return ty
