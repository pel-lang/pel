import re, sys

SRC = open("prover/theories/machine.thy").read()
BODY = SRC[SRC.index("define decode w =") + len("define decode w =") : SRC.index("define word a")]
TESTS = [re.match(r"if (.*?) then (.*) else$", line.strip()) for line in BODY.strip().split("\n") if line.strip().startswith("if")]
TESTS = [(m.group(1), m.group(2)) for m in TESTS]


def tokens(s):
    return re.findall(r"\(|\)|[^\s()]+", s)


def parse(ts, i=0):
    out = []
    while i < len(ts):
        t = ts[i]
        if t == "(":
            sub, i = parse(ts, i + 1)
            out.append(sub)
        elif t == ")":
            return out, i + 1
        else:
            out.append(t)
            i += 1
    return out, i


def tree(s):
    return parse(tokens(s))[0]


def show(t):
    if isinstance(t, str):
        return t
    return "(" + " ".join(show(x) for x in t) + ")"


def flat(t):
    return " ".join(x if isinstance(x, str) else show(x) for x in t)


class Lin:
    def __init__(self, c=0, terms=None):
        self.c, self.terms = c, dict(terms or {})

    def text(self):
        parts = [f"{k} * {v}" if k != 1 else v for v, k in self.terms.items() if k]
        if self.c or not parts:
            parts.insert(0, str(self.c))
        return " + ".join(parts)

    def div(self, k, bits):
        q, r = Lin(self.c // k), Lin(self.c % k)
        top = self.c % k
        for v, a in self.terms.items():
            if a % k == 0:
                q.terms[v] = a // k
            else:
                r.terms[v] = a
                top += a * (2 ** bits[v] - 1)
        if top >= k:
            return None
        return q, r

    def range(self, top):
        return self.c, self.c + sum(a * top[v] for v, a in self.terms.items())


class Kind:
    def __init__(self, name, args, conds, lin, bits, prelude="", hyps="", final=None, head=None, find=None, label=None):
        self.name, self.args, self.conds = name, args, conds
        self.head = head or f"{name} {' '.join(args)}".strip()
        self.find = find or rf"\b{name}\b"
        self.label = label or name.lower()
        self.lin, self.bits, self.prelude, self.hyps = lin, bits, prelude, hyps
        self.final = hyps if final is None else final
        self.wtac = ""
        self.wvar = f"h{len(conds) + 1}"

    def tops(self):
        return {v: 30 if f"{v} < 31" in self.conds else 2 ** b - 1 for v, b in self.bits.items()}


def value(op, inner, k, w, bits, out, seen):
    if inner == "w":
        val, key = w, "w"
    elif isinstance(inner, list) and len(inner) == 3 and inner[0] in ("DIV", "MOD"):
        val = value(inner[0], inner[1], int(inner[2]), w, bits, out, seen)
        if val is None:
            return None
        key = val.text()
    else:
        return None
    got = val.div(k, bits)
    if got is None:
        return None
    q, r = got
    if (key, k) not in seen:
        name = f"v{len(seen)}"
        seen[(key, k)] = name
        out.append(
            f'  have {name} "DIV ({key}) {k} = {q.text()} /\\ MOD ({key}) {k} = {r.text()}"\n'
            f"    {{ apply div_is {{ arith }} {{ arith }} }}\n"
        )
    return q if op == "DIV" else r


def facts(term, w, bits, out, seen):
    if isinstance(term, str):
        return
    for i, x in enumerate(term):
        if x in ("DIV", "MOD") and i + 2 < len(term) and isinstance(term[i + 2], str) and term[i + 2].isdigit():
            value(x, term[i + 1], int(term[i + 2]), w, bits, out, seen)
        facts(x, w, bits, out, seen)


def lemma(kind):
    head = kind.head
    goal_index = next(i for i, (c, o) in enumerate(TESTS) if re.search(kind.find, o))
    cond, outp = TESTS[goal_index]
    lead = f"!{' '.join(kind.args)}.\n  " if kind.args else ""
    pre = f"{' /\\ '.join(kind.conds)} ==>\n  " if kind.conds else ""
    text = f"theorem trip_{kind.label}: {lead}{pre}decode (encode ({head})) = {head}\nproof\n  intro\n"
    text += f'  obtain "?w. w = encode ({head})" {{ exists "encode ({head})"; simp }}\n'
    text += kind.prelude
    text += f'  have wd "w = encode ({head})" {{ assumption }}\n'
    text += f'  have we "w = {kind.lin.text()}" {{ rewrite [wd, encode_def{kind.hyps}]; {kind.wtac}arith }}\n'
    text += f'  have back "encode ({head}) = w" {{ rewrite [wd] }}\n  rewrite [back]\n  clear wd {kind.wvar}\n'
    out, seen = [], {}
    names = []
    tops = kind.tops()
    for i, (c, o) in enumerate(TESTS[:goal_index]):
        atoms = [a.strip() for a in c.split("/\\")]
        how = None
        for a in (a for a in atoms if not a.startswith("~")):
            lhs, rhs = [x.strip() for x in a.rsplit("=", 1)]
            want = int(rhs)
            t = tree(lhs)
            if t == ["w"]:
                lo, hi = kind.lin.range(tops)
                if not lo <= want <= hi:
                    how = ("arith", "")
                    break
                continue
            if len(t) == 3 and t[0] in ("DIV", "MOD"):
                val = value(t[0], t[1], int(t[2]), kind.lin, kind.bits, out, seen)
                if val is not None:
                    lo, hi = val.range(tops)
                    if not lo <= want <= hi:
                        how = ("simp", "" if lo == hi else "; arith")
                        break
                    if len(val.terms) == 1 and (want - lo) % next(iter(val.terms.values())):
                        how = ("simp", "; arith")
                        break
                if t[0] == "DIV" and t[1] == "w":
                    k = int(t[2])
                    lo, hi = kind.lin.range(tops)
                    if want * k > hi or (want + 1) * k <= lo:
                        how = ("arith", f'have pk "0 < {k}" {{ simp }}; note dk div_mod "w" "{k}"; ')
                        break
        if how is None:
            raise SystemExit(f"{kind.name}: cannot refute test {i}: {c}")
        n = f"n{i}"
        if how[0] == "simp":
            text_n = f'  have {n} "{c} <=> F" {{ simp [VFACTS]{how[1]} }}\n'
        else:
            text_n = f'  have {n} "{c} <=> F" {{ split {{ intro; {how[1]}arith }} {{ intro; absurd }} }}\n'
        names.append((n, text_n))
    facts(tree(cond + " " + outp), kind.lin, kind.bits, out, seen)
    vlist = ", ".join(f"v{i}" for i in range(len(seen)))
    late = "".join(t.replace("VFACTS", vlist) for _, t in names if "VFACTS" in t)
    text += "".join(out) + "".join(t for _, t in names if "VFACTS" not in t)
    names = [n for n, _ in names]
    regs = [v for v in kind.args if f"{v} < 31" in kind.conds]
    for v in regs:
        text += f'  have r{v} "{v} = 31 <=> F" {{ split {{ intro; arith }} {{ intro; absurd }} }}\n'
    rules = [f"v{i}" for i in range(len(seen))] + [f"r{v}" for v in regs]
    if cond.startswith("w ="):
        text += f'  have own "{cond} <=> T" {{ simp [we] }}\n'
        text += "  clear we back\n" + late
    else:
        text += "  clear we back\n" + late
        text += f'  have own "{cond} <=> T" {{ simp [{", ".join(rules)}] }}\n'
    text += "  rewrite [decode_def]\n"
    if names:
        text += f"  rewrite [{', '.join(names)}]\n"
    text += "  rewrite [own]\n  rewrite [cond_false, cond_true]\n"
    text += f"  simp [reg_def, {', '.join(rules)}{kind.final}]\nqed\n"
    return text


HEAD = """theorem div_is: !w k q r. w = q * k + r /\\ r < k ==> DIV w k = q /\\ MOD w k = r
proof
  intro; split
  { apply arith_div "w" "k" "q" "r" >> assumption | simp }
  { apply arith_mod "w" "k" "q" "r" >> assumption | simp }
qed

"""

TAIL = """theorem understood_is: !w x. (names18 w <=> F) ==> decode w = x ==> understood w = x
proof intro; unfold [understood_def]; rewrite [h1, cond_false]; assumption qed

theorem understood_none: !w. decode w = Undefined ==> understood w = Undefined
proof intro; unfold [understood_def]; by_cases "names18 w" >> simp [h1, h2] qed

theorem dec_by: !w x. w = encode x ==> (names18 (encode x) <=> F) ==> decode (encode x) = x ==> understood w = x
proof intro; rewrite [h1]; apply understood_is >> assumption qed
"""

B = lambda **k: k
KINDS = [
    Kind("Mov", ["d", "n"], ["d < 31", "n < 31"], Lin(2852127712, {"d": 1, "n": 65536}), B(d=5, n=5)),
    Kind("Addi", ["d", "n", "i"], ["d < 31", "n < 31", "i < 4096"], Lin(2432696320, {"d": 1, "n": 32, "i": 1024}), B(d=5, n=5, i=12)),
    Kind("Strx", ["t", "i"], ["t < 31", "i = 8 * DIV i 8", "DIV i 8 < 4096"], Lin(4177527776, {"t": 1, "k": 1024}), B(t=5, k=12),
         prelude='  obtain "?k. k = DIV i 8" { exists "DIV i 8"; simp }\n  have kd "i = 8 * k" { arith }\n  have kb "k < 4096" { arith }\n  clear h2 h5\n',
         hyps=", kd"),
]

def plain(name, base, fields, guard=(), label=None, head=None, find=None, wtac=""):
    terms, bits, conds, args = {}, {}, [], []
    for v, coef, width in fields:
        terms[v], bits[v] = coef, width
        args.append(v)
        conds.append(f"{v} < 31" if v in guard else f"{v} < {2 ** width}")
    k = Kind(name, args, conds, Lin(base, terms), bits, head=head, find=find, label=label)
    k.wtac = wtac
    return k


R3 = lambda: [("d", 1, 5), ("n", 32, 5), ("m", 65536, 5)]
VL = {1: 1012951040, 4: 3160434688, 8: 4234176512, 16: 1021339648}
KINDS += [
    plain("Movz", 3531603968, [("d", 1, 5), ("n", 32, 16)], "d"),
    plain("Add", 2332033024, R3(), "dnm"),
    plain("Sub", 3405774848, R3(), "dnm"),
    plain("Udiv", 2596276224, R3(), "dnm"),
    plain("Andx", 2315255808, R3(), "dnm"),
    plain("Orr", 2852126720, R3(), "dnm"),
    plain("Eor", 3388997632, R3(), "dnm"),
    plain("Mul", 2600500224, R3(), "dnm"),
    plain("Lsr8", 3544775680, [("d", 1, 5), ("n", 32, 5)], "dn"),
    plain("Cmp", 3942645791, [("n", 32, 5), ("m", 65536, 5)], "nm"),
    plain("CsetEq", 2594117600, [("d", 1, 5)], "d"),
    plain("CsetLo", 2594121696, [("d", 1, 5)], "d"),
    plain("Ldrb", 945842176, [("t", 1, 5), ("n", 32, 5), ("m", 65536, 5)], "tnm"),
    plain("Strb", 941647872, [("t", 1, 5), ("n", 32, 5), ("m", 65536, 5)], "tnm"),
    plain("Ldrq", 4167071744, [("t", 1, 5), ("n", 32, 5), ("m", 65536, 5)], "tnm"),
    plain("Strq", 4162877440, [("t", 1, 5), ("n", 32, 5), ("m", 65536, 5)], "tnm"),
    plain("Subi", 3506438144, [("d", 1, 5), ("n", 32, 5), ("i", 1024, 12)], "dn"),
    plain("Subsp", 3506439167, [("i", 1024, 12)]),
    plain("Addsp", 2432697343, [("i", 1024, 12)]),
    plain("Spadd", 2432697312, [("d", 1, 5), ("i", 1024, 12)], "d"),
    plain("Blr", 3594452992, [("n", 32, 5)], "n"),
    plain("Ret", 3596551104, []),
    plain("Vceq", 1847626752, R3(), head="Vector (Vceq d n m)", label="vceq", wtac="simp [vencode_def]; "),
    plain("Vmin", 1847618560, R3(), head="Vector (Vmin d n m)", label="vmin", wtac="simp [vencode_def]; "),
    plain("Vminv", 1848748032, [("d", 1, 5), ("n", 32, 5)], head="Vector (Vminv d n)", label="vminv", wtac="simp [vencode_def]; "),
    plain("Vmov", 234961920, [("d", 1, 5), ("n", 32, 5)], "d", head="Vector (Vmov d n)", label="vmov", wtac="simp [vencode_def]; "),
    plain("Vfadd", 509618176, R3(), head="Vector (Vfadd d n m)", label="vfadd", wtac="simp [vencode_def]; "),
    plain("Vfmul", 509609984, R3(), head="Vector (Vfmul d n m)", label="vfmul", wtac="simp [vencode_def]; "),
    plain("Vfmovd", 2657550336, [("d", 1, 5), ("n", 32, 5)], "n", head="Vector (Vfmovd d n)", label="vfmovd", wtac="simp [vencode_def]; "),
    plain("Vfmovx", 2657484800, [("d", 1, 5), ("n", 32, 5)], "d", head="Vector (Vfmovx d n)", label="vfmovx", wtac="simp [vencode_def]; "),
    plain("Vadd4", 1319142400, R3(), head="Vector (Vadd4 d n m)", label="vadd4", wtac="simp [vencode_def]; "),
    plain("Veor", 1847598080, R3(), head="Vector (Veor d n m)", label="veor", wtac="simp [vencode_def]; "),
    plain("Vshl4", 1327518720, [("d", 1, 5), ("n", 32, 5), ("k", 65536, 5)], head="Vector (Vshl4 d n k)", label="vshl4", wtac="simp [vencode_def]; "),
    plain("Vsri4", 1864385536, [("d", 1, 5), ("n", 32, 5), ("k", 65536, 5)], head="Vector (Vsri4 d n k)", label="vsri4", wtac="simp [vencode_def]; "),
    plain("Vext", 1845493760, [("d", 1, 5), ("n", 32, 5), ("m", 65536, 5), ("k", 2048, 4)], head="Vector (Vext d n m k)", label="vext", wtac="simp [vencode_def]; "),
    plain("Vinsh", 1310202880, [("d", 1, 5), ("n", 32, 5)], "n", head="Vector (Vinsh d n)", label="vinsh", wtac="simp [vencode_def]; "),
    plain("Vmovh", 1310211072, [("d", 1, 5), ("n", 32, 5)], "d", head="Vector (Vmovh d n)", label="vmovh", wtac="simp [vencode_def]; "),
    plain("Vand", 1310727168, R3(), head="Vector (Vand d n m)", label="vand", wtac="simp [vencode_def]; "),
    plain("Vhi", 1847604224, R3(), head="Vector (Vhi d n m)", label="vhi", wtac="simp [vencode_def]; "),
    plain("Vshrn", 252478464, [("d", 1, 5), ("n", 32, 5)], head="Vector (Vshrn d n)", label="vshrn", wtac="simp [vencode_def]; "),
] + [
    plain("Vldr", VL[w], [("t", 1, 5), ("n", 32, 5), ("m", 65536, 5)], "nm", head=f"Vector (Vldr {w} t n m)",
          find=rf"Vldr {w} ", label=f"vldr{w}", wtac="simp [vencode_def]; ")
    for w in (1, 4, 8, 16)
]
LD = Kind("Ldrx", ["t", "i"], ["t < 31", "i = 8 * DIV i 8", "DIV i 8 < 4096"], Lin(4181722080, {"t": 1, "k": 1024}), {"t": 5, "k": 12},
          prelude='  obtain "?k. k = DIV i 8" { exists "DIV i 8"; simp }\n  have kd "i = 8 * k" { arith }\n  have kb "k < 4096" { arith }\n  clear h2 h5\n',
          hyps=", kd")
KINDS.append(LD)


def offset(name, base, width, half, high, field, shift=None):
    size = 2 ** width
    pick = f"MOD (DIV off 4) {size}"
    arg = ["d", "off"] if field else ["off"]
    conds = (["d < 31"] if field else []) + [f"sext {half} {high} ({pick}) = off"]
    h = len(conds) + 2
    prelude = (
        f'  obtain "?j. j = {pick}" {{ exists "{pick}"; simp }}\n'
        f'  have jd "{pick} = j" {{ rewrite [h{h}] }}\n'
        f'  have p "0 < {size}" {{ simp }}\n'
        f'  note m div_mod "DIV off 4" "{size}"\n'
        f'  have jb "j < {size}" {{ rewrite [h{h}]; arith }}\n'
        f'  have js "sext {half} {high} j = off" {{ rewrite [h{h}]; assumption }}\n'
        f"  clear h{h} m p h{len(conds)}\n"
    )
    terms = {"j": shift or (32 if field else 1)}
    bits = {"j": width}
    if field:
        terms["d"], bits["d"] = 1, 5
    return Kind(name, arg, conds, Lin(base, terms), bits, prelude, ", jd", ", js")


KINDS += [
    offset("Adr", 268435456, 19, 262144, 18446744073707454464, True),
    offset("Cbz", 3019898880, 19, 262144, 18446744073707454464, True),
    offset("Branch", 335544320, 26, 33554432, 18446744073441116160, False),
    offset("Bne", 1409286145, 19, 262144, 18446744073707454464, False, 32),
    offset("Blo", 1409286147, 19, 262144, 18446744073707454464, False, 32),
    offset("Bhs", 1409286146, 19, 262144, 18446744073707454464, False, 32),
]

def maps():
    offset = next(i for i, (c, _) in enumerate(TESTS) if c.startswith("w = 3596551104"))
    more = open("prover/theories/maps/decode.thy").read().splitlines()
    before = TESTS[:]
    try:
        TESTS[offset + 1:offset + 1] = [re.fullmatch("  if (.*?) then (.*) else", line).groups() for line in more]
        kinds = [
            plain("Vimm8", 0x4F00E400, [("d", 1, 5), ("n", 32, 5), ("m", 65536, 3)]),
            plain("Vadd8", 0x4E208400, R3()),
            plain("Vge8", 0x6E203C00, R3()),
            plain("Vstore", 0xFC206800, R3(), "nm", head="Vstore 8 d n m", find=r"Vstore 8 ", label="vstore8", wtac="simp; "),
            plain("Vstore", 0x3CA06800, R3(), "nm", head="Vstore 16 d n m", find=r"Vstore 16 ", label="vstore16", wtac="simp; "),
            plain("Vdup8", 0x4E010C00, [("d", 1, 5), ("n", 32, 5)], "n"),
        ]
        return "\n".join(lemma(k) for k in kinds)
    finally:
        TESTS[:] = before


if __name__ == "__main__":
    if sys.argv[1:] == ["--maps"]:
        print(maps(), end="")
        sys.exit(0)
    pick = sys.argv[1:] or [k.name for k in KINDS]
    print(HEAD + "".join(lemma(k) + "\n" for k in KINDS if k.name in pick or k.label in pick) + (TAIL if not sys.argv[1:] else ""), end="")
