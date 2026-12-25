import heapq
import struct
import sys

LISTED = frozenset(
    """adc adcs add adds adr and bfi bic bsl ccmn ccmp clz cmeq cmhi cmhs cmn cmp csel
    csinc csinv csneg dup eon eor extr ins ldp ldr ldrb ldrh lsl lsr madd mla mls
    mov movk msub mul orn orr rbit rev rev16 rev32 ror saddlv sbc sbcs shl shrn stp
    str strb strh sub subs tst uaddlv ubfm ubfx umax umaxv umin uminv umov umulh
    ushr uzp1 uzp2 zip1 zip2""".split()
)
FLAGS = frozenset(("cmp", "cmn", "tst", "ccmp", "ccmn"))
READS = frozenset("adc adcs ccmn ccmp csel csinc csinv csneg sbc sbcs".split())
SETS = frozenset(("adcs", "adds", "sbcs", "subs"))
WIPE = [0xD1008063, 0xAD000060, 0xD1000442, 0xB5FFFFA2]
OPEN = [f"x{i}" for i in range(16)]
OPEN += [f"v{i}{half}" for i in (*range(8), *range(16, 32)) for half in ("", "h")]

LOGIC = {
    0x4E201C00: "and",
    0x4EA01C00: "orr",
    0x6E201C00: "eor",
    0x4E601C00: "bic",
    0x6E601C00: "bsl",
}
LANES = {
    0x4E208400: "add",
    0x6E208400: "sub",
    0x4E209C00: "mul",
    0x4E209400: "mla",
    0x6E209400: "mls",
    0x6E208C00: "cmeq",
    0x6E203400: "cmhi",
    0x6E203C00: "cmhs",
    0x6E206400: "umax",
    0x6E206C00: "umin",
    0x4E001800: "uzp1",
    0x4E005800: "uzp2",
    0x4E003800: "zip1",
    0x4E007800: "zip2",
}
PARTS = {0x4F008000: "mul", 0x6F000000: "mla", 0x6F004000: "mls"}
ACROSS = {
    0x6E303800: "uaddlv",
    0x4E303800: "saddlv",
    0x6E30A800: "umaxv",
    0x6E31A800: "uminv",
}


class Value:
    __slots__ = ("kinds", "least", "number", "region", "secret")

    def __init__(
        self, secret=False, kinds=frozenset(), number=None, region=None, least=0
    ):
        self.secret, self.kinds, self.number = secret, kinds, number
        self.region = number if region is None and "stack" in kinds else region
        self.least = least if number is None else number

    def __eq__(self, other):
        return all(getattr(self, k) == getattr(other, k) for k in self.__slots__)

    __hash__ = None

    def join(self, other):
        number = self.number if self.number == other.number else None
        region = self.region if self.region == other.region else None
        kinds, least = self.kinds | other.kinds, min(self.least, other.least)
        return Value(self.secret or other.secret, kinds, number, region, least)


NONE = Value()


class Step:
    __slots__ = ("cond", "imm", "ins", "name", "out", "place", "size", "to")

    def __init__(self, name, out=(), ins=(), imm=None, **rest):
        self.name, self.out, self.ins, self.imm = name, list(out), list(ins), imm
        self.cond = rest.get("cond")
        self.to = rest.get("to")
        self.place = rest.get("place")
        self.size = rest.get("size")


def signed(x, bits):
    return x - (1 << bits) if x >> bits - 1 else x


def masked(n, imms, immr, wide):
    size = 1 << (n << 6 | ~imms & 63).bit_length() - 1
    ones = (1 << (imms & size - 1) + 1) - 1
    by = immr & size - 1
    part = (ones >> by | ones << size - by) & (1 << size) - 1
    width = 64 if wide else 32
    return sum(part << i for i in range(0, width, size))


def low(r):
    return [f"v{r}"]


def both(r):
    return [f"v{r}", f"v{r}h"]


def decode(w, at):
    d, n, m, wide = w & 31, w >> 5 & 31, w >> 16 & 31, w >> 31

    def reg(r, stack=False):
        return ["sp"] if r == 31 and stack else [f"x{r}"] if r < 31 else []

    unknown = ValueError(f"{at:x}: unknown instruction {w:08x}")
    if w == 0xD65F03C0:
        return Step("ret")
    if w & 0x7C000000 == 0x14000000:
        return Step("bl" if wide else "b", to=at + 4 * signed(w & 0x3FFFFFF, 26))
    if w & 0xFF000010 == 0x54000000:
        return Step("if", cond="flags", to=at + 4 * signed(w >> 5 & 0x7FFFF, 19))
    if w & 0x7E000000 == 0x34000000:
        return Step("if", ins=reg(d), to=at + 4 * signed(w >> 5 & 0x7FFFF, 19))
    if w & 0x7E000000 == 0x36000000:
        return Step("if", ins=reg(d), to=at + 4 * signed(w >> 5 & 0x3FFF, 14))
    if w & 0x9F000000 == 0x10000000:
        return Step("adr", reg(d))
    if w & 0x1F800000 == 0x11000000:
        op, imm = w >> 29 & 3, (w >> 10 & 0xFFF) << 12 * (w >> 22 & 1)
        if op & 1:
            if d != 31:
                return Step("subs" if op == 3 else "adds", reg(d), reg(n, True), imm)
            return Step("cmp" if op == 3 else "cmn", ins=reg(n, True), imm=imm)
        return Step("sub" if op else "add", reg(d, True), reg(n, True), imm)
    if w & 0x1F800000 == 0x12000000:
        name = ("and", "orr", "eor", "tst")[w >> 29 & 3]
        imm = masked(w >> 22 & 1, w >> 10 & 63, w >> 16 & 63, wide)
        if name == "tst":
            if d != 31:
                raise unknown
            return Step(name, ins=reg(n), imm=imm)
        if name == "orr" and n == 31:
            return Step("mov", reg(d, True), imm=imm)
        return Step(name, reg(d, True), reg(n), imm)
    if w & 0x1F800000 == 0x12800000:
        op, by, imm = w >> 29 & 3, 16 * (w >> 21 & 3), w >> 5 & 0xFFFF
        if op == 3:
            return Step("movk", reg(d), reg(d))
        if op == 1:
            raise unknown
        value = imm << by if op == 2 else ~(imm << by) & (1 << 32 * (1 + wide)) - 1
        return Step("mov", reg(d), imm=value)
    if w & 0x1F800000 == 0x13000000:
        op, r, s, top = w >> 29 & 3, w >> 16 & 63, w >> 10 & 63, 32 * (1 + wide) - 1
        if op == 1:
            return Step("bfi", reg(d), reg(d) + reg(n))
        if op != 2:
            raise unknown
        if s != top and s + 1 == r:
            return Step("lsl", reg(d), reg(n), top - s)
        return Step("lsr" if s == top else "ubfx", reg(d), reg(n), r)
    if w & 0x7FA00000 == 0x13800000:
        return Step("ror" if n == m else "extr", reg(d), reg(n) + reg(m))
    if w & 0x1F000000 == 0x0A000000:
        name = ("and", "bic", "orr", "orn", "eor", "eon", "tst", "bics")
        name = name[(w >> 29 & 3) * 2 + (w >> 21 & 1)]
        if name == "bics" or name == "tst" and d != 31:
            raise unknown
        if name == "orr" and n == 31 and not w >> 10 & 63:
            return Step("mov", reg(d), reg(m))
        return Step(name, reg(d), reg(n) + reg(m))
    if w & 0x1F000000 == 0x0B000000:
        op, extended, by = w >> 29 & 3, w >> 21 & 1, w >> 10 & 63
        ins = reg(n, bool(extended)) + reg(m)
        if op & 1 and d != 31:
            return Step("subs" if op == 3 else "adds", reg(d), ins)
        if op & 1:
            return Step("cmp" if op == 3 else "cmn", ins=ins)
        plain = by == (0b011000 if extended else 0) and not w >> 22 & 3
        out = reg(d, bool(extended))
        return Step("sub" if op else "add", out, ins, None if plain else "shifted")
    if w & 0x1FE00000 == 0x1A000000:
        name = ("adc", "adcs", "sbc", "sbcs")[w >> 29 & 3]
        return Step(name, reg(d), reg(n) + reg(m))
    if w & 0x3FE00410 == 0x3A400000:
        ins = reg(n) + ([] if w >> 11 & 1 else reg(m))
        return Step("ccmp" if w >> 30 & 1 else "ccmn", ins=ins)
    if w & 0x3FE00800 == 0x1A800000:
        name = ("csel", "csinc", "csinv", "csneg")[(w >> 30 & 1) * 2 + (w >> 10 & 1)]
        return Step(name, reg(d), reg(n) + reg(m))
    if w & 0x7FE00000 == 0x1AC00000:
        op = w >> 10 & 63
        name = {2: "udiv", 3: "sdiv", 8: "lsl", 9: "lsr", 10: "asr", 11: "ror"}.get(op)
        if name is None:
            raise unknown
        return Step(name, reg(d), reg(n) + reg(m), "register")
    if w & 0x7FFF0000 == 0x5AC00000:
        name = {0: "rbit", 1: "rev16", 2: "rev32", 3: "rev", 4: "clz"}.get(w >> 10 & 63)
        if name is None:
            raise unknown
        return Step(name, reg(d), reg(n))
    if w & 0x7F000000 == 0x1B000000:
        op, a = w >> 21 & 7, w >> 10 & 31
        if op == 6:
            return Step("umulh", reg(d), reg(n) + reg(m))
        if op:
            raise unknown
        name = "msub" if w >> 15 & 1 else "madd"
        return Step("mul" if a == 31 else name, reg(d), reg(n) + reg(m) + reg(a))
    if w & 0x3A000000 == 0x28000000:
        kind, vector, load = w >> 30, w >> 26 & 1, w >> 22 & 1
        if w >> 23 & 3 != 2 or kind == 3 or not vector and kind == 1:
            raise unknown
        size = 4 << kind if vector else 8 if kind else 4
        imm, second = size * signed(w >> 15 & 127, 7), w >> 10 & 31
        kept = [low(r) if size < 16 else both(r) for r in (d, second)]
        kept = kept if vector else [reg(d), reg(second)]
        return moved("p", load, kept, reg(n, True), imm, size)
    if w & 0x3A000000 == 0x38000000:
        kind, vector, op = w >> 30, w >> 26 & 1, w >> 22 & 3
        if vector:
            size = 16 if op > 1 else 1 << kind
            if op > 1 and kind or size < 4:
                raise unknown
            kept = [both(d) if size == 16 else low(d)]
        else:
            size, kept = 1 << kind, [reg(d)]
            if op > 1:
                raise unknown
        load = op & 1
        if w >> 24 & 1:
            return moved("", load, kept, reg(n, True), size * (w >> 10 & 0xFFF), size)
        if w >> 21 & 1 and w >> 10 & 3 == 2 and w >> 13 & 7 == 3:
            by = size.bit_length() - 1 if w >> 12 & 1 else 0
            return moved("", load, kept, reg(n, True) + (reg(m) or ["zero"]), by, size)
        if not w >> 21 & 1 and not w >> 10 & 3:
            imm = signed(w >> 12 & 0x1FF, 9)
            return moved("", load, kept, reg(n, True), imm, size)
        raise unknown
    if w & 0xFFFFFC00 == 0x9E670000:
        return Step("fmov", low(d), reg(n))
    if w & 0xFFFFFC00 == 0x9E660000:
        return Step("fmov", reg(d), low(n))
    if w & 0xFFFFFC00 == 0x9EAF0000:
        return Step("fmov", [f"v{d}h"], reg(n))
    if w & 0xFFFFFC00 == 0x9EAE0000:
        return Step("fmov", reg(d), [f"v{n}h"])
    if w & 0xBFE0FC00 == 0x0E000C00:
        return Step("dup", both(d), reg(n))
    if w & 0xFFE0FC00 == 0x4E001C00:
        half = [f"v{d}h" if lane(m) else f"v{d}"]
        return Step("ins", half, reg(n) + ([] if m & 15 == 8 else half))
    if w & 0xBFE0FC00 == 0x0E003C00:
        half = [f"v{n}h" if lane(m) else f"v{n}"]
        return Step("umov", reg(d), half, None if m & 7 == 0 else "part")
    if w & 0xFFE0FC00 in LOGIC:
        name = LOGIC[w & 0xFFE0FC00]
        own = both(d) if name == "bsl" else []
        return Step(name, both(d), both(n) + both(m) + own)
    if w & 0xFF20FC00 in LANES:
        name = LANES[w & 0xFF20FC00]
        own = both(d) if name in ("mla", "mls") else []
        return Step(name, both(d), both(n) + both(m) + own, "lanes")
    if w & 0xFF00F400 in PARTS and w >> 22 & 3 == 2:
        name = PARTS[w & 0xFF00F400]
        own = both(d) if name != "mul" else []
        return Step(name, both(d), both(n) + both(m) + own, "lanes")
    if w & 0xFF3FFC00 in ACROSS:
        return Step(ACROSS[w & 0xFF3FFC00], both(d), both(n), "lanes")
    if w & 0xFF80FC00 == 0x0F008400 and w >> 19 & 15:
        return Step("shrn", both(d), both(n))
    if w & 0xFF80FC00 in (0x4F005400, 0x6F000400) and w >> 19 & 15:
        return Step("ushr" if w >> 29 & 1 else "shl", both(d), both(n))
    raise unknown


def lane(code):
    size = (code & -code).bit_length() - 1
    return (code >> size + 1) << size >= 8


def moved(pair, load, kept, place, imm, size):
    name = ("ld" if load else "st") + (pair or "r")
    halves = [r for part in kept for r in (part or ["zero"])]
    step = Step(name, halves if load else (), () if load else halves, imm)
    step.place, step.size = place, 8 if size == 16 else size
    return step


class Check:
    def __init__(self, body, words, secret, results=1):
        self.code, self.raw = {}, [w for (w,) in struct.iter_unpack("<I", body)]
        self.parts = {w[0]: w[1:] for w in words if isinstance(w, tuple)}
        self.words = [w[0] if isinstance(w, tuple) else w for w in words]
        self.secret, self.given = frozenset(secret), set()
        self.open = frozenset((*OPEN[results:], "flags"))
        self.joins = {step.to for step in self.reached() if step.to is not None}
        self.run()

    def at(self, at):
        if at not in self.code:
            self.code[at] = decode(self.raw[at // 4], at)
        return self.code[at]

    def reached(self):
        work, seen = [0], set()
        while work:
            at = work.pop()
            if at in seen:
                continue
            seen.add(at)
            step = self.at(at)
            if step.to is not None:
                work.append(step.to)
            if step.name not in ("ret", "b"):
                work.append(at + 4)
        return [self.code[at] for at in seen]

    def run(self):
        self.branches, self.places, self.unlisted = set(), set(), {}
        self.left = set()
        first = {"sp": Value(False, frozenset(("stack",)), 0)}
        for i, kind in enumerate(self.words):
            number = 0 if kind in self.parts else None
            first[f"x{i}"] = Value(False, frozenset((kind,) if kind else ()), number)
        states, work, self.steps, self.turns = {}, [], 0, 0
        self.later(work, states, 0, first, {}, ())
        while work:
            at, state, cells, calls = heapq.heappop(work)[2:]
            if state is None:
                state, cells, _ = states[at, calls]
                states[at, calls] = state, cells, False
                state, cells = dict(state), dict(cells)
            fresh = True
            while at is not None:
                self.steps += 1
                if self.steps > 3000000:
                    raise ValueError("too many steps")
                if at in self.joins and not fresh:
                    self.later(work, states, at, state, cells, calls)
                    break
                fresh = False
                step = self.at(at)
                if self.raw[at // 4 : at // 4 + 4] == WIPE:
                    self.wipe(at, state, cells)
                    at += 16
                elif step.name == "ret":
                    if not calls:
                        self.left |= self.remains(state)
                    at, calls = (calls[-1][0], calls[:-1]) if calls else (None, calls)
                elif step.name == "bl":
                    at, calls = step.to, (*calls, (at + 4, state["sp"].number))
                elif step.name == "b":
                    at = step.to
                elif step.name == "if":
                    tested = [step.cond] if step.cond else step.ins
                    if any(state.get(r, NONE).secret for r in tested):
                        self.branches.add(at)
                    self.later(work, states, step.to, state, cells, calls)
                    at += 4
                else:
                    self.step(at, step, state, cells, calls)
                    at += 4

    def later(self, work, states, at, state, cells, calls):
        old, held = states.get((at, calls)), None
        if at not in self.joins:
            held = dict(state), dict(cells)
        elif old is None:
            states[at, calls] = dict(state), dict(cells), True
        else:
            state = {
                r: old[0].get(r, NONE).join(state.get(r, NONE)) for r in old[0] | state
            }
            cells = {
                k: old[1].get(k, cells.get(k)).join(cells.get(k, old[1].get(k)))
                for k in old[1] | cells
            }
            if (state, cells) == old[:2]:
                return
            states[at, calls] = state, cells, True
            if old[2]:
                return
        self.turns += 1
        order = (*(back for back, _ in calls), at)
        heapq.heappush(work, (order, self.turns, at, *(held or (None, None)), calls))

    def wipe(self, at, state, cells):
        turns, top = state["x2"].number, state["x3"].number
        if (
            not turns
            or top is None
            or any(state.get(r, NONE).secret for r in ("v0", "v0h"))
        ):
            raise ValueError(f"{at:x}: unknown bounds of a loop that clears")
        low = top - 32 * turns
        for r in [r for r in state if isinstance(r, tuple) and low <= r[1] < top]:
            del state[r]
        if any(low - 8 < k[1] < top for k in cells):
            raise ValueError(f"{at:x}: a frame is cleared before it is left")
        state["x2"], state["x3"] = Value(number=0), Value(number=low)

    def remains(self, state):
        return {
            r if isinstance(r, str) else f"{r[0]}{r[1]:+}"
            for r, v in state.items()
            if v.secret and (r in self.open or isinstance(r, tuple))
        }

    def step(self, at, step, state, cells, calls):
        if step.place:
            return self.move(at, step, state, cells, calls)
        values = [state.get(r, NONE) for r in step.ins]
        secret = any(v.secret for v in values)
        half = len(step.ins) // 2
        if step.name == "eor" and step.ins[:half] == step.ins[half:]:
            secret = secret and not step.ins[0].startswith("v")
        if step.name not in LISTED and secret:
            self.unlisted.setdefault(step.name, set()).add(at)
        if step.name in READS:
            secret = secret or state.get("flags", NONE).secret
        if step.name in FLAGS:
            state["flags"] = Value(secret)
            return None
        if step.name in SETS:
            state["flags"] = Value(secret)
        kinds, number, region = frozenset(), None, None
        if step.name in ("mov", "fmov", "ins", "umov", "add", "sub", "csel"):
            kinds = frozenset().union(*(v.kinds for v in values))
        known = [v.number for v in values]
        if step.name == "mov" and isinstance(step.imm, int):
            number = step.imm
        elif step.name in ("mov", "fmov", "ins", "umov") and len(known) == 1:
            number = known[0]
        elif step.name in ("add", "sub") and None not in known:
            known += [step.imm] if isinstance(step.imm, int) else []
            if len(known) == 2 and not isinstance(step.imm, str):
                number = known[0] + (known[1] if step.name == "add" else -known[1])
        elif step.name == "lsl" and isinstance(step.imm, int) and None not in known:
            number = known[0] << step.imm if known else 0
        if number is None and step.name in ("add", "sub", "mov", "fmov"):
            regions = {v.region for v in values if "stack" in v.kinds}
            region = regions.pop() if len(regions) == 1 else None
        if step.name == "adr":
            kinds = frozenset(("table",))
        least = 0
        if step.name in ("add", "mov", "fmov", "umov", "ins"):
            least = sum(v.least for v in values)
            if step.name == "add" and isinstance(step.imm, int):
                least += step.imm
        for r in step.out:
            state[r] = Value(secret, kinds, number, region, min(least, 1 << 20))
        if step.name == "add" and step.out == ["sp"] and number is not None:
            for k in [k for k in cells if k[1] < number]:
                kind = "array" if k[0] == "any" else "stack"
                state[kind, k[1]] = cells.pop(k)
        return None

    def move(self, at, step, state, cells, calls):
        address = [
            state.get(r, Value(number=0) if r == "zero" else NONE) for r in step.place
        ]
        if any(v.secret for v in address):
            self.places.add(at)
        kinds = frozenset().union(*(v.kinds for v in address))
        if "stack" not in kinds:
            least = sum(v.least for v in address[: 1 if step.imm else 2])
            if len(address) == 1:
                least += max(step.imm, 0)
            names = {self.part(k, least) for k in kinds}
            if step.name.startswith("ld"):
                for r in step.out:
                    state[r] = Value(not names or bool(names & self.secret))
            elif any(state.get(r, NONE).secret for r in step.ins):
                self.given |= (names or {"unknown"}) - self.secret
            return
        base, spot = address[0], None
        if base.region is None:
            raise ValueError(f"{at:x}: unknown place in the stack")
        if len(address) == 1 and base.number is not None:
            spot = base.number + step.imm
        elif len(address) == 2 and None not in (base.number, address[1].number):
            spot = base.number + (address[1].number << step.imm)
        direct = step.place[0] == "sp"
        first = base.region
        end = min((sp for _, sp in calls if sp > first), default=1 << 40)
        for i, r in enumerate(step.out or step.ins):
            here = None if spot is None else spot + step.size * i
            if r == "zero" and step.out:
                continue
            if step.name.startswith("st"):
                value = state.get(r, NONE)
                if here is None:
                    old = cells.get(("any", first), NONE)
                    cells["any", first] = old.join(Value(value.secret))
                else:
                    cells[direct, here] = value
                    if step.size == 8:
                        state.pop(("stack", here), None)
            elif here is None:
                state[r] = Value(
                    any(
                        v.secret
                        for k, v in cells.items()
                        if (k[0] is not True and first <= k[1] < end)
                        or (
                            k[0] == "any"
                            and k[1] <= first
                            and self.same(k[1], first, calls)
                        )
                    )
                )
            else:
                value = cells.get((direct, here), NONE)
                near = [
                    v
                    for k, v in cells.items()
                    if (k[0] == direct and 0 < abs(k[1] - here) < 8)
                    or (
                        k[0] == "any"
                        and not direct
                        and k[1] <= here
                        and self.same(k[1], here, calls)
                    )
                ]
                state[r] = (
                    Value(True, value.kinds) if any(v.secret for v in near) else value
                )

    def same(self, low, high, calls):
        return not any(low < sp <= high for _, sp in calls)

    def part(self, kind, least):
        name = kind
        for start, part in self.parts.get(kind, ()):
            if least >= start:
                name = part
        return name

    def told(self):
        return {name: len(places) for name, places in sorted(self.unlisted.items())}


if __name__ == "__main__":
    with open(sys.argv[1], "rb") as file:
        words = [None if w == "-" else w for w in sys.argv[2].split(",")]
        check = Check(file.read(), words, sys.argv[3].split(","))
    print("branches on a secret:", [f"{at:x}" for at in sorted(check.branches)])
    print("addresses from a secret:", [f"{at:x}" for at in sorted(check.places)])
    print("secrets in instructions that Arm does not list:", check.told())
    print("secrets left at the return:", sorted(check.left))
