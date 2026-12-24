import platform
import random
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path

BIN = Path(__file__).resolve().parents[2] / "target/release"

TOP = 2**64 - 1
SLICES = {"t": ("u64", 8, 80), "u": ("u64", 8, 80), "h": ("u32", 4, 64), "w": ("u16", 2, 4200), "s": ("u8", 1, 256), "g": ("i32", 4, 64), "q": ("i8", 1, 64), "r": ("i16", 2, 64)}
CTYPES = {"u64": "uint64_t", "u32": "uint32_t", "u16": "uint16_t", "u8": "uint8_t", "i32": "int32_t", "i16": "int16_t", "i8": "int8_t"}

HEAD = """#include <stdint.h>
#include <stdio.h>
#include <string.h>
typedef unsigned __int128 wide;
#if !defined(PLAIN)
#define REFERENCE static
#elif defined(__clang__)
#define REFERENCE __attribute__((optnone, noinline)) static
#else
#define REFERENCE __attribute__((optimize("O0"), noinline)) static
#endif
typedef struct { uint64_t t[80]; uint64_t u[80]; uint32_t h[64]; uint16_t w[4200]; uint8_t s[256]; int32_t g[64]; int16_t r[64]; int8_t q[64]; uint8_t end[64]; } Memory;
static inline uint64_t carry(uint64_t a, uint64_t b) { return (uint64_t)(((wide)a + b) >> 64); }
static inline uint64_t high(uint64_t a, uint64_t b) { return (uint64_t)((wide)a * b >> 64); }
static inline uint64_t turn(uint64_t a, int n) { uint32_t x = (uint32_t)a; return (uint32_t)(x << n | x >> (32 - n)); }
static inline uint64_t lead(uint64_t a) { return a ? (uint64_t)__builtin_clzll(a) : 64; }
static inline uint64_t trail(uint64_t a) { return a ? (uint64_t)__builtin_ctzll(a) : 64; }
static inline uint64_t get(const uint8_t *s, uint64_t i, int n) { uint64_t x = 0; for (int k = 0; k < n; k++) x |= (uint64_t)s[i + (uint64_t)k] << 8 * k; return x; }
static inline void put(uint8_t *s, uint64_t i, int n, uint64_t x) { for (int k = 0; k < n; k++) s[i + (uint64_t)k] = (uint8_t)(x >> 8 * k); }
"""

TAIL = """
static uint64_t state = SEED;
static uint64_t draw(void) { state ^= state << 13; state ^= state >> 7; state ^= state << 17; return state * 0x9e3779b97f4a7c15u; }
static uint64_t value(void) {
    uint64_t x = draw(), k = draw() >> 58;
    switch (draw() >> 61) {
    case 0: return (uint64_t)1 << k;
    case 1: return ((uint64_t)1 << k) - 1;
    case 2: return ~(uint64_t)0 - (x >> 60);
    case 3: return x >> 60;
    case 4: return x >> k;
    default: return x;
    }
}
int main(void) {
    static Memory first, ours, theirs;
    int wrong = 0;
    for (unsigned i = 0; i < sizeof all / sizeof *all; i++) {
        for (int round = 0; round < ROUNDS; round++) {
            uint64_t x[8];
            for (int k = 0; k < 8; k++) x[k] = value();
            if (round % 64 == 0) {
                for (int k = 0; k < 80; k++) first.t[k] = value(), first.u[k] = value(), first.h[k % 64] = (uint32_t)value(), first.g[k % 64] = (int32_t)value(), first.r[k % 64] = (int16_t)value(), first.q[k % 64] = (int8_t)value();
                for (int k = 0; k < 4200; k++) first.w[k] = (uint16_t)value();
                for (int k = 0; k < 256; k++) first.s[k] = (uint8_t)value();
            }
            ours = theirs = first;
            uint64_t a = all[i].ours(&ours, x), b = all[i].theirs(&theirs, x);
            if (a == b && !memcmp(&ours, &theirs, sizeof ours)) continue;
            printf("%u %s %llx %llx %d\\n", i, all[i].name, (unsigned long long)a, (unsigned long long)b, a == b);
            wrong = 1;
            break;
        }
    }
    return wrong;
}
"""


@dataclass
class Value:
    pel: str
    c: str
    most: int
    plain: bool = False


@dataclass
class Program:
    name: str
    source: bytes
    reference: str
    call: str


class Wrong(Exception):
    pass


def full(n):
    return (1 << n.bit_length()) - 1


class Maker:
    def __init__(self, rng, name):
        self.rng, self.name = rng, name
        self.values, self.cells, self.table = [], [], None
        self.pel, self.c, self.count, self.near = [], [], 0, None

    def number(self):
        rng = self.rng
        k = rng.randrange(64)
        n = rng.choice(
            (rng.randrange(1, 9), rng.randrange(1, 300), 1 << k, (1 << k) - 1, rng.getrandbits(k + 1))
        )
        return Value(str(n), f"UINT64_C({n})", n, True)

    def name_of(self, value):
        if not value.plain:
            return value
        return self.rng.choice(self.values) if self.values else Value("a", "a", TOP)

    def index(self, most):
        x = self.near
        if x and self.rng.random() < 0.35 and x.most < most:
            n = int(x.pel) + 1 if x.plain else 0
            x = Value(str(n), str(n), n, True) if x.plain else Value(f"{x.pel} + 1", f"({x.c} + 1)", x.most + 1)
        else:
            x = self.place(most)
        self.near = x
        return x

    def place(self, most):
        rng = self.rng
        near = [v for v in self.values if v.most <= most]
        kind = rng.randrange(6)
        if kind < 3:
            n = rng.randrange(min(12, most) + 1) if kind < 2 else rng.randrange(most + 1)
            return Value(str(n), str(n), n, True)
        if near and kind == 3:
            return rng.choice(near)
        if near and kind == 4:
            v = rng.choice(near)
            if v.most < most:
                n = rng.randrange(1, min(most - v.most, 8) + 1)
                return Value(f"{v.pel} + {n}", f"({v.c} + {n})", v.most + n)
        mask = full(most) if full(most) == most else full(most) >> 1
        v = self.expression(1)
        return Value(f"({v.pel} & {mask})", f"({v.c} & {mask})", min(v.most, mask))

    def load(self):
        rng = self.rng
        name = rng.choice(self.cells)
        _, size, count = SLICES[name]
        if name == "s" and rng.random() < 0.7:
            n = rng.choice((2, 4, 8))
            i = self.index(count - 16)
            return Value(f"s.read_u{8 * n}_le({i.pel})", f"get(s, {i.c}, {n})", 256**n - 1)
        i = self.index(count - 1)
        if SLICES[name][0][0] == "i":
            return Value(f"({name}[{i.pel}] as u64)", f"(uint64_t)(int64_t){name}[{i.c}]", TOP)
        return Value(f"{name}[{i.pel}]", f"(uint64_t){name}[{i.c}]", 256**size - 1)

    def atom(self):
        rng = self.rng
        kind = rng.random()
        if self.cells and kind < 0.2:
            return self.load()
        if self.table and kind < 0.3:
            v = self.expression(0)
            return Value(f"{self.table}[{v.pel} & 15]", f"(uint64_t){self.table}[{v.c} & 15]", 2**32 - 1)
        if kind < 0.85 and self.values:
            recent = self.values[-4:] if rng.random() < 0.5 else self.values
            return rng.choice(recent)
        return self.number()

    def shift(self, x, left):
        rng = self.rng
        sign = "<<" if left else ">>"
        if rng.random() < 0.8:
            k = rng.choice((rng.randrange(1, 64), rng.randrange(1, 9), 8 * rng.randrange(1, 8)))
            most = min(x.most << k, TOP) if left else x.most >> k
            return Value(f"({x.pel} {sign} {k})", f"({x.c} {sign} {k})", most)
        y = self.expression(1)
        most = TOP if left else x.most
        if y.most < 64 and rng.random() < 0.5:
            return Value(f"({x.pel} {sign} {y.pel})", f"({x.c} {sign} {y.c})", most)
        mask = rng.choice((63, 63, 63, 31, 7))
        return Value(f"({x.pel} {sign} ({y.pel} & {mask}))", f"({x.c} {sign} ({y.c} & {mask}))", most)

    def expression(self, depth):
        rng = self.rng
        if depth <= 0 or rng.random() < 0.08:
            return self.atom()
        x = self.name_of(self.expression(depth - 1))
        kind = rng.choices(range(18), (14, 13, 13, 12, 14, 7, 5, 5, 5, 2, 5, 5, 4, 4, 4, 4, 4, 3))[0]
        if kind < 2:
            return self.shift(x, kind == 0)
        if kind == 2:
            k = rng.choice((rng.randrange(1, 64), 8, 16, 32))
            mask = (1 << k) - 1
            if rng.random() < 0.2:
                mask = mask << rng.randrange(64 - k + 1) & TOP
            return Value(f"({x.pel} & {mask})", f"({x.c} & UINT64_C({mask}))", min(x.most, mask))
        if kind == 3:
            sign = rng.choice("&|^")
            y = self.expression(depth - 1)
            most = min(x.most, y.most) if sign == "&" else full(max(x.most, y.most))
            pair = (x, y) if rng.random() < 0.5 or y.plain else (y, x)
            return Value(f"({pair[0].pel} {sign} {pair[1].pel})", f"({pair[0].c} {sign} {pair[1].c})", most)
        if kind in (4, 5):
            y = self.expression(depth - 1)
            sign, call = ("+", "wrapping_add") if kind == 4 else ("*", "wrapping_mul")
            most = x.most + y.most if kind == 4 else x.most * y.most
            text = f"({x.c} {sign} {y.c})"
            if most <= TOP and rng.random() < 0.8:
                return Value(f"({x.pel} {sign} {y.pel})", text, most)
            return Value(f"{x.pel}.{call}({y.pel})", text, min(most, TOP))
        if kind == 6:
            y = self.expression(depth - 1)
            return Value(f"{x.pel}.mul_high({y.pel})", f"high({x.c}, {y.c})", x.most * y.most >> 64)
        if kind == 7:
            y = self.expression(depth - 1)
            if rng.random() < 0.5:
                return Value(f"({x.pel} - ({x.pel} & {y.pel}))", f"({x.c} - ({x.c} & {y.c}))", x.most)
            mask = (1 << rng.randrange(1, 33)) - 1
            n = mask + rng.randrange(5)
            return Value(f"({n} - ({x.pel} & {mask}))", f"(UINT64_C({n}) - ({x.c} & {mask}))", n)
        if kind == 8:
            n = rng.choice((1 << rng.randrange(1, 40), rng.randrange(1, 1000)))
            if rng.random() < 0.5:
                return Value(f"({x.pel} / {n})", f"({x.c} / {n})", x.most // n)
            return Value(f"({x.pel} % {n})", f"({x.c} % {n})", min(x.most, n - 1))
        if kind == 9:
            call, name = rng.choice((("leading_zeros", "lead"), ("trailing_zeros", "trail")))
            return Value(f"{x.pel}.{call}()", f"{name}({x.c})", 64)
        if kind == 12:
            y = self.expression(depth - 1)
            return Value(f"{x.pel}.add_high({y.pel})", f"carry({x.c}, {y.c})", int(x.most + y.most > TOP))
        if kind == 13:
            y = self.expression(depth - 1)
            return Value(f"{x.pel}.wrapping_sub({y.pel})", f"({x.c} - {y.c})", TOP)
        if kind == 14:
            if rng.random() < 0.5:
                return Value(f"{x.pel}.swap_bytes()", f"__builtin_bswap64({x.c})", TOP)
            return Value(f"(!{x.pel})", f"(~{x.c})", TOP)
        if kind == 15:
            n = rng.choice((8, 16, 32))
            return Value(f"({x.pel} as i{n} as u64)", f"(uint64_t)(int64_t)(int{n}_t){x.c}", TOP)
        if kind == 16:
            k = rng.randrange(1, 64)
            return Value(f"((({x.pel}) as i64 >> {k}) as u64)", f"(uint64_t)((int64_t){x.c} >> {k})", TOP)
        if kind == 17:
            sign, n = rng.choice("/%"), rng.choice((2, 3, 8, 10, 100, 4096, 2**31, rng.randrange(2, 10**6)))
            return Value(f"((({x.pel}) as i64 {sign} {n}) as u64)", f"(uint64_t)((int64_t){x.c} {sign} INT64_C({n}))", TOP)
        if kind == 11:
            n = rng.randrange(1, 32)
            return Value(f"{x.pel}.rotate_left_u32({n})", f"turn({x.c}, {n})", 2**32 - 1)
        y = self.expression(1)
        n = rng.randrange(1, 9)
        below = Value(f"(({y.pel} & 255) + {n})", f"(({y.c} & 255) + {n})", 255 + n)
        sign = rng.choice("/%")
        return Value(f"({x.pel} {sign} {below.pel})", f"({x.c} {sign} {below.c})", x.most)

    def fresh(self):
        self.count += 1
        return f"v{self.count}"

    def keep(self, text, c, most, indent, mutable=False):
        name = self.fresh()
        self.pel.append(f"{indent}let {'mut ' * mutable}{name} = {text};")
        self.c.append(f"{indent}uint64_t {name} = {c};")
        self.values.append(Value(name, name, TOP if mutable else most))
        return name

    def test(self):
        x, y = self.name_of(self.expression(1)), self.expression(1)
        if x.pel.startswith("(") and " as " in x.pel and self.values:
            x = self.rng.choice(self.values)
        sign = self.rng.choice(("<", "<=", ">", ">=", "==", "!="))
        if self.values and self.rng.random() < 0.3:
            x, y = self.rng.choice(self.values), self.rng.choice(self.values)
            if self.rng.random() < 0.4:
                n = self.rng.choice((0, 0, 1, 5, 4095, 4096))
                return f"{x.pel} as i64 {sign} {n}", f"(int64_t){x.c} {sign} {n}"
            return f"{x.pel} as i64 {sign} {y.pel} as i64", f"(int64_t){x.c} {sign} (int64_t){y.c}"
        return f"{x.pel} {sign} {y.pel}", f"{x.c} {sign} {y.c}"

    def store(self, indent):
        rng = self.rng
        name = rng.choice(self.cells)
        _, size, count = SLICES[name]
        x = self.expression(2)
        if name == "s" and rng.random() < 0.6:
            size = rng.choice((2, 4, 8))
            i = self.index(count - 16)
            pel, c = f"s.write_u{8 * size}_le({i.pel}, @)", f"put(s, {i.c}, {size}, @)"
        else:
            i = self.index(count - 1)
            pel, c = f"{name}[{i.pel}] = @", f"{name}[{i.c}] = ({CTYPES[SLICES[name][0]]})@"
        cut = 256**size - 1
        text = x.pel
        if SLICES[name][0][0] == "i":
            text = f"({x.pel}) as i{8 * size}"
        elif size < 8 and x.most > cut:
            text = rng.choice((f"({x.pel}) as u{8 * size}", f"({x.pel} & {cut}) as u{8 * size}"))
        self.pel.append(f"{indent}{pel.replace('@', text)};")
        self.c.append(f"{indent}{c.replace('@', f'({x.c})')};")

    def block(self, indent, size, changing, depth):
        rng = self.rng
        known = len(self.values)
        for _ in range(size):
            kind = rng.random()
            if kind < 0.42:
                x = self.expression(rng.randrange(1, 5))
                if rng.random() < 0.12:
                    n = rng.choice((8, 16, 32))
                    self.keep(f"({x.pel}) as u{n}", f"(uint{n}_t)({x.c})", min(x.most, 2**n - 1), indent)
                else:
                    self.keep(x.pel, x.c, x.most, indent)
            elif kind < 0.62 and self.cells:
                for _ in range(rng.choice((1, 1, 2, 3))):
                    self.store(indent)
                if rng.random() < 0.3:
                    self.carried(indent)
            elif kind < 0.76:
                pel, c = self.test()
                x, y = self.expression(1), self.expression(1)
                if rng.random() < 0.6:
                    v = rng.choice(self.values)
                    zero = Value("0", "UINT64_C(0)", 0, True)
                    one = Value("1", "UINT64_C(1)", 1, True)
                    x, y = rng.choice(((zero, one), (one, zero), (zero, v), (v, zero), (v, v)))
                    if v.most < TOP and rng.random() < 0.5:
                        y = Value(f"{v.pel} + 1", f"({v.c} + 1)", v.most + 1)
                        x, y = rng.choice(((x, y), (y, x)))
                self.keep(f"choose({pel}, {x.pel}, {y.pel})", f"{c} ? {x.c} : {y.c}", max(x.most, y.most), indent)
            elif kind < 0.86 and changing:
                x = self.expression(3)
                name = rng.choice(changing)
                self.pel.append(f"{indent}{name} = {x.pel};")
                self.c.append(f"{indent}{name} = {x.c};")
            elif depth and changing:
                if rng.random() < 0.5:
                    pel, c = self.test()
                    self.pel.append(f"{indent}if {pel} {{")
                    self.c.append(f"{indent}if ({c}) {{")
                    self.block(indent + "    ", rng.randrange(1, 4), changing, depth - 1)
                    if rng.random() < 0.5:
                        self.pel.append(f"{indent}}} else {{")
                        self.c.append(f"{indent}}} else {{")
                        self.block(indent + "    ", rng.randrange(1, 4), changing, depth - 1)
                else:
                    n, k = rng.randrange(1, 9), self.fresh()
                    self.pel.append(f"{indent}for {k} in 0..{n} {{")
                    self.c.append(f"{indent}for (uint64_t {k} = 0; {k} < {n}; {k}++) {{")
                    self.values.append(Value(k, k, n - 1))
                    self.block(indent + "    ", rng.randrange(1, 5), changing, depth - 1)
                    self.values.pop()
                    self.near = None
                self.pel.append(f"{indent}}}")
                self.c.append(f"{indent}}}")
        if indent != "    ":
            del self.values[known:]
            self.near = None

    def carried(self, indent):
        low, x = self.name_of(self.expression(1)), self.expression(1)
        h, y = (self.name_of(self.expression(1)) for _ in "ab")
        cut = 2**62 - 1
        self.keep(f"{low.pel}.wrapping_add({x.pel})", f"({low.c} + {x.c})", TOP, indent)
        pel = f"({h.pel} & {cut}) + ({y.pel} & {cut}) + {low.pel}.add_high({x.pel})"
        self.keep(pel, f"({h.c} & {cut}) + ({y.c} & {cut}) + carry({low.c}, {x.c})", 2 * cut + 1, indent)

    def helper(self):
        rng = self.rng
        name = f"{self.name}_help"
        self.values = [Value("x", "x", TOP), Value("y", "y", TOP)]
        cells, self.cells = self.cells, []
        if rng.random() < 0.5:
            self.table = f"{self.name.upper()}_TABLE"
        made = [self.expression(3) for _ in range(rng.randrange(1, 3))]
        lets = [(self.fresh(), v) for v in made]
        end = " ^ ".join(n for n, _ in lets)
        mark = "inline fn" if rng.random() < 0.6 else "fn"
        pel = f"{mark} {name}(x: usize, y: usize) -> usize\n{{\n"
        pel += "".join(f"    let {n} = {v.pel};\n" for n, v in lets) + f"    return {end};\n}}\n\n"
        c = f"REFERENCE uint64_t {name}(uint64_t x, uint64_t y) {{ (void)x; (void)y;\n"
        c += "".join(f"    uint64_t {n} = {v.c};\n" for n, v in lets) + f"    return {end};\n}}\n"
        self.cells, self.values, self.near = cells, [], None
        return name, pel, c

    def program(self):
        rng = self.rng
        self.cells = rng.sample(sorted(SLICES), rng.choice((0, 1, 2, 2, 3)))
        help_name, pel, c = self.helper() if rng.random() < 0.4 else ("", "", "")
        if self.table:
            cells = ", ".join(str(rng.getrandbits(rng.randrange(1, 33))) for _ in range(16))
            pel = f"const {self.table}: [u32; 16] = [{cells}];\n\n" + pel
            c = f"static const uint32_t {self.table}[16] = {{{cells}}};\n" + c
        words = "abcdefgh"[: rng.randrange(2, 8 - 2 * len(self.cells) + 1)]
        needs, passed = [], []
        for k, a in enumerate(words):
            most = rng.choice((TOP, TOP, (1 << rng.randrange(1, 64)) - 1, rng.randrange(1, 5000)))
            if most < TOP:
                needs.append(f"{a} <= {most}")
            self.values.append(Value(a, a, most))
            passed.append(f"x[{k}]" if most == TOP else f"x[{k}] % UINT64_C({most + 1})")
        needs += [f"{n}.len() == {SLICES[n][2]}" for n in self.cells]
        if help_name:
            x, y = self.expression(1), self.expression(1)
            self.keep(f"{help_name}({x.pel}, {y.pel})", f"{help_name}({x.c}, {y.c})", TOP, "    ")
        changing = [self.keep(v.pel, v.c, TOP, "    ", True) for v in (self.expression(1), self.number())]
        self.block("    ", rng.randrange(3, 11), changing, 2)
        last = [v.pel for v in self.values if v.pel not in changing and rng.random() < 0.8]
        end = " ^ ".join([*changing, *last])
        pointers = [f"{n}: &mut [{SLICES[n][0]}]" for n in self.cells]
        pel += f"fn {self.name}({', '.join([*pointers, *(f'{a}: usize' for a in words)])}) -> usize\n"
        pel += "    stack 512\n" if rng.random() < 0.5 or help_name else ""
        pel += f"    requires {', '.join(needs)}\n" if needs else ""
        pel += "{\n" + "\n".join(self.pel) + f"\n    return {end};\n}}\n"
        shape = [f"{CTYPES[SLICES[n][0]]} *{n}" for n in self.cells] + [f"uint64_t {a}" for a in words]
        c += f"REFERENCE uint64_t {self.name}_c({', '.join(shape)}) {{\n" + "\n".join(self.c) + f"\n    return {end};\n}}\n"
        ours = [f"{CTYPES[SLICES[n][0]]} *, uint64_t" for n in self.cells] + ["uint64_t"] * len(words)
        c += f"uint64_t {self.name}({', '.join(ours)});\n"
        call = f"static uint64_t {self.name}_%s(Memory *m, uint64_t *x) {{ (void)m; return {self.name}%s(%s); }}\n"
        here = [f"m->{n}" for n in self.cells]
        full_call = [f"{n}, {SLICES[k][2]}" for n, k in zip(here, self.cells, strict=True)]
        c += call % ("ours", "", ", ".join([*full_call, *passed]))
        c += call % ("theirs", "_c", ", ".join([*here, *passed]))
        return Program(self.name, pel.encode(), c, f'{{"{self.name}", {self.name}_ours, {self.name}_theirs}}')


def programs(seed, count):
    return [Maker(random.Random(f"{seed} {k}"), f"r{k}").program() for k in range(count)]


def host(made, seed, rounds):
    kind = "uint64_t (*)(Memory *, uint64_t *)"
    table = ", ".join(p.call for p in made)
    text = HEAD + "".join(p.reference for p in made)
    text += f"static const struct {{ const char *name; {kind.replace('(*)', '(*ours)')}; {kind.replace('(*)', '(*theirs)')}; }} all[] = {{{table}}};\n"
    return text + TAIL.replace("SEED", str(seed * 2 + 88172645463325252)).replace("ROUNDS", str(rounds))



def compiled(folder, program):
    file, out = folder / f"{program.name}.pel", folder / program.name
    file.write_bytes(program.source)
    made = subprocess.run([BIN / "pel-core", "compile", file, out], capture_output=True, text=True)
    if made.returncode:
        raise Wrong(f"{made.stderr}\n{program.source.decode()}")
    target = "macos" if sys.platform == "darwin" else "linux"
    command = [BIN / "pel-receive", "--object", target, program.name]
    with open(out / "body.bin", "rb") as body:
        (folder / f"{program.name}.o").write_bytes(subprocess.check_output(command, stdin=body))
    return folder / f"{program.name}.o"


def compare(folder, seed, count, rounds):
    if platform.machine() not in ("arm64", "aarch64"):
        raise OSError("native AArch64 required")
    folder.mkdir(parents=True)
    made = programs(seed, count)
    with ThreadPoolExecutor(2) as pool:
        objects = list(pool.map(lambda p: compiled(folder, p), made))
    driver, exe = folder / "driver.c", folder / "driver"
    driver.write_text(host(made, seed, rounds))
    first = None
    for plain in ([], ["-DPLAIN"]):
        subprocess.run(["cc", "-O1", "-w", *plain, driver, *objects, "-o", exe], check=True)
        run = subprocess.run([exe], capture_output=True, text=True, timeout=600)
        if run.returncode != 1:
            break
        first = first or run.stdout
    if first and not run.returncode:
        print(f"seed {seed}: the optimizer of the C compiler is wrong\n{first[:500]}", flush=True)
    if run.returncode or run.stdout:
        lines = run.stdout.splitlines()
        found = {line.split()[1] for line in lines[:3]}
        shown = "\n".join(p.source.decode() for p in made if p.name in found)
        raise Wrong(f"seed {seed}, exit {run.returncode}, {len(lines)} differ\n{run.stdout[:500]}\n{shown}")
