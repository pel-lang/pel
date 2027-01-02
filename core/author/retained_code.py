import copy
import struct

from author.packed_read import REV, little, octet, packed
from author.transfer import sequence, decoded


WORD_BOUND = "{ assumption | { apply h2; arith } | arith }"


class Instruction:
    def __init__(self, op, *args, ext=False):
        self.op = op
        self.args = args
        phrase = " ".join(map(str, (op, *args)))
        self.term = f"Ext ({phrase})" if ext else phrase


def decode(w):
    d, n, m, u = (w >> i & 31 for i in [0, 5, 16, 10])
    imm = w >> 10 & 4095
    disp = w >> 5 & 0x7FFFF
    if w == 0xD65F03C0:
        return Instruction("Ret")
    if w >> 26 in (5, 37):
        link = w >> 26 == 37
        return Instruction(
            "Bl" if link else "Branch",
            ((w & 0x3FFFFFF) * 4 - (w >> 25 & 1) * (1 << 28)) % (1 << 64),
            ext=link,
        )
    if w & 0xFFFF0000 == 0xD3400000 and d != 31 and n != 31:
        return Instruction("Bfm", 1, 2, d, n, 0, w >> 10 & 63, ext=True)
    if w & 0xFFC003FF == 0xD10003FF:
        return Instruction("Subsp", imm)
    if w & 0xFFC003FF == 0x910003FF:
        return Instruction("Addsp", imm)
    if w & 0xFFC003E0 == 0x910003E0:
        return Instruction("Spadd", d, imm)
    if w & 0xFFA003E0 == 0xA90003E0:
        return Instruction(
            "Ldp", 2, w >> 22 & 1, d, u, n, 0, 8 * (w >> 15 & 63), ext=True
        )
    if w & 0x9FC00000 == 0x92400000:
        return Instruction(
            "LogI", 1, w >> 29 & 3, d, n, 1, w >> 16 & 63, w >> 10 & 63, ext=True
        )
    if w & 0xFFE0FFE0 == 0xAA0003E0:
        return Instruction("Mov", d, m)
    if w & 0xFFE00000 == 0xD2800000:
        return Instruction("Movz", d, w >> 5 & 65535)
    if w & 0x7F800000 in (0x12800000, 0x52800000, 0x72800000):
        sf, lane = w >> 31, w >> 21 & 3
        if d != 31 and (sf or lane < 2):
            return Instruction("Movw", sf, w >> 29 & 3, d, lane, w >> 5 & 65535, ext=True)
    if w & 0xFFE06C00 == 0x9A800000:
        return Instruction("Csel", 1, 0, 0, d, n, m, w >> 12 & 15, ext=True)
    if w & 0xFFC0001F == 0xF100001F:
        return Instruction("AddI", 1, 1, 1, 31, n, imm, ext=True)
    if w & 0xFF00001E == 0x54000008:
        return Instruction("Bcond", d, 4 * disp, ext=True)
    if w & 0xFF00001C == 0x54000000:
        if d == 0:
            return Instruction("Bcond", 0, 4 * disp, ext=True)
        return Instruction(("Bne", "Bhs", "Blo")[d - 1], 4 * disp)
    if w >> 24 == 0xB5:
        return Instruction("Cbr", 1, 1, d, 4 * disp, ext=True)
    if w & 0x3FC00000 == 0x39400000:
        sz = w >> 30
        return Instruction("Ldst", sz, 1, d, n, 0, imm << sz, ext=True)
    if w & 0xFFFFFC00 in (0x5AC00400, 0x5AC00800, 0xDAC00C00):
        return Instruction("Dp1", w >> 31, w >> 10 & 63, d, n, ext=True)
    if w & 0xFFE0FC00 == 0xEB000000:
        if d == 31 and n != 31 and m != 31:
            return Instruction("Cmp", n, m)
        return Instruction("AddR", 1, 1, 1, 0, d, n, m, 0, ext=True)
    if w & 0xFFE00C10 == 0xFA400800:
        return Instruction("Ccmp", 1, 1, 1, n, m, w >> 12 & 15, d, ext=True)
    if w >> 30 and w & 0x3FE0FC00 == 0x38606800:
        return Instruction("Ldsr", w >> 30, 1, d, n, m, 3, 0, ext=True)
    raise ValueError(f"unsupported instruction {w:08x}")


def path_steps(data):
    result = {}
    for j, (w,) in enumerate(struct.iter_unpack("<I", data)):
        d, n = w & 31, w >> 5 & 31
        if w == 0xD4200000:
            op = Instruction("Undefined")
        elif w >> 24 == 0xB4 and d != 31 and not w & (1 << 23):
            op = Instruction("Cbz", d, (w >> 5 & 0x7FFFF) * 4)
        elif w & 0xFFE00000 == 0xA9400000 and 31 not in (n, d, w >> 10 & 31):
            op = Instruction("Ldp", 2, 1, d, w >> 10 & 31, n, 0, 8 * (w >> 15 & 63), ext=True)
        elif w & 0xFFE0FC00 in (0xCB000000, 0x9AC00800) and 31 not in (n, d, w >> 16 & 31):
            op = Instruction("Sub" if w >> 24 == 0xCB else "Udiv", d, n, w >> 16 & 31)
        elif w & 0xFFC0FC00 == 0xD340FC00:
            op = Instruction("Bfm", 1, 2, d, n, w >> 16 & 63, 63, ext=True)
        elif w & 0xFFC00000 == 0x91000000 and d != 31 and n != 31:
            op = Instruction("Addi", d, n, w >> 10 & 4095)
        elif w & 0xFFE0EC00 == 0x9A802000:
            op = Instruction("Csel", 1, 0, 0, d, n, w >> 16 & 31, w >> 12 & 15, ext=True)
        elif w & ~31 in (0x9A9F17E0, 0x9A9F27E0) and d != 31:
            op = Instruction("CsetEq" if w & 4096 else "CsetLo", d)
        elif w & 0xFFFF0FE0 == 0x9A9F07E0:
            op = Instruction("Csel", 1, 0, 1, d, 31, 31, w >> 12 & 15, ext=True)
        else:
            op = decode(w)
        result[4 * j] = op
    return result


def instructions(data, entry, callee):
    if not 0 < len(data) <= 512 or len(data) % 4:
        raise ValueError("expected one to 128 complete instructions")
    words = struct.iter_unpack("<I", data)
    result = {}
    for i, (w,) in enumerate(words):
        pos = i * 4
        try:
            result[pos] = decode(w)
        except ValueError as error:
            start = max(offset for offset in (entry, callee) if offset <= pos)
            role = "caller" if start == entry else "helper"
            raise ValueError(f"{error} in {role} at byte {pos - start}") from error
    return result


def pc(offset):
    return f"(p + {offset})" if offset else "p"


class Registers(dict):
    def __missing__(self, reg):
        return f"r {reg}"


class Proof:
    def __init__(self, data, entry, room, effect, callee=0, *, frame=None):
        self.data = data
        self.inst = instructions(data, entry, callee) if frame is None else frame
        self.widths = {
            1 << i.args[0]
            for i in self.inst.values()
            if i.op in ("Ldst", "Ldsr") and i.args[0]
        }
        self.flips = {REV[i.args[:2]] for i in self.inst.values() if i.op == "Dp1"}
        self.fields = {}
        self.known_frame = None
        self.entry = entry
        self.callee = callee
        self.code = sequence([i.term for i in self.inst.values()])
        self.lines = []
        self.room = room
        self.effect = effect
        self.z, self.c = "(z:bool)", "(c:bool)"
        self.hi = None
        self.decisions = {}
        self.registers = sorted(
            {r for i in self.inst.values() if i.op == "Ldp" and i.args[4] == 31 for r in i.args[2:4] if r != 31}
        )
        self.pieces = [0]
        start = self.inst[entry]
        if frame is None and (start.op != "Subsp" or start.args != (room,)):
            raise ValueError("the caller must allocate the declared frame on entry")
        self.b = f"DIFF (r 31) {self.room}"
        self.saved = {}
        self.word = Registers()
        self.store = "h"
        self.protected = False
        self.path = set()

    def add(self, line):
        self.pieces[0] += 1
        if self.pieces[0] > 4096:
            raise ValueError("the retained call exceeded 4096 proof lines")
        self.lines.append("  " + line)

    def read_stack(self, offset):
        proof = []
        for at in reversed(self.saved):
            if at == offset:
                proof.append(
                    "simp; apply packed_roundtrip; rewrite [octet_limit_word]; { assumption | simp [WORD_def] }"
                )
                return "{ " + "; ".join(proof) + " }"
            side = "left" if at < offset else "right"
            proof.append("apply transfer_older { " + side + "; arith }")
        raise ValueError(offset)

    def stack(self, pos, i):
        _, load, t, u, _, _, off = i.args
        name = "restore" if load else "save"
        if load:
            if off not in self.saved or off + 8 not in self.saved:
                raise ValueError("the restore needs a previously saved register pair")
            x, y = self.saved[off], self.saved[off + 8]
        else:
            if off in self.saved or off + 8 in self.saved:
                raise ValueError("overlapping saves in a caller frame")
            x, y = ("0" if r == 31 else self.word[r] for r in (t, u))
        self.add(
            f'apply stack_{name} "{t}" "{u}" "{off}" "{self.b}" "{self.room}" "{x}" "{y}" "p + {pos + 4}"'
        )
        self.add(
            "  { assumption } { apply wadd_small >> arith } { simp [put_apply] } { assumption } { arith } { arith } { assumption }"
        )
        if load:
            self.add("  " + self.read_stack(off) + " " + self.read_stack(off + 8))
            for reg, val in ((t, x), (u, y)):
                if reg != 31:
                    self.word[reg] = val
        else:
            self.add("  { simp [put_apply] } { simp [put_apply] }")
            for at, val in ((off, x), (off + 8, y)):
                self.saved[at] = val
                self.store = f"store 8 ({self.store}) ({self.b} + {at}) ({val})"
        self.add("  { assumption | simp [WORD_def] } { assumption | simp [WORD_def] }")
        if load:
            for reg, letter in ((t, "t"), (u, "u")):
                value = "T" if reg == 31 else "F"
                self.add(f'have dest{pos}{letter} "({reg} = 31) = {value}" {{ simp }}')
            self.add(f"rewrite [stack_result_def, dest{pos}t, dest{pos}u, select_yes, select_no]")

    def mask(self, pos, i):
        _, op, d, n, k, s, t = i.args
        m = (1 << (t + 1)) - 1
        v = ((m >> s) | (m << (64 - s))) & (2**64 - 1)
        if op not in (0, 2):
            raise ValueError("expected a logical mask or exclusive or")
        operation = {0: "BAND", 2: "BXOR"}[op]
        lemma = {0: "mask_and", 2: "mask_xor"}[op]
        self.add(
            f'have shape{pos} "amask 1 {k} {s} {t} = {v}" {{ simp [amask_def, arep_def, arot_def, aesize_def, alim_def, WORD_def, pow2_num, pow2_def] }}'
        )
        self.add(
            f'have op{pos} "!R W (q:num -> num) z c t (m:num -> num) nf vf. ago {i.term[4:]} R W q z c t m nf vf = Mach (UPDATE q {d} ({operation} (q {n}) {v})) z c (WADD t 4) m nf vf" {{ intro; apply {lemma} >> {{ assumption | simp }} }}'
        )
        self.add(f'apply enter "{i.term}" {{ assumption }}')
        self.add(f"rewrite [go_def, op{pos}, next{pos}]; simp [put_apply]")
        value = f"{operation} ({self.word[n]}) {v}"
        if op == 0 and s == 0:
            self.add(
                f'have low{pos} "{value} = MOD ({self.word[n]}) {v + 1}" {{ apply mask_low "{self.word[n]}" "{t + 1}" "{v + 1}" "{v}" >> {{ simp [pow2_num] | arith }} }}'
            )
            self.add(f"rewrite [low{pos}]")
            value = f"MOD ({self.word[n]}) {v + 1}"
        elif op == 2:
            self.add(f'note bound{pos} bxor_facts "{self.word[n]}" "{v}"')
        self.word[d] = value

    def end(self):
        self.add('apply transfer_return "r 30" { assumption } { simp [put_apply] }')
        if self.protected:
            self.add("apply calms_leave")
        self.framed()
        self.add(f"unfold_at {self.frame_label} [framed_def]")
        if self.effect == "shown":
            self.add(
                f'unfold [shown_def]; exists "{self.word[0]}" "{self.word[1]}" "{self.store}"; split'
            )
        else:
            self.add(
                f'unfold [promises_def]; exists "{self.word[0]}" "{self.store}"; split'
            )
        restores = "".join(
            f'cases "i = {reg}" {{ simp [put_apply] }}; ' for reg in self.registers if reg >= 18
        )
        volatile = "".join(
            f'have local{reg} "~(i = {reg})" {{ arith }}; '
            for reg in range(18) if reg in self.word
        )
        self.add(
            '{ unfold [observed_def]; conjs >> { simp [put_apply] | { intro; cases "i = 31" { simp [put_apply]; arith }; '
            + restores + volatile
            + "simp [put_apply] } } }"
        )
        if self.effect == "shown":
            self.add("split { simp [policy_second_def, put_apply] }")
        self.wanted()

    def wanted(self):
        self.add(
            'unfold [wanted_def]; exists "h"; conjs >> { assumption | arith | { intro; { assumption | arith | absurd | simp } } | simp }'
        )

    def framed(self):
        if self.store == self.known_frame:
            return
        self.known_frame = self.store
        self.frame_label = f"frame_{self.pieces[0]}"
        self.add(
            f'have {self.frame_label} "framed (byte_in ({self.b}) {self.room}) h ({self.store})"'
        )
        self.add(
            "{ "
            + "apply transfer_store { " * len(self.saved)
            + ("assumption" if self.protected and self.store != "h" else "unfold [framed_def]; intro; simp")
            + " } { arith }" * len(self.saved)
            + " }"
        )

    def load(self, pos, i):
        sz, _, t, n, slot, *_ = i.args
        indexed = i.op == "Ldsr"
        if indexed and not self.word[slot].isdigit():
            raise ValueError(f"expected a known byte offset at byte {pos}")
        at = int(self.word[slot]) if indexed else i.args[-1]
        k = 1 << sz
        cells = tuple(octet(at + j) for j in range(k))
        value = packed(cells)
        self.framed()
        rules = []
        for j in range(k):
            a = at + j
            label = f"{pos}_{j}"
            self.add(
                f'have octet{label} "h (r 0 + {a}) < 256" {{ apply typed_at "r 0" "r 1" >> {{ assumption | arith }} }}'
            )
            if not a:
                self.add(f"simp_at octet{label}")
            if j:
                self.add(f'have address{label} "r 0 + {at} + {j} = r 0 + {a}" {{ arith }}')
                rules.append(f"address{label}")
            self.add(
                f'have old{label} "({self.store}) (r 0 + {a}) = h (r 0 + {a})" {{ apply after_frame "r 0" "r 1" "{self.b}" "{self.room}" >> {{ assumption | arith }} }}'
            )
            rules.append(f"old{label}")
        digits = ""
        if k > 1:
            self.fields[value] = cells
            digits = f'have digits{pos} "{value} = {little(cells)}" {{ apply packed_little{k} >> assumption }}'
            self.add(f'have fits{pos} "{value} < WORD" {{ {digits} arith }}')
            rules.append(f"digits{pos}")
        access = f'"r 0" "r 0 + {at}" "{value}" "p + {pos + 4}"'
        if indexed:
            self.add(
                f'apply step_load_far "{sz}" "1" "{k}" "{t}" "{n}" "{slot}" "3" "0" "{at}" "{at}" {access}'
            )
        else:
            self.add(f'apply step_load_near "{sz}" "1" "{k}" "{t}" "{n}" "{at}" {access}')
        self.add("  { assumption } { simp [put_apply] } { arith } { simp [pow2_num] }")
        if indexed:
            self.add(
                "  { apply read_register >> { arith | { simp [put_apply] } } } { simp [aext_def, alim_def, WORD_def, pow2_num] }"
            )
        self.add(
            '  { apply wadd_small >> arith } { arith } { apply narrow_read "R" "r 0" "r 1" >> { assumption | arith } } { arith } { arith }'
        )
        spread = f"spread{k}" if k > 1 else "load_byte"
        self.add(f"  {{ {digits} rewrite [aldv_def, {spread}, {', '.join(rules)}]; simp }} {{ arith }} {{ assumption }}")
        self.word[t] = value

    def reverse(self, pos, i):
        sf, op, d, n = i.args
        x = self.word[n]
        cells = self.fields.get(x)
        if not cells or REV[sf, op] != len(cells):
            raise ValueError(f"expected a matching packed read before byte {pos}")
        k = len(cells)
        y = packed(cells, True)
        normal = f'have little{pos} "{x} = {little(cells)}" {{ apply packed_little{k} >> assumption }}'
        flipped = f'have big{pos} "{y} = {little(cells[::-1])}" {{ apply packed_big{k} >> assumption }}'
        self.add(f'have fits{pos} "{y} < WORD" {{ {flipped} arith }}')
        self.add(
            f'apply field_reverse{k} "{d}" "{n}" "{x}" "{y}" "p + {pos + 4}" {{ assumption }} {{ arith }} {{ arith }} {{ simp [put_apply] }}'
        )
        self.add(f"  {{ {normal} {flipped} rewrite [little{pos}, big{pos}]; apply packed_flip_{k} >> assumption }} {{ assumption }}")
        self.word[d] = y

    def constant(self, pos, i):
        sf, op, d, lane, k = i.args
        mask = (1 << (64 if sf else 32)) - 1
        shift = 16 * lane
        value = k << shift
        if op == 3:
            if not self.word[d].isdecimal():
                raise ValueError(f"MOVK needs a known prior constant at byte {pos}")
            old = int(self.word[d])
            value |= old & mask & ~(65535 << shift)
            self.add(
                f'apply step_insert "{sf}" "{lane}" "{k}" "{old & mask}" "{d}" "{value}" "p + {pos + 4}"'
            )
            self.add(
                f'  {{ assumption }} {{ arith }} {{ apply take_reg "{sf}" "{d}" "{old}" >> {{ simp [put_apply, alim_def, WORD_def] | arith }} }}'
            )
            self.add("  { simp [ains_def, afield_def, alim_def, WORD_def, pow2_num] } { assumption }")
        else:
            if op == 0:
                value ^= mask
            self.add(
                f'apply step_const "{sf}" "{op}" "{lane}" "{k}" "{d}" "{value}" "p + {pos + 4}"'
            )
            self.add("  { assumption } { arith } { simp [anot_def, alim_def, WORD_def, pow2_num] } { assumption }")
        self.word[d] = str(value)

    def operand(self, n):
        if n == 31:
            return "0", "{ apply take_none }"
        read = "{ apply read_register { arith } { simp [put_apply] } " + WORD_BOUND + " }"
        return self.word[n], read

    def flags(self, x, y):
        self.z = f"{x} = {y}"
        self.c = f"{y} <= {x}"
        self.hi = f"{y} < {x}"
        if x.isdecimal() and y.isdecimal():
            self.decisions[self.z] = int(x) == int(y)
            self.decisions[self.c] = int(y) <= int(x)
            self.decisions[self.hi] = int(y) < int(x)

    def compare(self, pos, i):
        if i.op == "Cmp":
            n, m = i.args
            x, y = self.word[n], self.word[m]
            self.add(
                f'apply compare_register "{n}" "{m}" "{x}" "{y}" "p + {pos + 4}" {{ assumption }} {{ simp [put_apply] }} {{ simp [put_apply] }} {{ assumption }}; intro'
            )
        else:
            n, m = i.args[5:7]
            x, left = self.operand(n)
            y, right = self.operand(m)
            self.add(
                f'apply step_compare "1" "0" "{n}" "{m}" "0" "{x}" "{y}" "{y}" "p + {pos + 4}"'
            )
            self.add(f"  {{ assumption }} {left} {right}")
            self.add(f"  {{ apply plain_shift; {WORD_BOUND} }}")
            self.add(f"  {{ simp [alim_def]; {WORD_BOUND} }}" * 2)
            self.add("  { assumption }; intro")
        self.flags(x, y)

    def choices(self, condition):
        if condition in self.decisions:
            yield self, self.decisions[condition]
            return
        self.add(f'cases "{condition}"')
        for yes in (True, False):
            self.add("{")
            path = copy.copy(self)
            path.word = Registers(self.word)
            path.saved = self.saved.copy()
            path.path = self.path.copy()
            path.decisions = self.decisions | {condition: yes}
            yield path, yes
            self.add("}")

    def shift(self, pos, i):
        _, _, d, n, power, top = i.args
        x, read = self.operand(n)
        y, kept = self.operand(d)
        value = f"DIV ({x}) {1 << power}"
        self.add(
            f'have shift{pos} "!x y. x < 18446744073709551616 ==> MOD (abfm 1 2 {power} {top} y x) (alim 1) = DIV x {1 << power}"'
        )
        self.add(
            "  { intro; simp [abfm_def, abfk_def, abfsrc_def, abfpos_def, afield_def, ains_def, abits_def, alim_def, WORD_def, pow2_num, pow2_def]; arith }"
        )
        self.add(
            f'apply code_part "1" "2" "{n}" "{power}" "{top}" "{x}" "{y}" "{d}" "{value}" "p + {pos + 4}"'
        )
        self.add(
            f"  {{ assumption }} {{ arith }} {read} {kept} {{ apply shift{pos}; arith }} {{ assumption }}"
        )
        self.word[d] = value

    def select(self, pos, i):
        if i.op != "Csel":
            cond = self.z if i.op == "CsetEq" else self.c
            if cond is None:
                raise ValueError(f"expected a comparison at byte {pos}")
            self.add(f'apply enter "{i.term}" {{ assumption }}; rewrite [go_def, next{pos}]')
            for path, match in self.choices(cond):
                path.word[i.args[0]] = str(int(match == (i.op == "CsetEq")))
                value = "T" if match else "F"
                self.add(f'have bit{pos} "({cond}) = {value}" {{ simp }}')
                self.add(f"rewrite [bit{pos}, select_yes, select_no]")
                path.walk(pos + 4)
            return
        _, _, increment, d, n, m, k = i.args
        if d == 31:
            self.add(
                f'apply enter "{i.term}" {{ assumption }}; rewrite [go_def, ago_def, aput_def, reflexive, select_yes, next{pos}]'
            )
            self.walk(pos + 4)
            return
        condition = {0: self.z, 2: self.c, 8: self.hi}.get(k & ~1)
        if condition is None:
            raise ValueError(f"expected a preceding comparison at byte {pos}")
        flags = "rewrite [unsigned_flags]; simp" if k in (8, 9) else "simp [aholds_def]"
        x, left = self.operand(n)
        y, right = self.operand(m)
        for path, matched in self.choices(condition):
            first = matched == (k % 2 == 0)
            value = x if first else "1" if increment else y
            rule = "pick_first" if first else "pick_second"
            keep = "apply keep_word" if first else "apply second_same; simp [alim_def]"
            if increment and not first:
                keep = "simp [acs_def, alim_def, WORD_def]"
            self.add(
                f'apply step_pick "1" "0" "{increment}" "{n}" "{m}" "{x}" "{y}" "{k}" "{d}" "{value}" "p + {pos + 4}"'
            )
            self.add(f"  {{ assumption }} {{ arith }} {left} {right}")
            self.add(
                f"  {{ apply {rule} {{ {flags} }} {{ {keep}; {WORD_BOUND} }} }} {{ assumption }}"
            )
            path.word[d] = value
            path.walk(pos + 4)

    def branch(self, pos, i):
        off = i.args[-1]
        if i.op == "Bcond" and i.args[0] in (8, 9):
            if self.hi is None:
                raise ValueError(f"expected a preceding comparison at byte {pos}")
            for path, higher in self.choices(self.hi):
                take = higher == (i.args[0] == 8)
                target = pos + (off if take else 4)
                value = "T" if take else "F"
                self.add(
                    f'apply step_cond "{i.args[0]}" "{value}" "{off}" "p + {target}" {{ assumption }}'
                )
                self.add("  { rewrite [unsigned_flags]; simp } { simp; apply wadd_small >> arith }")
                path.walk(target)
            return
        positive = i.op in ("Bhs", "Bcond")
        condition = self.z if i.op in ("Bne", "Bcond") else self.c
        if condition is None:
            raise ValueError(f"expected a preceding comparison at byte {pos}")
        self.add(f'apply enter "{i.term}" {{ assumption }}')
        for path, taken in self.choices(condition):
            target = pos + (off if positive == taken else 4)
            choice = "yes" if taken else "no"
            value = "T" if taken else "F"
            self.add(f'have flag{pos} "({condition}) = {value}" {{ simp }}')
            self.add(
                f'  have go{pos} "WADD (p + {pos}) {target - pos} = p + {target}" {{ apply wadd_small >> arith }}'
            )
            rules = "go_def, ago_def, equal_branch" if i.op == "Bcond" else "go_def"
            self.add(f"  rewrite [{rules}, flag{pos}, select_{choice}, go{pos}]")
            path.walk(target)

    def arithmetic(self, pos, i):
        d, n, m = i.args
        x, y = self.word[n], self.word[m]
        rule, op = ("route_subtract", "DIFF") if i.op == "Sub" else ("route_divide", "DIV")
        self.add(f'apply {rule} "{d}" "{n}" "{m}" "{x}" "{y}" "p + {pos + 4}"')
        self.add("  { assumption } { simp [put_apply] } { simp [put_apply] } { assumption } { arith }")
        if i.op == "Sub":
            self.add("  " + WORD_BOUND)
        self.word[d] = f"{op} ({x}) ({y})"

    def zero_branch(self, pos, i):
        n, off = i.args[-2:]
        x = self.word[n]
        empty = i.op == "Cbz"
        if x.isdecimal():
            self.decisions[f"{x} = 0"] = int(x) == 0
        for path, zero in self.choices(f"{x} = 0"):
            target = pos + (off if zero == empty else 4)
            rule = "empty_test" if empty else "filled_test"
            self.add(f'apply {rule} "{n}" "{x}" "p + {target}" "{off}" {{ assumption }}')
            if not empty:
                self.add("  { arith }")
            self.add("  { simp [put_apply] }")
            if not empty:
                self.add("  " + WORD_BOUND)
            self.add("  { simp; apply wadd_small >> arith }")
            path.walk(target)

    def guard(self, pos, i):
        _, _, _, _, d, n, m, _ = i.args
        compare = self.inst[pos + 4]
        branch = self.inst[pos + 8]
        if compare.op != "Ccmp" or compare.args[3] != d or branch.op != "Blo":
            raise ValueError("unsupported guard sequence")
        k = compare.args[4]
        (off,) = branch.args
        x, y = self.word[n], self.word[m]
        if self.protected:
            for q in (pos + 4, pos + 8):
                self.add(
                    f'have quiet{q} "hushed f (p + {q}) = {self.inst[q].term}" {{ apply hushed_is {{ assumption }} {{ simp [keeps_sp_def, akeeps_sp_def] }} }}'
                )
        self.add(
            f'apply checked_length "{d}" "{n}" "{m}" "{x}" "{y}" "{k}" "{off}" "p + {pos + 4}" "p + {pos + 8}" "p + {pos + 12}"'
        )
        self.add(
            "  { assumption } { assumption } { assumption } { assumption } { apply wadd_small >> arith } { apply wadd_small >> arith }"
        )
        self.add(
            "  { arith } { arith } { arith } { simp [put_apply] } { simp [put_apply] } { arith } { arith } { arith }"
        )
        self.add("intro")
        self.word[d] = f"DIFF ({x}) ({y})"
        self.z = self.c = self.hi = None
        self.path.update([pos + 4, pos + 8])

    def walk(self, pos, *, stop=None):
        while pos != stop:
            if pos not in self.inst:
                raise ValueError(
                    f"execution leaves the submitted interval at byte {pos}"
                )
            if pos in self.path:
                raise ValueError("cyclic path")
            self.path.add(pos)
            i = self.inst[pos]
            if i.op == "Undefined":
                self.add("arith")
                return
            self.add(
                f'have next{pos} "WADD (p + {pos}) 4 = p + {pos + 4}" {{ apply wadd_small >> arith }}'
                if pos
                else 'have next0 "WADD p 4 = p + 4" { apply wadd_small >> arith }'
            )
            if self.protected and i.op not in ("Subsp", "Addsp"):
                self.add(
                    f'have quiet{pos} "hushed f {pc(pos)} = {i.term}" {{ apply hushed_is {{ assumption }} {{ simp [keeps_sp_def, akeeps_sp_def] }} }}'
                )
            if self.protected and i.op == "Subsp" and pos != self.entry:
                self.add(
                    f'apply protected_late "{self.room}" "{self.b}" "r 31" "p + {pos + 4}"'
                )
                self.add(
                    "  { assumption } { assumption } { simp [put_apply] } { assumption } { assumption } { arith } { assumption } { assumption } { assumption }; intro"
                )
                self.store = "m"
                self.word[31] = self.b
            elif self.protected and i.op == "Subsp":
                self.add(
                    f'apply protected_lower "{self.room}" "{self.b}" "p + {pos + 4}" {{ assumption }} {{ assumption }} {{ assumption }} {{ assumption }} {{ arith }} {{ assumption }} {{ assumption }} {{ assumption }}; intro'
                )
                self.store = "m"
                self.word[31] = self.b
            elif self.protected and i.op == "Addsp":
                self.add(
                    f'apply protected_raise "{self.room}" "{self.b}" "p + {pos + 4}" {{ assumption }} {{ assumption }} {{ simp [put_apply] }} {{ arith }} {{ arith }}'
                )
                self.word[31] = "r 31"
            elif i.op == "Subsp":
                self.add(
                    f'apply transfer_lower "{self.room}" "{self.b}" "p + {pos + 4}" {{ assumption }} {{ assumption }} {{ simp [put_apply]; arith }} {{ simp [put_apply]; arith }}'
                )
                self.word[31] = self.b
            elif i.op == "Addsp":
                self.add(
                    f'apply transfer_raise "{self.room}" "{self.b}" "p + {pos + 4}" {{ assumption }} {{ assumption }} {{ simp [put_apply] }} {{ arith }}'
                )
                self.word[31] = "r 31"
            elif i.op == "Ldp" and i.args[4] == 31:
                self.stack(pos, i)
            elif i.op == "Spadd":
                d, off = i.args
                self.word[d] = f"WADD ({self.word[31]}) {off}"
                self.add(
                    f'apply enter "{i.term}" {{ assumption }}; rewrite [go_def, next{pos}]'
                )
            elif i.op in ("Bl", "Branch"):
                (d,) = i.args
                target = (pos + d) % (1 << 64)
                if i.op == "Bl":
                    if target != self.callee:
                        raise ValueError(f"call at byte {pos} misses the selected helper")
                    self.framed()
                    self.word[30] = f"p + {pos + 4}"
                    self.add(
                        f'apply transfer_call "{d}" "p + {pos + 4}" "{pc(target)}" {{ assumption }} {{ assumption }}'
                    )
                else:
                    self.add(f'apply transfer_branch "{d}" "{pc(target)}" {{ assumption }}')
                if target > pos:
                    self.add("  { apply wadd_small >> arith }")
                else:
                    self.add(
                        f'  {{ unfold [WADD_def]; apply arith_mod "{pc(pos)} + {d}" "WORD" "1" "{pc(target)}" >> arith }}'
                    )
                pos = target
                continue
            elif i.op == "Addi":
                d, n, k = i.args
                x = self.word[n]
                value = f"({x}) + {k}"
                self.add(
                    f'apply step_plus "{d}" "{n}" "{k}" "{x}" "{value}" "p + {pos + 4}"'
                )
                self.add("  { assumption } { simp [put_apply] } { apply wadd_small >> arith } { assumption }")
                self.word[d] = value
            elif i.op == "Bfm" and i.args[-2]:
                self.shift(pos, i)
            elif i.op == "Bfm":
                _, _, d, n, _, top = i.args
                x = self.word[n]
                self.add(
                    f'apply narrow_word "{d}" "{n}" "{top}" "{1 << (top + 1)}" "{x}" "p + {pos + 4}"'
                )
                self.add(
                    f"  {{ assumption }} {{ arith }} {{ arith }} {{ simp [put_apply] }} {WORD_BOUND} {{ arith }} {{ simp [pow2_num] }} {{ assumption }}"
                )
                self.word[d] = x
            elif i.op == "Mov":
                d, n = i.args
                self.word[d] = self.word[n]
                self.add(
                    f'apply copy_word "{d}" "{n}" "{self.word[n]}" "p + {pos + 4}" {{ assumption }} {{ simp [put_apply] }} {{ assumption }}'
                )
            elif i.op == "Movw":
                self.constant(pos, i)
            elif i.op == "Cmp" or i.op == "AddR" and i.args[4] == 31:
                self.compare(pos, i)
            elif i.op in ("Csel", "CsetLo", "CsetEq"):
                self.select(pos, i)
                return
            elif i.op == "Movz":
                d, x = i.args
                self.word[d] = str(x)
                self.add(
                    f'apply enter "{i.term}" {{ assumption }}; rewrite [go_def, next{pos}]'
                )
            elif i.op == "AddI":
                n, k = i.args[-2:]
                x = self.word[n]
                self.flags(x, str(k))
                self.add(
                    f'apply compare_small "{k}" "{n}" "{x}" "p + {pos + 4}" {{ assumption }} {{ simp [put_apply] }} {{ arith }} {{ arith }} {{ assumption }}; intro'
                )
            elif i.op in ("Bhs", "Blo", "Bne", "Bcond"):
                self.branch(pos, i)
                return
            elif i.op in ("Udiv", "Sub"):
                self.arithmetic(pos, i)
            elif i.op in ("Cbr", "Cbz"):
                self.zero_branch(pos, i)
                return
            elif i.op in ("Ldst", "Ldsr", "Ldp"):
                self.load(pos, i)
            elif i.op == "Dp1":
                self.reverse(pos, i)
            elif i.op == "AddR":
                self.guard(pos, i)
                pos += 12
                continue
            elif i.op == "LogI":
                self.mask(pos, i)
            elif i.op == "Ret":
                if self.word[30] == "r 30":
                    self.end()
                    return
                self.add(
                    f'apply return_home "{self.word[30]}" {{ assumption }} {{ simp [put_apply] }}'
                )
                pos = int(self.word[30].split()[-1])
                continue
            else:
                raise ValueError(i.term)
            pos += 4

    def decode(self):
        return decoded("emitted", self.code, self.data)

    def script(self):
        ordinary = self.section()
        calm = Proof(self.data, self.entry, self.room, self.effect, self.callee)
        calm.protected = True
        body = calm.section()
        room = self.room
        entry = f"p + {self.entry}" if self.entry else "p"
        statements = (
            'apply promised_top "18" "wanted" "r" "h" >> { assumption | arith }'
        )
        if self.effect == "shown":
            statements = r"""have answer "shown r h t" { assumption }
      unfold_at answer [shown_def]
      apply promised_top "18" "(\r h v m. T)" "r" "h"
      { unfold [promises_def]; exists "v" "m"; split >> { assumption | simp } }
      { arith }"""
        return (
            ordinary
            + body
            + rf"""
theorem guarded_retained: guarded emitted
proof
  unfold [guarded_def]; intro
  have input "asked R W r h" {{ assumption }}; unfold_at input [asked_def]
  apply guarded_inside "{room}" "emitted" "{self.effect} r h" "R" "W" "r" "z" "c" "p" "{entry}" "h" "nf" "vf" "lo" "g" "k"
    {{ rewrite [emitted_size]
      apply protected_body {{ assumption }} {{ assumption }} {{ simp_at h3 [emitted_size]; assumption }}
      apply installed_within
        {{ apply emitted_decoded >> assumption }}
        {{ arith }}
        {{ unfold [size_def]; arith }} }}
    {{ intro; {statements} }}
    {{ assumption }} {{ assumption }} {{ assumption }} {{ assumption }} {{ assumption }} {{ assumption }} {{ assumption }} {{ assumption }} {{ assumption }} {{ assumption }} {{ assumption }}
qed

theorem checked_retained: retained emitted
proof
  unfold [retained_def]
  split
  {{ unfold [viable_def]
    exists "(\i. if i = 31 then {room} else 0)" "(\x. 0)"
    unfold [asked_def, permits_def, ordinary_def, separate_def]
    simp [WORD_def]; conjs >> {{ intro; {{ arith | {{ have ne "~(i = 31)" {{ arith }}; simp }} }} }} }}
  split {{ apply ordinary_retained }} {{ apply guarded_retained }}
qed
"""
        )

    def section(self, *, span=None):
        layout = f"installed ({self.code}) f p" if span is None else "in_place f p"
        setup = "installed_def, add_assoc" if span is None else "in_place_def, caller_steps_def, leaf_steps_def, installed_def, add_assoc"
        relation = "returns f R W"
        name = "direct_body"
        if self.protected:
            name = "protected_body"
            relation = f"calms (byte_in ({self.b}) {self.room}) f (off_stack R ({self.b}) (r 31)) (off_stack W ({self.b}) (r 31))"
        self.lines = [
            f"""theorem {name}: !f R W (r:num -> num) z c p (h:num -> num) nf vf.
    asked R W r h ==> (!i. i < 31 ==> r i < WORD) ==> p + {span or len(self.data)} < WORD ==>
    {layout} ==>
    {relation} (Mach r z c {pc(self.entry)} h nf vf) ({self.effect} r h)
proof
  intro; unfold_at h1 [asked_def]; unfold_at h4 [{setup}]"""
        ]
        self.add('have width "WORD = 18446744073709551616" { rewrite [WORD_def] }')
        self.add(
            f'have full "r 31 = {self.room} + {self.b}" {{ apply diff_spec; assumption }}'
        )
        self.add(f'have topped "r 31 = {self.b} + {self.room}" {{ arith }}')
        self.add(
            f'have floor "MOD ({self.b}) 16 = 0" {{ apply stack_floor "{self.b}" "{self.room // 16}" "r 31" >> {{ assumption | arith }} }}'
        )
        for reg in self.registers:
            self.add(f'have reg{reg} "r {reg} < WORD" {{ apply h2; arith }}')
        if self.effect == "shown" and any(
            i.op in ("Ldst", "Ldsr") for i in self.inst.values()
        ):
            self.add(
                'have limit "r 0 + r 1 < WORD" { have area "ordinary (r 0) (r 1) h" { assumption }; unfold_at area [ordinary_def]; assumption }'
            )
        if self.protected and self.inst[self.entry].op != "Subsp":
            self.add("apply calms_lift")
        self.walk(self.entry)
        if self.protected or span is not None:
            return "\n".join(self.lines) + "\nqed\n"
        self.lines.append("""qed

theorem ordinary_retained: direct emitted
proof
  unfold [direct_def]; intro
  apply from_returns { assumption }
  rewrite [emitted_size]
  apply direct_body { assumption } { assumption } { simp_at h3 [emitted_size]; assumption }
  apply installed_within
    { apply emitted_decoded >> assumption }
    { arith }
    { unfold [size_def]; arith }
qed
""")
        return "\n".join(self.lines)
