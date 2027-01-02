from dataclasses import dataclass
import re
import struct

from author.pipeline import RULES
from author.prologue import Prologue, decode_entry, frame_size
from author.retained_code import Instruction
from author.transfer import sequence
from author.window import Site
from verify import Rejected


def record_size(kind):
    match = re.fullmatch(r"&\[u(8|16|32|64); ([1-9][0-9]*)\]", kind)
    if match:
        bits, count = map(int, match.groups())
        return bits // 8, count
    if kind.startswith("&"):
        raise Rejected("a decision from entry needs fixed-size input views")
    return 0, 0


@dataclass(frozen=True)
class ElementAt:
    base: int
    length: int
    index: int
    width: int

    @property
    def size(self):
        if self.width == 1:
            return f"r {self.length}"
        return f"r {self.length} * {self.width}"

    def value(self, memory):
        return self.load(memory, f"r {self.base}", f"r {self.index}")

    def load(self, memory, base, index):
        if self.width == 1:
            return f"{memory} ({base} + {index})"
        return f"load {self.width} {memory} ({base} + {index} * {self.width})"

    @property
    def mapping(self):
        return {"read": f"u{8 * self.width}", "base": self.base, "length": self.length, "index": self.index}

    @property
    def regs(self):
        return self.base, self.length, self.index

    @classmethod
    def parse(cls, value):
        if isinstance(value, dict):
            widths = {"u8": 1, "u16": 2, "u32": 4, "u64": 8}
            if (set(value) != {"read", "base", "length", "index"}
                    or not isinstance(value["read"], str) or value["read"] not in widths):
                raise Rejected("name the base, length and index registers of a u8, u16, u32 or u64 read")
            return cls(value["base"], value["length"], value["index"], widths[value["read"]])
        return value


@dataclass(frozen=True)
class IndexedLoad:
    width: int
    dest: int
    base: int
    index: int

    @property
    def args(self):
        return self.dest, self.base, self.index

    @property
    def term(self):
        if self.width == 1:
            return Instruction("Ldrb", *self.args).term
        if self.width == 8:
            return Instruction("Ldrq", *self.args).term
        return Instruction("Ldsr", self.width.bit_length() - 1, 1, *self.args, 3, 1, ext=True).term


def value_at(origin, memory="h"):
    if isinstance(origin, ElementAt):
        return origin.value(memory)
    return f"r {origin}"


def guard_at(data, at, first):
    branch = decode_entry(struct.unpack_from("<I", data, at + 4)[0])
    if first.op == "AddI":
        if ((branch.op == "Bne" and at + 8 == len(data))
                or (branch.op == "Bcond" and branch.args == (0, len(data) - at - 4))):
            return first, branch
    if first.op == "Cmp" and at + 12 <= len(data):
        if ((branch.op == "Bhs" and at + 12 == len(data))
                or (branch.op == "Blo" and branch.args[0] == len(data) - at - 8)):
            word, = struct.unpack_from("<I", data, len(data) - 4)
            dest, base, index = word & 31, word >> 5 & 31, word >> 16 & 31
            widths = {0x38606800: 1, 0x78607800: 2, 0xB8607800: 4, 0xF8607800: 8}
            width = widths.get(word & 0xFFE0FC00)
            if width and first.args[0] == index and dest < 30 and base != 31 and index != 31:
                return first, branch, IndexedLoad(width, dest, base, index)
    raise Rejected("expected an argument guard or a bounds check before an indexed read")


def prefix(site):
    data = site.image[:site.offset]
    guard = ()
    room = 0
    try:
        for at in range(0, len(data), 4):
            first = decode_entry(struct.unpack_from("<I", data, at)[0])
            if not at and first.op == "Subsp":
                room = frame_size(data)
            elif first.op in ("Cmp", "AddI") and at + 8 <= len(data):
                guard = guard_at(data, at, first)
                data = data[:at]
                break
            elif not room and (first.op != "Mov" or first.args[0] >= 30 or first.args[1] == 31):
                raise Rejected("only register moves may precede a frameless guard")
        if not room and not guard:
            raise Rejected("expected a guard at a frameless entry")
        setup = Prologue.read(data, room)
    except ValueError as e:
        raise Rejected(str(e)) from None
    registers = {i: i for i in range(8)}
    for op in setup.ops:
        if op.op == "Mov":
            d, n = op.args
            if n in registers:
                registers[d] = registers[n]
            else:
                registers.pop(d, None)
        elif op.op in ("Spadd", "Addi"):
            registers.pop(op.args[0], None)
    return setup, registers, guard


def arguments(regs):
    value = "r"
    for i, n in enumerate(regs):
        value = f"(UPDATE {value} {i} ({value_at(n)}))"
    return value


@dataclass(frozen=True, kw_only=True)
class Entered(Site):
    frame: int
    origins: tuple
    layout: tuple
    guard: tuple
    bounds: tuple
    predicate = "entered"

    @property
    def mapping(self):
        values = [v.mapping if isinstance(v, ElementAt) else v for v in self.origins]
        row = {"inputs": values, "frame": self.frame}
        if self.guard:
            n, value = self.guard
            row["equals"] = {f"x{n}": value}
        if self.bounds:
            row["check"], row["outside"] = self.bounds
        return row

    @property
    def read(self):
        return next((n for n in self.origins if isinstance(n, ElementAt)), None)

    @property
    def arguments(self):
        return "entry_arguments r h" if self.read else "entry_arguments r"

    @staticmethod
    def require_decision(site):
        if site.predicate != "sliced" or not site.decision or len(site.offsets) != 1:
            raise Rejected("select a single decision for a proof from entry")
        if site.offset not in range(4, 257, 4):
            raise Rejected("select a decision preceded by up to 256 bytes of setup")

    @classmethod
    def trace(cls, site, page):
        cls.require_decision(site)
        setup, registers, guard = prefix(site)
        if len(guard) == 3:
            (_, length), _, (dest, base, index) = [op.args for op in guard]
            if not all(n in registers for n in (base, length, index)):
                raise Rejected("cannot trace the indexed read to the slice and index arguments")
            registers[dest] = ElementAt(registers[base], registers[length], registers[index], guard[2].width).mapping
        if not all(n in registers for n in site.inputs):
            raise Rejected("cannot trace a decision input to an argument register")
        args = [registers[n] for n in site.inputs]
        entry = {"inputs": args, "frame": setup.room}
        if len(guard) == 2:
            n, value = guard[0].args[-2:]
            if n not in registers:
                raise Rejected("cannot trace the guard to a caller argument")
            entry["equals"] = {f"x{registers[n]}": value}
        if len(guard) == 3:
            start = len(setup.ops) * 4
            entry["check"] = start
            entry["outside"] = start + (4 + guard[1].args[0] if guard[1].op == "Bhs" else 8)
        return cls.bind(site, page, entry)

    @classmethod
    def bind(cls, site, page, entry):
        cls.require_decision(site)
        keys = {"inputs", "frame"}
        if not isinstance(entry, dict) or entry.keys() not in (keys, keys | {"equals"}, keys | {"check", "outside"}):
            raise Rejected("entry needs inputs and frame")
        regs, frame = entry["inputs"], entry["frame"]
        if not isinstance(regs, list) or len(regs) != len(site.inputs):
            raise Rejected("map each input to a distinct argument register x0 to x7")
        regs = [ElementAt.parse(n) for n in regs]
        reads = [v for v in regs if isinstance(v, ElementAt)]
        if len(reads) > 1 or reads and "equals" in entry:
            raise Rejected("select one guarded entry operation")
        if type(frame) is not int or not 0 <= frame < 4096 or frame % 16:
            raise Rejected("use an aligned frame smaller than 4096 bytes")
        if not frame and not reads and "equals" not in entry:
            raise Rejected("a frameless entry needs a checked read or argument guard")
        bounds = ()
        if reads:
            at, target = entry.get("check"), entry.get("outside")
            if (type(at) is not int or at not in range(4 if frame else 0, site.offset - 11, 4)
                    or type(target) is not int or target not in range(at + 8, len(site.image), 4)
                    or site.offset - 4 <= target < site.offset + site.size):
                raise Rejected("select the bounds check and a separate out-of-range destination")
            bounds = at, target
        elif "check" in entry:
            raise Rejected("bounds checks need an input read")
        arguments = [i for n in regs for i in (n.regs if isinstance(n, ElementAt) else (n,))]
        if any(type(n) is not int or n not in range(8) for n in arguments) or len(set(arguments)) != len(arguments):
            raise Rejected("map each input to a distinct argument register x0 to x7")
        for origin, (_, kind) in zip(regs, page.parameters):
            if isinstance(origin, ElementAt) and kind not in ("usize", "u64"):
                raise Rejected("an indexed read must supply a usize or u64 input")
        guard = ()
        if "equals" in entry:
            equal = entry["equals"]
            if not isinstance(equal, dict) or len(equal) != 1 or not re.fullmatch("x[0-7]", next(iter(equal))):
                raise Rejected("name one argument register in equals")
            reg, value = next(iter(equal.items()))
            n = int(reg[1])
            if type(value) is not int or value not in range(4096) or n in regs:
                raise Rejected("compare a separate argument register to an unsigned 12-bit integer")
            guard = (n, value)
        layout = tuple(record_size(kind) for _, kind in page.parameters)
        if sum(count for _, count in layout) > 64:
            raise Rejected("use at most 64 fixed input elements at entry")
        return cls(**vars(site), origins=tuple(regs), frame=frame, layout=layout, guard=guard, bounds=bounds)

    def records(self):
        for i, (width, count) in enumerate(self.layout):
            if count:
                yield i, self.origins[i], width, width * count

    def statement(self, compiler, text):
        local, check = super().statement(compiler, text)
        source = local + (RULES / "confined.thy").read_bytes() + self.law().encode("ascii")

        def submit(prover, model, policy, package):
            parts = check(prover, model, policy, package)
            code = self.proof().encode("ascii")
            rules = [(RULES / (name + ".thy")).read_bytes() for name in ("run_frame", "entry")]
            result, _ = prover.build("entry", [*model, policy, *parts], [*rules, code], "checked_entry")
            return *parts, result

        return source, submit

    def outside_law(self):
        start, target = self.bounds
        _, count, index = self.read.regs
        return rf"""
define entry_stack image W (r:num -> num) p h lo =
  aligned p /\ loaded image h p /\ p + extent image < WORD /\
  untouched W p (p + extent image) /\ r 31 = lo + {self.frame} /\ r 31 < WORD /\
  MOD lo 16 = 0 /\ permits W lo {self.frame};

define entry_missed image =
  (?W r p h lo. entry_stack image W r p h lo /\ r {count} <= r {index} /\ r {index} < WORD) /\
  (!R W (r:num -> num) z c p (h:num -> num) nf vf lo.
    entry_stack image W r p h lo ==> r {count} <= r {index} ==> r {index} < WORD ==>
    ?u m a l d e.
      confined p (p + {start + 8}) R W (Mach r z c p h nf vf) (Mach u a l (p + {target}) m d e) /\
      framed (byte_in lo {self.frame}) h m /\ u 31 = lo /\ u 30 = r 30);
"""

    def law(self):
        lo = self.offset
        stack = self.frame
        outside = self.outside_law() if self.read else ""
        miss = "entry_missed image /\\\n  " if self.read else ""
        parameter = " (h:num -> num)" if self.read else ""
        access = "".join(f"separate lo {stack} (r {reg}) {n} /\\\n  " for _, reg, _, n in self.records())
        if self.read:
            base, count, pos = self.read.regs
            access += (f"r {pos} < r {count} /\\\n  separate lo {stack} (r {base}) ({self.read.size}) /\\\n  "
                       f"ordinary (r {base}) ({self.read.size}) h /\\\n  permits R (r {base}) ({self.read.size}) /\\\n  ")
        if self.guard:
            access += f"r {self.guard[0]} = {self.guard[1]} /\\\n  "
        links = " /\\ ".join(f"u {i} = {value_at(j, 'm')}" for i, j in zip(self.inputs, self.origins))
        fetch = f"within (p + {lo}) (p + {lo} + {self.size}) (fetch m)"
        if min(self.decision) < self.size:
            fetch = f"cut_fetch (p + {lo} + {min(self.decision)}) ({fetch})"
        return rf"""
{outside}define entry_arguments (r:num -> num){parameter} = {arguments(self.origins)};

define entry_ready image R W (r:num -> num) p h lo =
  aligned p /\ loaded image h p /\ p + extent image < WORD /\
  untouched W p (p + extent image) /\ r 31 = lo + {stack} /\ r 31 < WORD /\
  MOD lo 16 = 0 /\ permits W lo {stack} /\
  {access}admitted R W ({self.arguments}) h;

define entry_links (r:num -> num) lo (u:num -> num) (m:num -> num) =
  u 31 = lo /\ u 30 = r 30 /\ {links};

define entered image =
  sliced image /\
  {miss}(?R W r p h lo. entry_ready image R W r p h lo) /\
  (!R W (r:num -> num) z c p (h:num -> num) nf vf lo.
    entry_ready image R W r p h lo ==>
    ?u m a b d e t.
      confined p (p + {lo}) R W (Mach r z c p h nf vf) (Mach u a b (p + {lo}) m d e) /\
      framed (byte_in lo {stack}) h m /\ entry_links r lo u m /\
      admitted R W (input_registers u) m /\
      reaches ({fetch}) R W (Mach u a b (p + {lo}) m d e) t /\
      runs R W (Mach r z c p h nf vf) t /\
      (?v. window_at t (p + {lo}) (input_registers u) m v /\ agreed ({self.arguments}) h v h));
"""

    def setup_proof(self, setup, guard, words):
        end = len(setup.ops) * 4
        stack = self.frame
        condition = ""
        ready = "entry_stack containing W" if self.read else "entry_ready containing R W"
        unfold = "entry_stack_def" if self.read else "entry_ready_def"
        initial = "entry_links r lo u m"
        if len(guard) == 3 and self.read:
            (_, length), _, (out, base, index) = [op.args for op in guard]
            if guard[2].width != self.read.width:
                raise Rejected("the element width must match the indexed load")
            links = ["u 31 = lo", "u 30 = r 30"]
            for reg, origin in zip(self.inputs, self.origins):
                if isinstance(origin, ElementAt):
                    if reg != out:
                        raise Rejected("the selected input must receive the indexed read")
                    links.extend(f"u {i} = r {j}" for i, j in zip((base, length, index), origin.regs))
                else:
                    links.append(f"u {reg} = r {origin}")
            initial = " /\\ ".join(links)
        elif len(guard) == 3 or self.read:
            raise Rejected("the entry mapping and the indexed read must agree")
        elif guard:
            reg, value = guard[0].args[-2:]
            condition = f" /\\ u {reg} = {value}"
        steps = "\n".join(setup.steps(0)) if setup.ops else "  simp"
        return rf"""
theorem entry_instructions: !h p.
  aligned p /\ loaded before_span h p ==> installed ({words}) (fetch h) p
proof
  unfold [before_span_def]
  repeat {{ apply load_word {{ compute [understood_def, names18_def, names18_in_def, names18_at_def, decode_def, reg_def, sext_def, word_def] }} }}
  intro; simp [installed_def]
qed

theorem entry_installed: !h p.
  aligned p ==> loaded containing h p ==> installed ({words}) (fetch h) p
proof
  intro; apply entry_instructions {{ assumption }}
  unfold_at h2 [containing_parts]
  use grouped_load "before_span" "join active_span after_span" "h" "p"; assumption
qed

define entry_staged r lo u m = {initial}{condition};

theorem entry_setup: !R W r z c p h nf vf lo.
  {ready} r p h lo ==>
  ?u m. confined p (p + {end}) R W (Mach r z c p h nf vf) (Mach u z c (p + {end}) m nf vf) /\
        framed (byte_in lo {stack}) h m /\ entry_staged r lo u m
proof
  intro; unfold_at h1 [{unfold}]
  have installed_ "installed ({words}) (fetch h) p" {{ apply entry_installed >> assumption }}
  unfold_at installed_ [installed_def, add_assoc]
  have extent_ "extent containing = {len(self.image)}" {{ apply containing_size }}
  have zone "setup_zone W p (p + {end}) lo {stack}"
  {{ unfold [setup_zone_def]; conjs
    {{ arith }}
    {{ unfold_at h4 [untouched_def]; unfold [untouched_def]; intro; apply h4 "q" >> {{ arith | assumption }} }}
    {{ arith }} {{ assumption }} {{ assumption }} }}
  apply entry_start
{steps}
  apply setup_end; simp [entry_staged_def, entry_links_def, UPDATE_def] >> {{ assumption | arith }}
qed
"""

    def proof(self):
        setup, _, guard = prefix(self)
        if setup.room != self.frame:
            raise Rejected("the selected frame must match the setup at entry")
        instructions = [op.term for op in (*setup.ops, *guard[:2])]
        if len(guard) == 3:
            skipped = self.image[4 * len(instructions):self.offset - 4]
            instructions.extend(f"understood (word {a} {b} {c} {d})" for a, b, c, d in struct.iter_unpack("4B", skipped))
            instructions.append(guard[2].term)
        words = sequence(instructions)
        if self.bounds and self.bounds[0] != len(setup.ops) * 4:
            raise Rejected("the selected bounds check must match the entry code")
        first = self.setup_proof(setup, guard, words)
        arrival = self.arrival(len(setup.ops) * 4, guard, words)
        missed = self.outside_proof(guard, words) if self.bounds else ""
        return first + missed + arrival + self.witness() + self.transport() + self.link_proof()

    def instructions(self, start, guard, words):
        code = rf"""  have intact "loaded containing m p"
  {{ apply run_reload "containing" "h" "p" "W" {{ assumption }} {{ assumption }}
    apply setup_protected "W" "lo" "{self.frame}" >> assumption }}
  have words "installed ({words}) (fetch m) p" {{ apply entry_installed >> assumption }}
  unfold_at words [installed_def, add_assoc]
  have length_ "extent containing = {len(self.image)}" {{ apply containing_size }}
  have code1 "fetch m (p + {start}) = {guard[0].term}" {{ simp >> assumption }}
  have code2 "fetch m (p + {start} + 4) = {guard[1].term}"
  {{ have step "p + {start} + 4 = p + {start+4}" {{ arith }}; rewrite [step]; assumption }}"""
        if len(guard) == 3:
            code += f'\n  have code3 "fetch m (p + {self.offset - 4}) = {guard[2].term}" {{ assumption }}'
        return code

    def outside_proof(self, guard, words):
        start, target = self.bounds
        _, length, pos = self.read.regs
        (index, count), (jump,), _ = [op.args for op in guard]
        path = "left" if guard[1].op == "Bhs" else "right"
        return rf"""
theorem entry_miss_checked: entry_missed containing
proof
  unfold [entry_missed_def]; split
  {{ have size "extent containing <= 16384" {{ rewrite [containing_size]; arith }}
    have space "{self.frame} <= 4096" {{ arith }}
    use entry_example "containing" "{self.frame}"
    exists "byte_in 65536 {self.frame}" "\i. if i = 31 then {65536+self.frame} else 0" "4096" "m" "65536"
    unfold [entry_stack_def]; conjs >> {{ assumption | simp [WORD_def] }} }}
  intro
  use entry_setup "R" "W" "r" "z" "c" "p" "h" "nf" "vf" "lo"
  have staged_ "entry_staged r lo u m" {{ assumption }}
  unfold_at staged_ [entry_staged_def]
  unfold_at h1 [entry_stack_def]
{self.instructions(start, guard, words)}
  have length "u {count} = r {length}" {{ assumption }}
  have index "u {index} = r {pos}" {{ assumption }}
  have tail_ "?a l d e. confined p (p + {start+8}) R W (Mach u z c (p + {start}) m nf vf) (Mach u a l (p + {target}) m d e)"
  {{ apply entry_outside "p" "p + {start}" "p + {target}" "p + {start+8}" "R" "W" "u" "z" "c" "m" "nf" "vf" "{index}" "{count}" "{jump}"
    {{ arith }} {{ arith }} {{ arith }} {{ arith }} {{ rewrite [length, index]; assumption }}
    {{ assumption }} {{ {path}; split {{ assumption }} {{ arith }} }} }}
  cases tail_
  exists "u" "m" "a" "l" "d" "e"; conjs
  {{ apply entry_extend "p" "p + {start}" "R" "W" "Mach r z c p h nf vf" "Mach u z c (p + {start}) m nf vf" >> {{ assumption | arith }} }}
  {{ assumption }} {{ assumption }} {{ assumption }}
qed
"""

    def arrival(self, start, guard, words):
        prepared = ""
        if self.bounds:
            prepared = ('  have stack_only "entry_stack containing W r p h lo"\n'
                        '  { unfold_at h1 [entry_ready_def]; unfold [entry_stack_def]; conjs >> assumption }\n')
        end = self.offset
        proof = '  exists "u" "m" "z" "c" "nf" "vf"; conjs >> assumption'
        if len(guard) == 3:
            (_, length), (jump,), (out, base, index) = [op.args for op in guard]
            source, size, pos = self.read.regs
            value = self.read.load("m", f"u {base}", f"u {index}")
            theorem = "entry_checked_byte"
            extra = ""
            if self.read.width == 8:
                theorem = "entry_checked_quad"
            elif self.read.width > 1:
                theorem = "entry_checked_scaled"
                scale = self.read.width.bit_length() - 1
                extra = (f' "{scale}" "{self.read.width}"\n'
                         '    { simp [pow2_num] } { rewrite [read_limits, WORD_def]; arith }\n'
                         '    { arith } { arith } { arith } { arith } { rewrite [pos, count, addr]; arith }')
            choose = "left" if guard[1].op == "Bhs" else "right"
            proof = rf"""  unfold_at h1 [entry_ready_def]
{self.instructions(start, guard, words)}
  have addr "u {base} = r {source}" {{ assumption }}
  have count "u {length} = r {size}" {{ assumption }}
  have pos "u {index} = r {pos}" {{ assumption }}
  have valid "ordinary (r {source}) ({self.read.size}) m"
  {{ apply entry_visible "lo" "{self.frame}" "r {source}" "{self.read.size}" "h" >> assumption }}
  have tail_ "?a l d e. confined p (p + {end}) R W (Mach u z c (p + {start}) m nf vf) (Mach (UPDATE u {out} ({value})) a l (p + {end}) m d e)"
  {{ apply {theorem} "p" "p + {start}" "p + {end-4}" "p + {end}" "R" "W" "u" "z" "c" "m" "nf" "vf" "{index}" "{length}" "{out}" "{base}" "{jump}"{extra}
    {{ arith }} {{ arith }} {{ arith }} {{ arith }} {{ rewrite [pos, count]; assumption }}
    {{ rewrite [addr, count]; assumption }} {{ rewrite [addr, count]; assumption }}
    {{ assumption }} {{ {choose}; split {{ assumption }} {{ arith }} }} {{ assumption }} }}
  cases tail_
  exists "UPDATE u {out} ({value})" "m" "a" "l" "d" "e"; conjs
  {{ apply entry_extend "p" "p + {start}" "R" "W" "Mach r z c p h nf vf" "Mach u z c (p + {start}) m nf vf" >> {{ assumption | arith }} }}
  {{ assumption }}
  {{ simp [entry_links_def, UPDATE_def, addr, pos] >> assumption }}"""
        elif guard:
            reg, value = guard[0].args[-2:]
            jump = guard[1].args[-1]
            choose = "left" if guard[1].op == "Bne" else "right"
            proof = rf"""  unfold_at h1 [entry_ready_def]
{self.instructions(start, guard, words)}
  have tail_ "?a l d e. confined p (p + {end}) R W (Mach u z c (p + {start}) m nf vf) (Mach u a l (p + {end}) m d e)"
  {{ apply entry_equal "p" "p + {start}" "p + {end}" "R" "W" "u" "z" "c" "m" "nf" "vf" "{reg}" "{value}" "{jump}"
    {{ arith }} {{ arith }} {{ arith }} {{ arith }} {{ assumption }} {{ assumption }}
    {{ {choose}; split {{ assumption }} {{ arith }} }} }}
  cases tail_
  exists "u" "m" "a" "l" "d" "e"; conjs
  {{ apply entry_extend "p" "p + {start}" "R" "W" "Mach r z c p h nf vf" "Mach u z c (p + {start}) m nf vf" >> {{ assumption | arith }} }}
  {{ assumption }} {{ assumption }}"""
        return rf"""
theorem entry_arrival: !R W r z c p h nf vf lo.
  entry_ready containing R W r p h lo ==>
  ?u m z1 c1 nf1 vf1. confined p (p + {end}) R W (Mach r z c p h nf vf) (Mach u z1 c1 (p + {end}) m nf1 vf1) /\
        framed (byte_in lo {self.frame}) h m /\ entry_links r lo u m
proof
  intro
{prepared}  use entry_setup "R" "W" "r" "z" "c" "p" "h" "nf" "vf" "lo"
  have staged_ "entry_staged r lo u m" {{ assumption }}
  unfold_at staged_ [entry_staged_def]
{proof}
qed
"""

    def witness(self):
        stack = self.frame
        inputs = f"if i = 31 then {65536 + stack} else 0"
        if self.guard:
            inputs = f"if i = {self.guard[0]} then {self.guard[1]} else {inputs}"
        equalities = []
        names = []
        if self.read:
            addr = 131072 + 65536 * self.origins.index(self.read)
            inputs = (f"if i = {self.read.base} then {addr} else "
                      f"if i = {self.read.length} then 1 else {inputs}")
            names.append("blank")
            if self.read.width == 1:
                equalities.append(f'  have blank "m {addr} = 0" {{ have all_ "!i. 131072 <= i ==> m i = 0" {{ assumption }}; apply all_; arith }}')
            else:
                equalities.append(f'  have blank "load {self.read.width} m {addr} = 0" '
                                  '{ apply entry_blank_load { assumption } { arith } }')
        for i, reg, w, n in self.records():
            base = 131072 + 65536 * i
            inputs = f"if i = {reg} then {base} else {inputs}"
            for j in range(0, n, w):
                name = f"zero_{i}_{j}"
                names.append(name)
                equalities.append(f'  have {name} "load {w} m {base+j} = 0" '
                                  '{ apply entry_blank_load { assumption } { arith } }')
        rules = "".join(", " + x for x in names)
        facts = "\n".join(equalities)
        return rf"""
theorem entry_viable: ?R W r p h lo. entry_ready containing R W r p h lo
proof
  have size "extent containing <= 16384" {{ rewrite [containing_size]; arith }}
  have space "{stack} <= 4096" {{ arith }}
  use entry_example "containing" "{stack}"
{facts}
  exists "\i. T" "byte_in 65536 {stack}" "\i. {inputs}" "4096" "m" "65536"
  unfold [entry_ready_def]; split {{ assumption }}; split {{ assumption }}; split {{ assumption }}; split {{ assumption }}
  split {{ simp }}; split {{ simp [WORD_def] }}; split {{ simp }}; split {{ assumption }}
  conjs >> {{ simp [separate_def, admitted_def, entry_arguments_def, UPDATE_def, permits_def{rules}] >>
    {{ conjs >> {{ assumption | arith | {{ unfold [WORD_def]; arith }} | {{ apply entry_blank {{ assumption }} {{ arith }} {{ unfold [WORD_def]; arith }} }} }} }} }}
qed
"""

    def transport(self):
        lines = []
        reading = []
        old, new = [], []
        for i, n in [*enumerate(self.origins), (30, 30)]:
            old.append(f"source{i}")
            new.append(f"final{i}")
            lines.append(f'  have source{i} "{self.arguments} {i} = {value_at(n)}" {{ simp [entry_arguments_def, UPDATE_def] }}')
            if isinstance(n, ElementAt):
                lines.append(f'  have seen{i} "input_registers u {i} = {n.value("m")}" '
                             '{ simp [input_registers_def, UPDATE_def] >> assumption }')
                source = f'"lo" "{self.frame}" "r {n.base}" "{n.size}"'
                rule = (f"apply setup_slice {source} >> assumption" if n.width == 1 else
                        f'apply entry_load {source} "h" >> {{ assumption | arith }}')
                lines.append(f'  have kept{i} "{n.value("m")} = {n.value("h")}" {{ {rule} }}')
                lines.append(f'  have final{i} "input_registers u {i} = {n.value("h")}" {{ rewrite [seen{i}, kept{i}] }}')
            else:
                lines.append(f'  have final{i} "input_registers u {i} = r {n}" {{ simp [input_registers_def, UPDATE_def] >> assumption }}')
        inputs = ", ".join(old)
        lines.append(f'  have before_ "admitted R W ({self.arguments}) h" {{ assumption }}')
        lines.append(f'  unfold_at before_ [admitted_def, {inputs}]')
        for i, reg, w, n in self.records():
            common = f'"lo" "{self.frame}" "r {reg}" "{n}" "h"'
            lines.append(f'  have retained{i} "ordinary (r {reg}) {n} m" {{ apply entry_visible {common} >> assumption }}')
            for j in range(0, n, w):
                name = f"cell_{i}_{j}"
                reading.append(name)
                addr = f"(r {reg} + {j})" if j else f"(r {reg})"
                lines.append(f'  have {name} "load {w} m {addr} = load {w} h {addr}" '
                             f'{{ apply entry_load {common} >> {{ assumption | arith }} }}')
        post = ", ".join(new + reading)
        facts = "\n".join(lines)
        return rf"""
theorem entry_inputs: !R W r p h lo u m.
  entry_ready containing R W r p h lo ==>
  framed (byte_in lo {self.frame}) h m ==> entry_links r lo u m ==>
  admitted R W (input_registers u) m /\
  (!v. agreed (input_registers u) m v m ==> agreed ({self.arguments}) h v h)
proof
  intro; unfold_at h1 [entry_ready_def]; unfold_at h3 [entry_links_def]
{facts}
  split
  {{ unfold [admitted_def]; rewrite [{post}]; conjs >> assumption }}
  intro
  have result_ "agreed (input_registers u) m v m" {{ assumption }}
  unfold_at result_ [agreed_def, {post}]
  unfold [agreed_def]; rewrite [{inputs}]; conjs >> {{ assumption | simp }}
qed
"""

    def link_proof(self):
        missed = "split { apply entry_miss_checked }; " if self.read else ""
        end = self.offset
        fetch = f"within (p + {end}) (p + {end} + {self.size}) (fetch h)"
        if min(self.decision) < self.size:
            fetch = f"cut_fetch (p + {end} + {min(self.decision)}) ({fetch})"
        return rf"""
theorem checked_entry: entered containing
proof
  unfold [entered_def]; split {{ apply checked_slice }}; {missed}split {{ apply entry_viable }}
  intro
  have local_ "!R W (r:num -> num) z c p (h:num -> num) nf vf. aligned p ==> loaded containing h p ==> p + extent containing < WORD ==> untouched W p (p + extent containing) ==> admitted R W (input_registers r) h ==> ?t. reaches ({fetch}) R W (Mach r z c (p + {end}) h nf vf) t /\ runs R W (Mach r z c (p + {end}) h nf vf) t /\ window_end (p + {end}) (input_registers r) h t"
  {{ note local_slice checked_slice; unfold_at local_slice [sliced_def]; assumption }}
  use entry_arrival "R" "W" "r" "z" "c" "p" "h" "nf" "vf" "lo"
  use entry_inputs "R" "W" "r" "p" "h" "lo" "u" "m"
  have later "!v. agreed (input_registers u) m v m ==> agreed ({self.arguments}) h v h" {{ assumption }}
  unfold_at h1 [entry_ready_def]
  have intact "loaded containing m p"
  {{ apply run_reload "containing" "h" "p" "W" {{ assumption }} {{ assumption }}
    apply setup_protected "W" "lo" "{self.frame}" >> assumption }}
  use local_ "R" "W" "u" "z1" "c1" "p" "m" "nf1" "vf1"
  exists "u" "m" "z1" "c1" "nf1" "vf1" "t"; conjs
  {{ assumption }} {{ assumption }} {{ assumption }} {{ assumption }} {{ assumption }}
  {{ apply entry_follow "p" "p + {end}" "R" "W" "Mach r z c p h nf vf" "Mach u z1 c1 (p + {end}) m nf1 vf1" >> assumption }}
  have found "window_end (p + {end}) (input_registers u) m t" {{ assumption }}
  unfold_at found [window_end_def]
  exists "v"; split {{ assumption }}; apply later; assumption
qed
"""
