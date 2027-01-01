from dataclasses import dataclass
import re
import struct

from author.pipeline import RULES
from author.prologue import Prologue, decode_entry, frame_size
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


def prefix(site):
    data = site.image[:site.offset]
    room = frame_size(data)
    guard = ()
    try:
        for at in range(4, len(data) - 4, 4):
            first = decode_entry(struct.unpack_from("<I", data, at)[0])
            if first.op != "AddI":
                continue
            branch = decode_entry(struct.unpack_from("<I", data, at + 4)[0])
            if ((branch.op == "Bne" and at + 8 == len(data))
                    or (branch.op == "Bcond" and branch.args == (0, len(data) - at - 4))):
                guard = first, branch
                data = data[:at]
            break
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
        value = f"(UPDATE {value} {i} (r {n}))"
    return value


@dataclass(frozen=True, kw_only=True)
class Entered(Site):
    frame: int
    origins: tuple
    layout: tuple
    guard: tuple
    predicate = "entered"

    @property
    def mapping(self):
        row = {"inputs": list(self.origins), "frame": self.frame}
        if self.guard:
            n, value = self.guard
            row["equals"] = {f"x{n}": value}
        return row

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
        if not all(n in registers for n in site.inputs):
            raise Rejected("cannot trace a decision input to an argument register")
        args = [registers[n] for n in site.inputs]
        entry = {"inputs": args, "frame": setup.room}
        if guard:
            n, value = guard[0].args[-2:]
            if n not in registers:
                raise Rejected("cannot trace the guard to a caller argument")
            entry["equals"] = {f"x{registers[n]}": value}
        return cls.bind(site, page, entry)

    @classmethod
    def bind(cls, site, page, entry):
        cls.require_decision(site)
        keys = {"inputs", "frame"}
        if not isinstance(entry, dict) or entry.keys() not in (keys, keys | {"equals"}):
            raise Rejected("entry needs inputs and frame")
        regs, frame = entry["inputs"], entry["frame"]
        if (not isinstance(regs, list) or len(regs) != len(site.inputs)
                or any(type(n) is not int or n not in range(8) for n in regs) or len(set(regs)) != len(regs)):
            raise Rejected("map each input to a distinct argument register x0 to x7")
        if type(frame) is not int or not 16 <= frame < 4096 or frame % 16:
            raise Rejected("use a positive aligned frame smaller than 4096 bytes")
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
        return cls(**vars(site), origins=tuple(regs), frame=frame, layout=layout, guard=guard)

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

    def law(self):
        lo = self.offset
        stack = self.frame
        access = "".join(f"separate lo {stack} (r {reg}) {n} /\\\n  " for _, reg, _, n in self.records())
        if self.guard:
            access += f"r {self.guard[0]} = {self.guard[1]} /\\\n  "
        links = " /\\ ".join(f"u {i} = r {j}" for i, j in zip(self.inputs, self.origins))
        fetch = f"within (p + {lo}) (p + {lo} + {self.size}) (fetch m)"
        if min(self.decision) < self.size:
            fetch = f"cut_fetch (p + {lo} + {min(self.decision)}) ({fetch})"
        return rf"""
define entry_arguments (r:num -> num) = {arguments(self.origins)};

define entry_ready image R W (r:num -> num) p h lo =
  aligned p /\ loaded image h p /\ p + extent image < WORD /\
  untouched W p (p + extent image) /\ r 31 = lo + {stack} /\ r 31 < WORD /\
  MOD lo 16 = 0 /\ permits W lo {stack} /\
  {access}admitted R W (entry_arguments r) h;

define entry_links (r:num -> num) lo (u:num -> num) (m:num -> num) =
  u 31 = lo /\ u 30 = r 30 /\ {links};

define entered image =
  sliced image /\
  (?R W r p h lo. entry_ready image R W r p h lo) /\
  (!R W (r:num -> num) z c p (h:num -> num) nf vf lo.
    entry_ready image R W r p h lo ==>
    ?u m a b d e t.
      confined p (p + {lo}) R W (Mach r z c p h nf vf) (Mach u a b (p + {lo}) m d e) /\
      framed (byte_in lo {stack}) h m /\ entry_links r lo u m /\
      admitted R W (input_registers u) m /\
      reaches ({fetch}) R W (Mach u a b (p + {lo}) m d e) t /\
      runs R W (Mach r z c p h nf vf) t /\
      (?v. window_at t (p + {lo}) (input_registers u) m v /\ agreed (entry_arguments r) h v h));
"""

    def setup_proof(self, setup, guard, words):
        end = len(setup.ops) * 4
        stack = self.frame
        condition = ""
        if guard:
            reg, value = guard[0].args[-2:]
            condition = f" /\\ u {reg} = {value}"
        steps = "\n".join(setup.steps(0))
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

define entry_staged r lo u m = entry_links r lo u m{condition};

theorem entry_setup: !R W r z c p h nf vf lo.
  entry_ready containing R W r p h lo ==>
  ?u m. confined p (p + {end}) R W (Mach r z c p h nf vf) (Mach u z c (p + {end}) m nf vf) /\
        framed (byte_in lo {stack}) h m /\ entry_staged r lo u m
proof
  intro; unfold_at h1 [entry_ready_def]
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
  apply setup_end; simp [entry_staged_def, entry_links_def, UPDATE_def] >> assumption
qed
"""

    def proof(self):
        setup, _, guard = prefix(self)
        words = sequence([op.term for op in (*setup.ops, *guard)])
        first = self.setup_proof(setup, guard, words)
        arrival = self.arrival(len(setup.ops) * 4, guard, words)
        return first + arrival + self.witness() + self.transport() + self.link_proof()

    def arrival(self, start, guard, words):
        end = self.offset
        proof = '  exists "u" "m" "z" "c" "nf" "vf"; conjs >> assumption'
        if guard:
            reg, value = guard[0].args[-2:]
            jump = guard[1].args[-1]
            choose = "left" if guard[1].op == "Bne" else "right"
            proof = rf"""  unfold_at h1 [entry_ready_def]
  have words "installed ({words}) (fetch h) p" {{ apply entry_installed >> assumption }}
  unfold_at words [installed_def, add_assoc]
  have length_ "extent containing = {len(self.image)}" {{ apply containing_size }}
  have equal "!q. ~W q ==> m q = h q" {{ apply setup_protected "W" "lo" "{self.frame}" >> assumption }}
  have kept "!q. p <= q ==> q + 4 <= p + extent containing ==> fetch m q = fetch h q"
  {{ intro; apply setup_fetch "W" "p" "p + extent containing" >> assumption }}
  have code1 "fetch m (p + {start}) = {guard[0].term}"
  {{ have same "fetch m (p + {start}) = fetch h (p + {start})" {{ apply kept >> arith }}
    rewrite [same]; assumption }}
  have code2 "fetch m (p + {start} + 4) = {guard[1].term}"
  {{ have step "p + {start} + 4 = p + {start+4}" {{ arith }}
    have same "fetch m (p + {start+4}) = fetch h (p + {start+4})" {{ apply kept >> arith }}
    rewrite [step, same]; assumption }}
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
  use entry_setup "R" "W" "r" "z" "c" "p" "h" "nf" "vf" "lo"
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
            lines.append(f'  have source{i} "entry_arguments r {i} = r {n}" {{ simp [entry_arguments_def, UPDATE_def] }}')
            lines.append(f'  have final{i} "input_registers u {i} = r {n}" {{ simp [input_registers_def, UPDATE_def] >> assumption }}')
        inputs = ", ".join(old)
        lines.append('  have before_ "admitted R W (entry_arguments r) h" {{ assumption }}')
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
  (!v. agreed (input_registers u) m v m ==> agreed (entry_arguments r) h v h)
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
        end = self.offset
        fetch = f"within (p + {end}) (p + {end} + {self.size}) (fetch h)"
        if min(self.decision) < self.size:
            fetch = f"cut_fetch (p + {end} + {min(self.decision)}) ({fetch})"
        return rf"""
theorem checked_entry: entered containing
proof
  unfold [entered_def]; split {{ apply checked_slice }}; split {{ apply entry_viable }}
  intro
  have local_ "!R W (r:num -> num) z c p (h:num -> num) nf vf. aligned p ==> loaded containing h p ==> p + extent containing < WORD ==> untouched W p (p + extent containing) ==> admitted R W (input_registers r) h ==> ?t. reaches ({fetch}) R W (Mach r z c (p + {end}) h nf vf) t /\ runs R W (Mach r z c (p + {end}) h nf vf) t /\ window_end (p + {end}) (input_registers r) h t"
  {{ note local_slice checked_slice; unfold_at local_slice [sliced_def]; assumption }}
  use entry_arrival "R" "W" "r" "z" "c" "p" "h" "nf" "vf" "lo"
  use entry_inputs "R" "W" "r" "p" "h" "lo" "u" "m"
  have later "!v. agreed (input_registers u) m v m ==> agreed (entry_arguments r) h v h" {{ assumption }}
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
