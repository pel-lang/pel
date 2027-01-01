from dataclasses import dataclass
import struct

from author.retained_code import Instruction, decode
from author.transfer import sequence
from verify import Rejected


def frame_size(data):
    if len(data) < 4:
        raise Rejected("--from-entry needs a stack allocation before the first call")
    word, = struct.unpack_from("<I", data)
    if word & 0xFFC003FF != 0xD10003FF:
        raise Rejected("--from-entry expects an immediate stack allocation at caller entry")
    room = word >> 10 & 4095
    if not room or room % 16:
        raise Rejected("--from-entry needs a nonempty 16-byte aligned frame")
    return room


def decode_entry(w):
    d, n = w & 31, w >> 5 & 31
    if w & 0xFFC00000 == 0x91000000 and d != 31 and n != 31:
        return Instruction("Addi", d, n, w >> 10 & 4095)
    if w & 0xFFE00000 == 0xA9000000:
        return Instruction("Ldp", 2, 0, d, w >> 10 & 31, n, 0, 8 * (w >> 15 & 63), ext=True)
    return decode(w)


@dataclass(frozen=True)
class Prologue:
    ops: tuple
    room: int
    saves: tuple
    offsets: tuple

    @classmethod
    def select(cls, plan):
        data = plan.caller.data[:plan.pc - plan.caller.offset]
        return cls.read(data, plan.frame_bytes)

    @classmethod
    def read(cls, data, room):
        ops = tuple(decode_entry(w) for w, in struct.iter_unpack("<I", data))
        slots = []
        pointers = {31: 0}
        offsets = [0]
        for word in ops[1:]:
            if word.op == "Ldp":
                width, load, a, b, base, mode, off = word.args
                if (width, load, mode) != (2, 0, 0) or base not in pointers:
                    raise Rejected("expected a frame-relative register save")
                index = pointers[base] + off
                if index + 16 > room:
                    raise Rejected("save outside the allocated frame")
                slots.extend(((a, index), (b, index + 8)))
                offsets.append(index)
            elif word.op in ("Spadd", "Addi"):
                d, base, off = (word.args[0], 31, word.args[1]) if word.op == "Spadd" else word.args
                if base not in pointers or pointers[base] + off > room:
                    raise Rejected("expected an address inside the frame")
                pointers[d] = pointers[base] + off
                offsets.append(pointers[d])
            elif word.op == "Mov" and 31 not in word.args:
                d, s = word.args
                if s in pointers:
                    pointers[d] = pointers[s]
                else:
                    pointers.pop(d, None)
                offsets.append(None)
            else:
                raise Rejected("unsupported setup instruction")
        return cls(ops, room, tuple(slots), tuple(offsets))

    def saved_registers(self):
        seen = set()
        for index, (register, offset) in enumerate(self.saves):
            if 18 <= register < 31 and register not in seen:
                seen.add(register)
                yield register, offset, len(self.saves) - index - 1

    @property
    def slots(self):
        expr = str(self.room)
        for register, offset, _ in reversed(tuple(self.saved_registers())):
            expr = f"if j = {register} then {offset} else {expr}"
        return rf"(\j. {expr})"

    @property
    def instructions(self):
        return sequence([op.term for op in self.ops])

    def steps(self, start):
        regs = {i: f"r {i}" for i in range(32)}
        for index, op in enumerate(self.ops):
            q = f"p + {start + 4 * (index + 1)}"
            if op.op == "Subsp":
                name, values, extra = "sub", [], "{ assumption }"
                regs[31] = "lo"
            elif op.op in ("Spadd", "Addi"):
                d, src, off = (op.args[0], 31, op.args[1]) if op.op == "Spadd" else op.args
                at = self.offsets[index]
                name, values, extra = "address", [d, src, off, at], "{ simp [UPDATE_def] >> arith } { arith }"
                regs[d] = f"lo + {at}"
            elif op.op == "Mov":
                d, s = op.args
                name, values, extra = "mov", [d, s, regs[s]], "{ simp [UPDATE_def] }"
                regs[d] = regs[s]
            elif op.op == "Ldp":
                _, _, a, b, src, _, off = op.args
                values = [a, b, src, off, self.offsets[index], *(regs[i] if i != 31 else "0" for i in (a, b))]
                name = "spill_pair"
                extra = ("{ simp [UPDATE_def] } { simp [UPDATE_def] >> arith } { arith } "
                         "{ simp [UPDATE_def] } { simp [UPDATE_def] }")
            else:
                raise AssertionError(op)
            args = " ".join(f'"{v}"' for v in (*values, q))
            yield f"  apply setup_{name} {args}"
            yield "    { assumption } { assumption | simp } { arith } { arith } { arith }"
            yield f"    {extra}"

    def recover(self):
        for register, _, later in self.saved_registers():
            yield f'  cases "j = {register}"'
            yield "  { simp"
            for _ in range(later):
                yield "    apply setup_earlier { { left; arith } | { right; arith } }"
            yield "    apply setup_read; arith }"
        changed = {word.args[0] for word in self.ops if word.op in ("Mov", "Addi", "Spadd")}
        for d in sorted(changed & set(range(18))):
            yield f'  have other{d} "~(j = {d})" {{ arith }}'
        yield "  simp [UPDATE_def]"

    def theorem(self, plan):
        g, pc = plan.caller.offset, plan.pc
        start, stop = f"(p + {g})", f"(p + {pc})"
        steps, recover = "\n".join(self.steps(g)), "\n".join(self.recover())
        return rf"""
theorem setup_entry: !p R W r z c h nf vf lo.
  aligned p ==> p + {pc} < WORD ==> loaded caller_body h {start} ==>
  untouched W {start} {stop} ==>
  setup_space W r lo {self.room} ==> ordinary (r 0) (r 1) h ==>
  ?u m. confined {start} {stop} R W (Mach r z c {start} h nf vf) (Mach u z c {stop} m nf vf) /\
        setup_ready W r h lo {self.room} {plan.base} {plan.size} {self.slots} u m
proof
  intro
  have words "installed ({self.instructions}) (fetch h) {start}"
  {{ apply before_calls_decoded "h" "p + {g}"
    {{ unfold_at h1 [aligned_def]; unfold [aligned_def]; exists "k + {g//4}"; arith }}
    {{ unfold_at h3 [caller_body_parts]
      use grouped_load "before_calls" "join between_calls after_calls" "h" "p + {g}"; assumption }} }}
  unfold_at words [installed_def, add_assoc]
  apply setup_start {{ assumption }} {{ assumption }} {{ assumption }} {{ assumption }}
  intro
{steps}
  apply setup_end; unfold [setup_target_def]; conjs
  {{ simp [UPDATE_def] }} {{ simp [UPDATE_def] }} {{ simp [UPDATE_def] }}
  {{ simp [UPDATE_def] }} {{ simp [UPDATE_def] }} {{ simp [UPDATE_def] }}
  unfold [setup_slots_def]; split {{ simp }}
  intro
{recover}
qed
"""

    @staticmethod
    def witness():
        return r"""
  { apply setup_witness "4096" "8589934592" "17179869184"
    { unfold [aligned_def]; exists "1024"; arith }
    { arith } { arith } { simp [WORD_def] }
    { simp } { simp }
    { simp [first_length] } { simp [second_length] } { simp [caller_body_size] }
    { simp [first_length, second_length] }
    { simp [first_length, caller_body_size] }
    { simp [second_length, caller_body_size] }
    { intro; simp [asked_def, ordinary_def, permits_def, WORD_def]
      split { intro; have one "i = 0" { arith }; simp [one] } { intro; arith } } }
"""

    def attach(self, plan, count):
        g, pc = plan.caller.offset, plan.pc
        x, y = plan.first.offset, plan.second.offset
        post = rf"\u m. traversal left_body (p + {x}) (p + {pc}) right_body (p + {y}) (p + {plan.next_pc}) (\x. {count} 1 (\q. x) 0 1 = 1) wanted R W u z c m nf vf"
        return rf"""
  apply setup_then "p + {g}" "p + {pc}" "lo" "{self.room}" "{plan.base}" "{plan.size}" "{self.slots}" "R" "W" "r" "z" "c" "h" "nf" "vf" "{post}"
  {{ apply setup_entry "p"
    {{ assumption }} {{ arith }} {{ assumption }}
    {{ unfold [untouched_def]; unfold_at h10 [untouched_def]; intro; apply h10 "q" >> {{ arith | assumption }} }}
    {{ assumption }} {{ unfold_at h12 [asked_def]; assumption }} }}
  intro
  have after_left "loaded left_body m (p + {x})"
  {{ apply h20 {{ assumption }} {{ simp_at h8 []; simp [first_length, add_assoc] }} }}
  have after_right "loaded right_body m (p + {y})"
  {{ apply h20 {{ assumption }} {{ simp_at h9 []; simp [second_length, add_assoc] }} }}
  have after_caller "loaded caller_body m (p + {g})"
  {{ apply h20 {{ assumption }} {{ simp_at h10 []; simp [caller_body_size, add_assoc] }} }}
  have admissible "asked R W u m"
  {{ unfold_at h12 [asked_def]; unfold [asked_def]; conjs >> {{ assumption | {{ rewrite [h13, h14, h15]; assumption }} }} }}
"""
