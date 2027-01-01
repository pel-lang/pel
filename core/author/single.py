from dataclasses import dataclass, replace
import re
import struct

import component
from author import pipeline, prefix_map
from author.prologue import Prologue, frame_size
from author.retained_code import decode
from author.transfer import sequence
from check import linked
from verify import Rejected


@dataclass(frozen=True)
class Single(pipeline.LinkedSlices):
    caller: pipeline.Region
    helper: pipeline.Region
    pc: int
    placement: dict
    frame_bytes: int
    inputs: tuple = ()
    setup: Prologue | None = None

    predicate = "chained"
    base = 0
    size = 1

    @classmethod
    def select(cls, program, names, *, from_entry=True):
        if not from_entry:
            raise Rejected("a single linked slice call requires --from-entry")
        caller, helper = pipeline.regions(program, names, ("caller", "helper"))
        pc = pipeline.branch(caller, helper)
        if helper.offset <= pc + 4 < helper.end:
            raise Rejected("the return address must lie outside the selected helper")
        offset = pc - caller.offset
        room = frame_size(caller.data[:offset])
        placement = component.match(program, caller.name, caller.data)
        selected = cls(caller, helper, pc, placement, room)
        _, records = linked.check_regions(program, selected.names, selected.image)
        placement.update(regions=records, begin=0, end=offset + 4, first_call=offset, frame_bytes=room)
        return selected

    @classmethod
    def candidate(cls, program, names, *, from_entry=True):
        selected = cls.select(program, names, from_entry=from_entry)
        return replace(selected, setup=Prologue.select(selected))

    @property
    def helpers(self):
        return (self.helper,)

    def transfer(self):
        pos = self.pc - self.caller.offset
        data = self.caller.data[pos:pos + 4]
        return data, (decode(struct.unpack("<I", data)[0]),)

    def conditions(self, suffix, separator):
        a, g = self.helper, self.caller
        clauses = (
            f"aligned p {separator} p + {self.order[-1].end} < WORD",
            f"loaded helper_{suffix} h (p + {a.offset}) {separator} loaded caller_{suffix} h (p + {g.offset})",
            f"untouched W (p + {a.offset}) (p + {a.end}) {separator} untouched W (p + {g.offset}) (p + {g.end})",
            f"setup_space W r lo {self.frame_bytes} {separator} asked R W r h",
        )
        return f" {separator}\n      ".join(clauses)

    def law(self):
        a, g = self.helper, self.caller
        x, c = a.offset, g.offset
        instance = self.conditions("bytes", "/\\")
        premises = self.conditions("bytes", "==>")
        return rf"""
define chained image =
  viable asked /\
  (?helper_bytes caller_bytes slots.
    image = {pipeline.layout(self.order)} /\
    extent helper_bytes = {len(a.data)} /\ extent caller_bytes = {len(g.data)} /\
    (?R W r p h lo. {instance} /\ 0 < r 1) /\
    (!R W (r:num -> num) z c p (h:num -> num) nf vf lo.
      {premises} ==>
      ?u m. confined (p + {c}) (p + {self.pc}) R W
        (Mach r z c (p + {c}) h nf vf) (Mach u z c (p + {self.pc}) m nf vf) /\
      setup_ready W r h lo {self.frame_bytes} 0 1 slots u m /\
      called helper_bytes (p + {x}) (p + {self.pc}) R W u z c m nf vf
        (\v z1 c1 t nf1 vf1. wanted u m (v 0) t)));
"""

    def site(self):
        g = self.caller.offset
        _, (op,) = self.transfer()
        return rf"""
theorem call_placed: !p m.
  aligned p ==> loaded caller_body m (p + {g}) ==>
  fetch m (p + {self.pc}) = {op.term}
proof
  intro; unfold_at h2 [caller_body_parts]
  have step_ "installed ({sequence([op.term])}) (fetch m) (p + {self.pc})"
  {{ apply between_calls_decoded "m" "p + {self.pc}"
    {{ unfold_at h1 [aligned_def]; unfold [aligned_def]; exists "k + {self.pc//4}"; arith }}
    {{ have pos "p + {self.pc} = p + {g} + extent before_calls"
      {{ rewrite [before_calls_size]; arith }}
      rewrite [pos]; apply chain_load "before_calls" "between_calls" "after_calls"; assumption }} }}
  unfold_at step_ [installed_def]; assumption
qed
"""

    @staticmethod
    def contract(given, goal):
        names = re.findall(r"^define ((?:helper|policy)_spec_\w+)", given + goal, re.M)
        specs = "".join(f", {s}_def" for s in names)
        return rf"""
theorem single_admits: !r h R W u m link.
  asked R W r h ==> u 0 = r 0 ==> u 1 = r 1 ==>
  ordinary (u 0) (u 1) m ==> (!j. j < r 1 ==> m (r 0 + j) = h (r 0 + j)) ==>
  helper_admitted R W (UPDATE u 30 link) m
proof
  intro
  have input_ "ordinary (r 0) (r 1) m" {{ unfold_at h4 [h2, h3]; assumption }}
  unfold_at h1 [asked_def]
  unfold [helper_admitted_def]; simp [UPDATE_def, h2, h3]
  conjs >> {{ assumption | arith | {{ intro; auto [] }} }}
qed

theorem single_result: !r h link answer after.
  helper_agreed (UPDATE r 30 link) h answer after ==> wanted r h answer after
proof
  intro; simp_at h1 [helper_agreed_def, UPDATE_def{specs}]
  unfold [wanted_def{specs}]; conjs >> {{ assumption | simp | arith }}
qed
"""

    def witness(self, goal):
        x, c, n = self.helper.offset, self.caller.offset, self.frame_bytes
        clause = goal.split("define asked ", 1)[1].split(";", 1)[0]
        lower = re.findall(r"\b(\d{1,10}) (<=|<|=) \(r 1\)", clause)
        exact = re.findall(r"\(r 1\) = (\d{1,10})\b", clause)
        lengths = [1, *map(int, exact)]
        lengths.extend(int(a) + (op == "<") for a, op in lower)
        length = max(lengths)
        values = [0, 255]
        for number in map(int, re.findall(r"(?<!r )\b\d{1,3}\b", clause)):
            values.extend(k for k in (number, number + 1, number - 1) if 0 <= k < 256)
        check = "intro; simp [asked_def, ordinary_def, permits_def, WORD_def]; conjs >> { intro; auto [] }"
        choices = " | ".join(f'{{ exists "{value}"; {check} }}' for value in dict.fromkeys(values))
        conditions = self.conditions("body", "/\\")
        regs = rf"\i. if i = 0 then 8589934592 else if i = 1 then {length} else if i = 31 then 17179869184 + {n} else 0"
        return rf"""
theorem single_sample: ?v. !h. (!i. i < {length} ==> h (8589934592 + i) = v) ==>
  asked (\i. T) (\i. 8589934592 <= i) ({regs}) h
proof
  {{ {choices} }}
qed

theorem single_possible: ?R W r p h lo.
      {conditions} /\ 0 < r 1
proof
  use single_sample
  use setup_place "helper_body" "4096 + {x}" "\i. v"
  use setup_place "caller_body" "4096 + {c}" "m"
  have installed_ "loaded helper_body m' (4096 + {x})"
  {{ apply setup_apart "helper_body" "4096 + {x}" "4096 + {c}" "extent caller_body" "m"
    {{ assumption }} {{ simp [caller_body_size, helper_length] }} {{ assumption }} }}
  have bytes_ "!i. i < {length} ==> m' (8589934592 + i) = v"
  {{ intro
    have old_ "m' (8589934592 + i) = m (8589934592 + i)"
    {{ apply frame_at "byte_in (4096 + {c}) (extent caller_body)" {{ assumption }}
      rewrite [caller_body_size]; unfold [byte_in_def]; intro; arith }}
    rewrite [old_]
    apply frame_at "byte_in (4096 + {x}) (extent helper_body)" "(\i. v)"
      {{ assumption }} {{ rewrite [helper_length]; unfold [byte_in_def]; intro; arith }} }}
  exists "\i. T" "\i. 8589934592 <= i" "{regs}" "4096" "m'" "17179869184"
  conjs
  {{ unfold [aligned_def]; exists "1024"; arith }} {{ simp [WORD_def] }}
  {{ assumption }} {{ assumption }}
  {{ unfold [untouched_def]; intro; arith }} {{ unfold [untouched_def]; intro; arith }}
  {{ simp [setup_space_def, permits_def, separate_def, WORD_def] >> {{ intro; arith }} }}
  {{ apply h1; assumption }} {{ simp }}
qed
"""

    def conclusion(self, goal):
        x, c, pc = self.helper.offset, self.caller.offset, self.pc
        d = (x - pc) % (1 << 64)
        target = "apply pc_back { unfold [WORD_def]; arith } { arith }" if x < pc else "apply wadd_small >> arith"
        return rf"""
theorem helper_length: extent helper_body = {len(self.helper.data)}
proof simp [helper_body_def, extent_def] qed

{self.witness(goal)}
theorem connect: helper_request helper_body ==> chained combined
proof
  intro
  unfold_at h1 [helper_request_def, conforms_def, helper_expected_def]
  unfold [chained_def]; split
  {{ use single_possible; unfold [viable_def]; exists "r" "h"
    have admit_ "asked R W r h" {{ assumption }}
    unfold_at admit_ [asked_def]; unfold [asked_def]; conjs >> {{ assumption | simp [permits_def] }} }}
  exists "helper_body"; exists "caller_body"; exists "{self.setup.slots}"; conjs
  {{ rewrite [combined_def, caller_body_def, chain_join, helper_header_def, caller_header_def] }}
  {{ apply helper_length }} {{ apply caller_body_size }} {{ apply single_possible }}
  intro
  have reached_ "?u m. confined (p + {c}) (p + {pc}) R W (Mach r z c (p + {c}) h nf vf) (Mach u z c (p + {pc}) m nf vf) /\ setup_ready W r h lo {self.frame_bytes} 0 1 {self.setup.slots} u m"
  {{ apply setup_entry "p"
    {{ assumption }} {{ arith }} {{ assumption }}
    {{ unfold [untouched_def]; unfold_at h7 [untouched_def]; intro; apply h7 "q" >> {{ arith | assumption }} }}
    {{ assumption }} {{ unfold_at h9 [asked_def]; assumption }} }}
  cases reached_
  exists "u" "m"; split {{ assumption }}; split {{ assumption }}
  have setup_ "setup_ready W r h lo {self.frame_bytes} 0 1 {self.setup.slots} u m" {{ assumption }}
  unfold_at setup_ [setup_ready_def, setup_target_def]
  have reload_ "!image a. loaded image h a ==> untouched W a (a + extent image) ==> loaded image m a"
    {{ assumption }}
  apply run_call "helper_body" "helper_admitted" "helper_agreed" "p + {pc}" "{d}" "p + {x}"
  {{ apply call_placed "p" {{ assumption }}
    apply reload_ {{ assumption }} {{ simp_at h7 []; simp [caller_body_size, add_assoc] }} }}
  {{ arith }} {{ {target} }}
  {{ unfold_at h2 [aligned_def]; unfold [aligned_def]; exists "k + {x//4}"; arith }}
  {{ apply reload_ {{ assumption }} {{ simp_at h6 []; simp [helper_length, add_assoc] }} }}
  {{ rewrite [helper_length]; arith }}
  {{ simp_at h6 []; simp [helper_length, add_assoc] }}
  {{ rewrite [helper_length]; arith }}
  {{ unfold [conforms_def]; assumption }}
  {{ apply single_admits "r" "h" >> assumption }}
  intro; apply single_result "u" "m" "p + {pc} + 4"; assumption
qed
"""

    def statement(self, compiler, text):
        goal = prefix_map.requested(compiler, text)
        definitions = pipeline.prelude() + b"\n" + (pipeline.RULES / "setup.thy").read_bytes()
        statement = goal.encode() + definitions + self.law().encode()

        def submit(prover, model, policy, package):
            (prefix, source), = self.inputs
            given = source.reference(compiler, prefix)
            imports = given + self.images()
            script = self.contract(given, goal) + self.code() + self.setup.theorem(self)
            script += self.site() + self.conclusion(goal)
            parts = ("packing", "pass_input", "run_call", "run_frame", "join_layout", "run_pair", "run_setup")
            rules = [(pipeline.RULES / (name + ".thy")).read_bytes() for name in parts]
            return prefix_map.join(prover, model, policy, rules, self.image, self.inputs,
                                   imports.encode(), script.encode(), package)

        return statement, submit
