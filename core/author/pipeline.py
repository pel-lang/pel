from dataclasses import dataclass, replace
import struct

import component
from author import prefix_map
from author.prologue import Prologue, frame_size
from author.retained_code import decode
from author.transfer import byte_term, chain, decoded, fragments, interval, literal, sequence
from author.window import padding
from check import linked
from verify import ROOT, Rejected

RULES = ROOT / "core/proof"


def prelude():
    return b"\n".join((RULES / f"{name}.thy").read_bytes() for name in ("confined", "pipeline", "layout"))


@dataclass(frozen=True)
class Region:
    name: str
    label: str
    offset: int
    data: bytes

    @property
    def header(self):
        return struct.pack("<II", self.offset, len(self.data))

    @property
    def end(self):
        return self.offset + len(self.data)


def regions(program, names, labels=("caller", "left", "right")):
    if len(names) != len(labels) or len(set(names)) != len(labels) or not all(map(linked.valid_symbol, names)):
        if len(labels) == 2:
            raise Rejected("select distinct caller and helper symbols")
        raise Rejected("select a caller and two distinct functions")
    targets = []
    for name, label in zip(names, labels, strict=True):
        _, data = component.extract(program, name, True)
        _, address, _ = linked.locate(program, name, data)
        targets.append((address, name, label, data))
    start = min(targets)[0]
    if any(address - start >= 2**32 for address, *_ in targets):
        raise Rejected("the distance between the selected functions exceeds 32 bits")
    return tuple(Region(name, label, address - start, data) for address, name, label, data in targets)


def branch(region, target):
    sites = []
    for pos, (word,) in enumerate(struct.iter_unpack("<I", region.data)):
        if word >> 26 == 37:
            point = region.offset + 4 * pos
            if (point + decode(word).args[0]) % (1 << 64) == target.offset:
                sites.append(point)
    if len(sites) != 1:
        raise Rejected(f"expected one direct call from '{region.name}' to '{target.name}'")
    return sites[0]


def layout(order):
    formula = f"{order[-1].label}_bytes"
    for chunk in reversed(order):
        value = byte_term(chunk.header)
        if chunk != order[-1]:
            formula = f"regions_join {chunk.label}_bytes ({formula})"
        formula = f"regions_join ({value}) ({formula})"
    return formula


class LinkedSlices:
    @property
    def order(self):
        return sorted((self.caller, *self.helpers), key=lambda part: part.offset)

    @property
    def image(self):
        return b"".join(part.header + part.data for part in self.order)

    @property
    def names(self):
        return [part.name for part in self.order]

    def link(self, program):
        return (["--regions", program, ",".join(self.names)], dict(Regions=self.placement["regions"]))

    def images(self):
        return "".join(f"define {s.label}_body = {byte_term(s.data)};\n" for s in self.helpers)

    def code(self):
        start = self.pc - self.caller.offset
        data = self.caller.data
        words, ops = self.transfer()
        groups = {}
        chunks = []
        for part in self.order:
            chunks.append(literal(part.label + "_header", part.header))
        if self.setup:
            chunks.append(decoded("before_calls", self.setup.instructions, data[:start]))
        else:
            chunks.append(padding("before_calls", data[:start], groups))
        chunks.append(decoded("between_calls", sequence([i.term for i in ops]), words))
        chunks.append(padding("after_calls", data[start + len(words):], groups))
        chunks.append(interval("caller_body", ["before_calls", "between_calls", "after_calls"], len(data), groups))
        names = [part.label + suffix for part in self.order for suffix in ("_header", "_body")]
        index = names.index("caller_body")
        names[index] = "(" + fragments(["before_calls", "between_calls", "after_calls"], groups) + ")"
        chunks.append(f"define combined = {chain(names)};\n")
        return "".join(chunks)

    def using(self, folders, hollow):
        if len(folders) != len(self.helpers):
            raise Rejected("provide one proof directory for each selected helper")
        units = []
        for region, path in zip(self.helpers, folders, strict=True):
            units.append((region.label + "_", prefix_map.Input.load(path, region, hollow)))
        return replace(self, inputs=tuple(units))


@dataclass(frozen=True)
class Pipeline(LinkedSlices):
    caller: Region
    first: Region
    second: Region
    pc: int
    next_pc: int
    base: int
    size: int
    placement: dict
    inputs: tuple = ()
    frame_bytes: int = 0
    setup: Prologue | None = None

    predicate = "chained"

    @classmethod
    def select(cls, program, names, *, from_entry=False):
        caller, first, second = regions(program, names)
        pc = branch(caller, first)
        after = branch(caller, second)
        if after - pc not in (20, 28):
            raise Rejected("expected the length check and slice arguments between the two calls")
        cmp_op = decode(struct.unpack_from("<I", caller.data, pc - caller.offset + 4)[0])
        mov_op = decode(struct.unpack_from("<I", caller.data, after - caller.offset - 4)[0])
        if cmp_op.op != "Cmp" or mov_op.op != "Mov" or cmp_op.args[0] or mov_op.args[0]:
            raise Rejected("expected a saved base and capacity at the first call")
        base, size = mov_op.args[1], cmp_op.args[1]
        if not (16 <= base < 30 and 16 <= size < 30 and base != size):
            raise Rejected("the base and capacity must be in distinct preserved registers")
        placement = component.match(program, caller.name, caller.data)
        room = frame_size(caller.data[:pc - caller.offset]) if from_entry else 0
        selected = cls(caller, first, second, pc, after, base, size, placement, frame_bytes=room)
        _, records = linked.check_regions(program, selected.names, selected.image)
        placement["regions"] = records
        placement["begin"] = pc - caller.offset
        placement["end"] = after + 4 - caller.offset
        placement["base_register"] = base
        placement["length_register"] = size
        if from_entry:
            placement.update(begin=0, first_call=pc - caller.offset, frame_bytes=room)
        return selected

    @classmethod
    def candidate(cls, program, names, *, from_entry=False):
        selected = cls.select(program, names, from_entry=from_entry)
        selected.transfer()
        if from_entry:
            return replace(selected, setup=Prologue.select(selected))
        return selected

    @property
    def helpers(self):
        return self.first, self.second

    def law(self, count):
        a, b, g = self.first, self.second, self.caller
        x, y, c = a.offset, b.offset, g.offset
        slots = lo = witness = ""
        initial = f"r {self.base} = r 0 ==> r {self.size} = r 1 ==> asked R W r h ==>"
        state = "r z c h"
        if self.frame_bytes:
            slots, lo, state = " slots", " lo", "u z c m"
            witness = (f"    setup_possible left_bytes {x} right_bytes {y} caller_bytes {c} "
                       f"{self.order[-1].end} {self.frame_bytes} asked /\\\n")
            initial = rf"""setup_space W r lo {self.frame_bytes} ==> asked R W r h ==>
      ?u m. confined (p + {c}) (p + {self.pc}) R W
        (Mach r z c (p + {c}) h nf vf) (Mach u z c (p + {self.pc}) m nf vf) /\
      setup_ready W r h lo {self.frame_bytes} {self.base} {self.size} slots u m /\
""".rstrip()
        return rf"""
define chained image =
  viable asked /\
  (?left_bytes right_bytes caller_bytes{slots}.
    image = {layout(self.order)} /\
    extent left_bytes = {len(a.data)} /\ extent right_bytes = {len(b.data)} /\
    extent caller_bytes = {len(g.data)} /\
{witness}    (!R W (r:num -> num) z c p (h:num -> num) nf vf{lo}.
      aligned p ==> p + {self.order[-1].end} < WORD ==>
      loaded left_bytes h (p + {x}) ==> loaded right_bytes h (p + {y}) ==>
      loaded caller_bytes h (p + {c}) ==>
      untouched W (p + {x}) (p + {a.end}) ==> untouched W (p + {y}) (p + {b.end}) ==>
      untouched W (p + {c}) (p + {g.end}) ==>
      {initial}
      traversal left_bytes (p + {x}) (p + {self.pc}) right_bytes (p + {y}) (p + {self.next_pc})
        (\x. {count} 1 (\q. x) 0 1 = 1) wanted R W {state} nf vf));
"""

    def transfer(self):
        start = self.pc - self.caller.offset
        words = self.caller.data[start:self.next_pc - self.caller.offset + 4]
        ops = [decode(w) for w, in struct.iter_unpack("<I", words)]
        if ops[-4].op != "Bcond":
            raise Rejected("expected a conditional branch for the slice length check")
        if len(ops) == 8 and ops[2].op != "Movz":
            raise Rejected("expected an immediate error code for the slice length check")
        return words, ops

    def link_proof(self):
        pc, end = self.pc, self.next_pc
        _, ops = self.transfer()
        base, size = self.base, self.size
        seq = sequence([op.term for op in ops])
        action = "pass" if len(ops) == 6 else "select"
        params = [base, size, ops[-4].args[-1]]
        if action == "select":
            params.extend(ops[2].args)
        args = " ".join(f'"{n}"' for n in params)
        return rf"""
theorem calls_placed: !p m.
  aligned p ==> p + {self.caller.end} < WORD ==>
  loaded caller_body m (p + {self.caller.offset}) ==>
  fetch m (p + {pc}) = {ops[0].term} /\
  pass_length m (p + {pc} + 4) (p + {end}) {base} {size} /\
  fetch m (p + {end}) = {ops[-1].term}
proof
  intro; unfold_at h3 [caller_body_parts]
  have steps "installed ({seq}) (fetch m) (p + {pc})"
  {{ apply between_calls_decoded "m" "p + {pc}"
    {{ unfold_at h1 [aligned_def]; unfold [aligned_def]; exists "k + {pc//4}"; arith }}
    {{ have pos "p + {pc} = p + {self.caller.offset} + extent before_calls"
      {{ rewrite [before_calls_size]; arith }}
      rewrite [pos]; apply chain_load "before_calls" "between_calls" "after_calls"; assumption }} }}
  unfold_at steps [installed_def, add_assoc]; conjs
  {{ assumption }}
  {{ have resume "p + {end} = p + {pc} + 4 + {end - pc - 4}" {{ arith }}
    rewrite [resume]; unfold [pass_length_def]; intro
    apply run_{action} "p + {pc} + 4" {args}
      >> {{ assumption | arith | {{ unfold [chain_{action}_def, add_assoc]; conjs >> assumption }} }} }}
  {{ assumption }}
qed
"""

    def conclusion(self, count):
        x, y, c = self.first.offset, self.second.offset, self.caller.offset
        pc, after = self.pc, self.next_pc
        d, e = (x - pc) % (1 << 64), (y - after) % (1 << 64)
        first = "apply pc_back { unfold [WORD_def]; arith } { arith }" if x < pc else "apply wadd_small >> arith"
        second = "apply pc_back { unfold [WORD_def]; arith } { arith }" if y < after else "apply wadd_small >> arith"
        slots = witness = attach = ""
        placement = '"p"' if self.setup else '"p" "m"'
        if self.setup:
            slots = f' exists "{self.setup.slots}";'
            witness = self.setup.witness()
            attach = self.setup.attach(self, count)
        return rf"""
theorem first_length: extent left_body = {len(self.first.data)}
proof simp [left_body_def, extent_def] qed

theorem second_length: extent right_body = {len(self.second.data)}
proof simp [right_body_def, extent_def] qed

theorem connect: left_request left_body ==> right_request right_body ==> chained combined
proof
  intro
  unfold_at h1 [left_request_def, conforms_def, left_expected_def]
  unfold_at h2 [right_request_def, conforms_def, right_expected_def]
  unfold [chained_def]; split
  {{ unfold [viable_def]; exists "\i. 0"; exists "\i. 0"
    simp [asked_def, ordinary_def, permits_def, WORD_def] }}
  exists "left_body"; exists "right_body"; exists "caller_body";{slots} conjs
  {{ rewrite [combined_def, caller_body_def, chain_join, left_header_def, right_header_def, caller_header_def] }}
  {{ apply first_length }}
  {{ apply second_length }}
  {{ apply caller_body_size }}
{witness}  intro
{attach}  apply run_pair "left_body" "right_body" "caller_body" "left_admitted" "left_agreed" "right_admitted" "right_agreed" "asked" "wanted" "\x. {count} 1 (\q. x) 0 1 = 1" "p + {x}" "p + {y}" "p + {c}" "p + {pc}" "p + {after}" "{d}" "{e}" "{self.base}" "{self.size}"
  {{ unfold [conforms_def]; assumption }} {{ unfold [conforms_def]; assumption }} {{ apply forwarding }}
  {{ unfold_at h3 [aligned_def]; unfold [aligned_def]; exists "k + {x//4}"; arith }}
  {{ unfold_at h3 [aligned_def]; unfold [aligned_def]; exists "k + {y//4}"; arith }}
  {{ assumption }} {{ assumption }} {{ assumption }}
  {{ simp_at h8 []; simp [first_length, add_assoc] }}
  {{ simp_at h9 []; simp [second_length, add_assoc] }}
  {{ simp_at h10 []; simp [caller_body_size, add_assoc] }}
  {{ rewrite [first_length]; arith }} {{ rewrite [second_length]; arith }}
  {{ arith }} {{ arith }}
  {{ {first} }}
  {{ {second} }}
  {{ rewrite [first_length]; arith }} {{ rewrite [second_length]; arith }}
  {{ arith }} {{ arith }} {{ arith }} {{ arith }}
  {{ intro; apply calls_placed {placement} >> {{ assumption | arith }} }}
  {{ assumption }} {{ assumption }} {{ assumption }}
qed
"""

    def statement(self, compiler, text):
        goal = prefix_map.requested(compiler, text)
        count, _ = prefix_map.rank(goal, "policy_")
        definitions = prelude()
        if self.frame_bytes:
            definitions += b"\n" + (RULES / "setup.thy").read_bytes()
        statement = goal.encode() + definitions + self.law(count).encode()

        def submit(prover, model, policy, package):
            left, right = (source.reference(compiler, prefix) for prefix, source in self.inputs)
            flow = prefix_map.forwarding(left, right, goal)
            imports = left + right + self.images()
            script = flow + self.code()
            parts = ("packing", "pass_input", "run_call", "run_frame", "run_pass", "join_layout", "run_pair")
            if self.setup:
                script += self.setup.theorem(self)
                parts += ("run_setup",)
            script += self.link_proof() + self.conclusion(count)
            rules = [(RULES / (name + ".thy")).read_bytes() for name in parts]
            return prefix_map.join(prover, model, policy, rules, self.image, self.inputs,
                                   imports.encode(), script.encode(), package)

        return statement, submit
