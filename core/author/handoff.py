from dataclasses import dataclass

from author.pipeline import RULES
from author.transfer import chain, decoded, interval, sequence
from author.window import Site, padding
from verify import Rejected


@dataclass(frozen=True, kw_only=True)
class Handoff(Site):
    target: int
    dest: int
    stack: int | None
    views: tuple
    predicate = "delivered_site"

    @property
    def branch(self):
        return self.offset + self.size

    @property
    def exit(self):
        return self.target + (4 if self.stack is None else 8)

    @property
    def jump(self):
        return (self.target - self.branch) % (1 << 64)

    @classmethod
    def bind(cls, site, page, value):
        if (len(site.offsets) != 1 or len(site.outputs) != 1 or site.clobbers
                or None in site.inputs or site.offset + site.size + 4 > len(site.image)):
            raise Rejected("a handoff needs one range, explicit input registers and one result before a branch")
        fields = {"offset", "register"}
        if not isinstance(value, dict) or value.keys() not in (fields, fields | {"stack"}):
            raise Rejected("a handoff needs a destination offset, register and optional stack offset")
        target, dest, stack = value["offset"], value["register"], value.get("stack")
        if type(dest) is not int or dest not in range(16):
            raise Rejected("use x0 to x15 for the receiving register")
        if "stack" in value and (type(stack) is not int or stack not in range(0, 32768, 8)):
            raise Rejected("use an eight-byte stack offset between 0 and 32760")
        if type(target) is not int or target < 0 or target % 4:
            raise Rejected("use an aligned handoff destination")
        views = []
        index = 0
        for _, kind in page.parameters:
            if kind.startswith("&["):
                base = site.inputs[index]
                width, _, count = kind.removeprefix("&[u").removesuffix("]").partition("; ")
                if not count:
                    index += 1
                    count = f"r {site.inputs[index]}"
                views.append((base, count, int(width) // 8))
            index += 1
        result = cls(**vars(site), target=target, dest=dest, stack=stack, views=tuple(views))
        if result.exit > site.offset:
            raise Rejected("the handoff must fit before the selected range")
        return result

    def moves(self):
        ops = [f"Mov {self.dest} {self.outputs[0]}"]
        if self.stack is not None:
            ops.append(f"Strx {self.dest} {self.stack}")
        return ops

    def padding(self, name, data, groups):
        pieces = {}
        if name == "before_span":
            parts = ["before_move", "result_move", "after_move"]
            source = (padding(parts[0], data[:self.target], pieces)
                      + decoded(parts[1], sequence(self.moves()), data[self.target:self.exit])
                      + padding(parts[2], data[self.exit:], pieces))
        else:
            parts = ["exit_branch", "after_branch"]
            source = (decoded(parts[0], sequence([f"Branch {self.jump}"]), data[:4])
                      + padding(parts[1], data[4:], pieces))
        groups[name] = [f"({chain(pieces[n])})" if n in pieces else n for n in parts]
        return source + interval(name, parts, len(data), pieces)

    def statement(self, compiler, text):
        local, check = super().statement(compiler, text)

        def submit(prover, model, policy, package):
            parts = check(prover, model, policy, package)
            rules = [(RULES / (name + ".thy")).read_bytes() for name in ("confined", "run_frame", "entry", "handoff")]
            result, _ = prover.build("handoff", [*model, policy, *parts],
                                     [*rules, self.proof().encode("ascii")], "checked_handoff")
            return *parts, result

        return local + self.law().encode("ascii"), submit

    def states(self):
        target = f"p + {self.target}"
        entry = f"Mach r z c (p + {self.offset}) h nf vf"
        edge = f"Mach u y g (p + {self.offset} + {self.size}) h n o"
        arrival = f"Mach u y g ({target}) h n o"
        moved = f"Mach (UPDATE u {self.dest} v) y g ({target} + 4) h n o"
        return entry, edge, arrival, moved

    def law(self):
        target = f"p + {self.target}"
        entry, edge, arrival, moved = self.states()
        ready = spill = ""
        end = moved
        if self.stack is not None:
            addr = f"(r 31 + {self.stack})"
            ready = (f"MOD (r 31) 16 = 0 /\\ {addr} + 8 < WORD /\\ permits W {addr} 8 /\\\n  "
                     + "".join(f"separate {addr} 8 (r {base}) ({count} * {width}) /\\\n  "
                               for base, count, width in self.views))
            stored = f"(store 8 h {addr} v)"
            end = f"Mach (UPDATE u {self.dest} v) y g ({target} + 4 + 4) {stored} n o"
            spill = rf"""dstep ({moved}) R W = {end} /\
      load 8 {stored} {addr} = v /\
      framed (byte_in {addr} 8) h {stored} /\
      """
        return rf"""
define handoff_ready image R W (r:num -> num) p h =
  aligned p /\ loaded image h p /\ p + extent image < WORD /\
  untouched W p (p + extent image) /\
  {ready}admitted R W (input_registers r) h;

define delivered_site image =
  sliced image /\
  {self.branch} + 4 <= extent image /\ {self.exit} + 4 <= extent image /\
  (?R W r p h. handoff_ready image R W r p h) /\
  (!R W (r:num -> num) z c p (h:num -> num) nf vf.
    handoff_ready image R W r p h ==>
    ?u y g n o v.
      reaches (within (p + {self.offset}) (p + {self.offset} + {self.size}) (fetch h)) R W ({entry}) ({edge}) /\
      runs R W ({entry}) ({edge}) /\
      window_at ({edge}) (p + {self.offset}) (input_registers r) h v /\
      agreed (input_registers r) h v h /\ u 31 = r 31 /\
      dstep ({edge}) R W = {arrival} /\
      dstep ({arrival}) R W = {moved} /\
      {spill}runs R W ({entry}) ({end}));
"""

    def instructions(self):
        ops = self.moves()
        store = ""
        if self.stack is not None:
            store = rf" /\ fetch h (p + {self.target} + 4) = {ops[1]}"
        return rf"""
theorem handoff_instructions: !h p.
  aligned p ==> loaded containing h p ==>
  fetch h (p + {self.offset} + {self.size}) = Branch {self.jump} /\
  fetch h (p + {self.target}) = {ops[0]}{store}
proof
  intro
  unfold_at h2 [containing_parts]
  use grouped_load "before_span" "join active_span after_span" "h" "p"
  unfold_at h3 [before_span_parts]
  use grouped_load "before_move" "join result_move after_move" "h" "p"
  use grouped_load "result_move" "after_move" "h" "p + extent before_move"
  use grouped_load "active_span" "after_span" "h" "p + extent before_span"
  unfold_at h10 [after_span_parts]
  use grouped_load "exit_branch" "after_branch" "h" "p + extent before_span + extent active_span"
  have move "installed ({sequence(ops)}) (fetch h) (p + {self.target})"
  {{ apply result_move_decoded
    {{ unfold_at h1 [aligned_def]; unfold [aligned_def]; exists "k + {self.target // 4}"; arith }}
    {{ unfold_at h7 [before_move_size]; assumption }} }}
  have edge "installed (Cons (Branch {self.jump}) Nil) (fetch h) (p + {self.offset} + {self.size})"
  {{ apply exit_branch_decoded
    {{ unfold_at h1 [aligned_def]; unfold [aligned_def]; exists "k + {self.branch // 4}"; arith }}
    {{ unfold_at h11 [before_span_size, active_span_size]; assumption }} }}
  unfold_at move [installed_def]; unfold_at edge [installed_def]; conjs >> assumption
qed
"""

    def local(self):
        p = f"p + {self.offset}"
        q = f"{p} + {self.size}"
        entry, edge, _, _ = self.states()
        return rf"""
theorem handoff_local: !R W (r:num -> num) z c p (h:num -> num) nf vf.
  aligned p ==> loaded containing h p ==> p + extent containing < WORD ==>
  untouched W p (p + extent containing) ==> admitted R W (input_registers r) h ==>
  ?u y g n o v.
    reaches (within ({p}) ({q}) (fetch h)) R W ({entry}) ({edge}) /\
    runs R W ({entry}) ({edge}) /\
    u {self.outputs[0]} = v /\ agreed (input_registers r) h v h /\
    (!i. 16 <= i ==> ~scratch i ==> u i = input_registers r i)
proof
  intro
  have local_ "!R W (r:num -> num) z c p (h:num -> num) nf vf. aligned p ==> loaded containing h p ==> p + extent containing < WORD ==> untouched W p (p + extent containing) ==> admitted R W (input_registers r) h ==> ?t. reaches (within ({p}) ({q}) (fetch h)) R W ({entry}) t /\ runs R W ({entry}) t /\ window_end ({p}) (input_registers r) h t"
  {{ note slice_ checked_slice; unfold_at slice_ [sliced_def]; assumption }}
  use local_ "R" "W" "r" "z" "c" "p" "h" "nf" "vf"
  use mach_cases "t"; unfold_at h8 [h9, window_end_def, window_at_def]
  unfold_at h6 [h9, h8, h11]; unfold_at h7 [h9, h8, h11]
  exists "x0" "x1" "x2" "x5" "x6" "v"; conjs >> assumption
qed
"""

    def witness(self):
        sp = 65536 - (self.stack or 0) // 16 * 16
        inputs = f"if i = 31 then {sp} else 1"
        for base, _, _ in self.views:
            inputs = f"if i = {base} then 131072 else {inputs}"
        return rf"""
theorem handoff_viable: ?R W r p h. handoff_ready containing R W r p h
proof
  have size_ "extent containing <= 16384" {{ rewrite [containing_size]; arith }}
  have space "16 <= 4096" {{ arith }}
  use entry_example "containing" "16"
  have first_ "!k. load k m 131072 = 0"
  {{ intro; apply entry_blank_load {{ assumption }} {{ arith }} }}
  have rest_ "!k j. load k m (131072 + j) = 0"
  {{ intro; apply entry_blank_load {{ assumption }} {{ arith }} }}
  exists "\i. T" "byte_in 65536 16" "\i. {inputs}" "4096" "m"
  unfold [handoff_ready_def]; split {{ assumption }}; split {{ assumption }}; split {{ assumption }}; split {{ assumption }}
  simp [admitted_def, input_registers_def, UPDATE_def, WORD_def, permits_def, byte_in_def, separate_def, first_, rest_]
    >> {{ conjs >> {{ {{ apply entry_blank {{ assumption }} {{ arith }} {{ unfold [WORD_def]; arith }} }}
      | {{ intro; {{ arith | absurd | simp | {{ split >> arith }} }} }} }} }}
qed
"""

    def proof(self):
        p = f"p + {self.offset}"
        q = f"{p} + {self.size}"
        target = f"p + {self.target}"
        entry, edge, arrival, moved = self.states()
        spill = ""
        if self.stack is not None:
            spill = rf"""
  have bound "v < WORD"
  {{ have law "agreed (input_registers r) h v h" {{ assumption }}
    unfold_at law [agreed_def]; unfold [WORD_def]; arith }}
  have store_fits "{target} + 4 + 4 < WORD" {{ arith }}
  have stored_sp "UPDATE u {self.dest} v 31 = r 31" {{ simp [UPDATE_def]; assumption }}
  have stored_v "UPDATE u {self.dest} v {self.dest} = v" {{ simp [UPDATE_def] }}
  use handoff_spill "R" "W" "UPDATE u {self.dest} v" "y" "g" "{target} + 4" "h" "n" "o" "{self.dest}" "{self.stack}" "r 31" "v"
  have moved "runs R W ({entry}) ({moved})"
  {{ apply handoff_step "R" "W" "{entry}" "{arrival}" >> assumption }}"""
        return self.instructions() + self.local() + self.witness() + rf"""
theorem checked_handoff: delivered_site containing
proof
  unfold [delivered_site_def]; split {{ apply checked_slice }}
  split {{ rewrite [containing_size]; arith }}
  split {{ rewrite [containing_size]; arith }}
  split {{ apply handoff_viable }}
  intro; unfold_at h1 [handoff_ready_def]
  use handoff_local "R" "W" "r" "z" "c" "p" "h" "nf" "vf"
  have keep "!i. 16 <= i ==> ~scratch i ==> u i = input_registers r i" {{ assumption }}
  have sp "u 31 = r 31"
  {{ have same "u 31 = input_registers r 31" {{ apply keep {{ arith }} {{ simp [scratch_def] }} }}
    simp [same, input_registers_def, UPDATE_def] }}
  use handoff_instructions "h" "p"
  have size_ "extent containing = {len(self.image)}" {{ apply containing_size }}
  have jump "WADD ({q}) {self.jump} = {target}"
  {{ have together "{q} = p + {self.branch}" {{ arith }}
    rewrite [together]; apply pc_back {{ unfold [WORD_def]; arith }} {{ arith }} }}
  have move_fits "{target} + 4 < WORD" {{ arith }}
  use handoff_move "R" "W" "u" "y" "g" "{q}" "h" "n" "o" "{self.jump}" "{target}" "{self.dest}" "{self.outputs[0]}" "v"
  have there "runs R W ({entry}) ({arrival})"
  {{ apply handoff_step "R" "W" "{entry}" "{edge}" >> assumption }}{spill}
  exists "u" "y" "g" "n" "o" "v"; conjs >>
    {{ assumption | {{ unfold [window_at_def]; conjs >> {{ simp | assumption }} }}
      | {{ apply handoff_step "R" "W" "{entry}" "{moved if spill else arrival}" >> assumption }} }}
qed
"""
