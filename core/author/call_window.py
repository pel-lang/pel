from dataclasses import dataclass
import re
import struct

import component
from author import pipeline, retained, window
from author.retained_code import Proof, decode, path_steps, pc
from author.transfer import decoded, literal, sequence
from check import linked as placement
from verify import OUTPUT, Rejected


def word(data, i):
    return struct.unpack_from("<I", data, i)[0]


def boundary(data):
    if not 0 < len(data) <= 512 or len(data) % 4:
        raise Rejected("expected a caller of at most 128 words")
    if word(data, 0) & 0xffc003ff != 0xd10003ff:
        return None
    ops = {0: decode(word(data, 0))}
    start = 4
    saves = []
    while start < len(data) and word(data, start) & 0xffe003e0 == 0xa90003e0:
        ops[start] = op = decode(word(data, start))
        saves.append(op.args[2:])
        start += 4
    registers = [r for a, b, *_ in saves for r in (a, b) if r != 31]
    if 30 not in registers or len(set(registers)) != len(registers) or min(registers) < 19:
        raise Rejected("expected disjoint saves of the link and preserved registers")
    if start < len(data) and word(data, start) & 0xffc003ff == 0x910003fd:
        ops[start] = decode(word(data, start))
        start += 4
    returns = [j for j in range(start, len(data), 4) if word(data, j) == 0xd65f03c0]
    if len(returns) != 1:
        return None
    end = returns[0] - 4 * (1 + len(saves))
    if end <= start or word(data, returns[0] - 4) != word(data, 0) ^ 0x40000000:
        raise Rejected("expected a shared exit restoring the caller frame")
    for pos in range(end, returns[0] + 4, 4):
        ops[pos] = decode(word(data, pos))
    if any(op.op != "Ldp" or op.args[1] != 1 for pos, op in ops.items() if end <= pos < returns[0] - 4):
        raise Rejected("expected a register restore at the exit")
    if sorted(op.args[2:] for pos, op in ops.items() if pos >= end and op.op == "Ldp") != sorted(saves):
        raise Rejected("the restored registers differ from those saved")
    return start, end, sorted(registers), ops


@dataclass(frozen=True)
class Route(pipeline.LinkedSlices):
    caller: pipeline.Region
    helper: pipeline.Region
    placement: dict

    predicate = "routed"

    @classmethod
    def select(cls, program, caller, helper):
        site, target = pipeline.regions(program, (caller, helper), ("caller", "helper"))
        call = pipeline.branch(site, target)
        located = component.match(program, caller, site.data)
        located.update(helper=component.match(program, helper, target.data), call=call - site.offset)
        route = cls(site, target, located)
        _, records = placement.check_regions(program, route.names, route.image)
        located.update(regions=records)
        return route

    @property
    def helpers(self):
        return (self.helper,)

    @property
    def span(self):
        return self.order[-1].end

    @property
    def gap(self):
        return self.order[-1].offset - self.order[0].end

    @property
    def endpoints(self):
        return self.caller.name, self.helper.name, self.caller.offset, self.helper.offset

    def framed(self):
        shared = boundary(self.caller.data)
        if shared is None:
            return PathRoute.select_path(self)
        start, end, saved, ops = shared
        if not start <= self.placement["call"] < end:
            return PathRoute.select_path(self)
        if self.span >= 1 << 20 or len(self.caller.data) - start + len(self.helper.data) > 512:
            raise Rejected("expected at most 128 body words within one megabyte")
        return FramedRoute(self.caller, self.helper, self.placement, start, ops, end, saved)

    def propose(self, generated):
        room = self.framed().room
        return replace_stack(generated, 0, room)

    def law(self, compiler, text):
        law, room, effect = retained.declaration(compiler, text, self.caller.offset)
        if effect != "promises 18 wanted":
            raise Rejected("expected one result for the linked call")
        a, b = self.order
        formula = rf"""
define routed image =
  viable (\R W r h. asked R W r h /\ (!i. i < 31 ==> r i < WORD)) /\
  (?caller_bytes helper_bytes.
    image = {pipeline.layout(self.order)} /\
    extent caller_bytes = {len(self.caller.data)} /\ extent helper_bytes = {len(self.helper.data)} /\
    (!padding. extent padding = {self.gap} ==>
      direct (regions_join {a.label}_bytes (regions_join padding {b.label}_bytes)) /\
      guarded (regions_join {a.label}_bytes (regions_join padding {b.label}_bytes))));
"""
        return law + (pipeline.RULES / "layout.thy").read_bytes() + formula.encode(), room

    def statement(self, compiler, text):
        law, room = self.law(compiler, text)

        def submit(prover, model, policy, package):
            route = self.framed()
            if route.room != room:
                raise Rejected("supply the caller's stack size")
            return route.generate(compiler, text, law, room, prover, [*model, policy], package)

        return law, submit


@dataclass(frozen=True)
class AllocatedRoute(Route):
    start: int
    frame: dict

    @property
    def begin(self):
        return self.caller.offset + self.start

    @property
    def room(self):
        return next(op.args[0] for op in self.frame.values() if op.op == "Subsp")

    @property
    def corridor(self):
        a, b = self.order
        return f"join {a.label}_body (join padding {b.label}_body)"

    extra = ()

    def generate(self, compiler, text, law, room, prover, imports, package):
        parts = []

        def build(name, source, *goal):
            part, _ = prover.build(name, [*imports, *parts], [source], *goal)
            parts.append(part)

        for rule in ("transfer", "retained", "calm/runs", "retained_stack", "join_layout", *self.extra):
            build(rule.replace("/", "_"), (pipeline.RULES / f"{rule}.thy").read_bytes())
        bodies = self.bodies(compiler, text, law, room, build)
        build("candidate", (bodies + self.finish(room)).encode(), "checked_route")
        (package / "body.bin").write_bytes(self.image)
        return parts

    def decode(self):
        head = sequence([op.term for at, op in self.frame.items() if at < self.start])
        prefix = decoded("prefix_body", head, self.caller.data[:self.start])
        active = decoded("active_body", "caller_steps", self.caller.data[self.start:])
        active = active.replace("unfold [active_body_def]", "unfold [active_body_def, caller_steps_def]")
        helper = decoded("helper_body", "leaf_steps", self.helper.data)
        helper = helper.replace("unfold [helper_body_def]", "unfold [helper_body_def, leaf_steps_def]")
        result = prefix + active + helper
        a, b = self.order
        result += literal("packet", self.image)
        result += rf"""
define caller_body = join prefix_body active_body;
theorem caller_body_size: extent caller_body = {len(self.caller.data)}
proof rewrite [caller_body_def, grouped_size, prefix_body_size, active_body_size] qed

theorem packet_shape: packet = {pipeline.layout(self.order).replace('_bytes', '_body')}
proof simp [packet_def, caller_body_def, prefix_body_def, active_body_def, helper_body_def, regions_join_def, join_def] qed

theorem corridor_size: !padding. extent padding = {self.gap} ==> extent ({self.corridor}) = {self.span}
proof intro; rewrite [grouped_size, caller_body_size, helper_body_size, h1] qed

define in_place f p =
  installed ({head}) f {pc(self.caller.offset)} /\
  installed caller_steps f {pc(self.begin)} /\
  installed leaf_steps f {pc(self.helper.offset)};

theorem corridor_installed: !padding h p.
  extent padding = {self.gap} ==> aligned p ==> loaded ({self.corridor}) h p ==>
  in_place (within p (p + {self.span}) (fetch h)) p
proof
  intro
  have text_ "loaded {a.label}_body h p /\ loaded (join padding {b.label}_body) h (p + extent {a.label}_body)"
    {{ apply grouped_load; assumption }}
  unfold_at text_ [{a.label}_body_size]
  have more_ "loaded padding h (p + {a.end}) /\ loaded {b.label}_body h (p + {a.end} + extent padding)"
    {{ apply grouped_load; assumption }}
  unfold_at more_ [h1, add_assoc]
  have caller_ "loaded caller_body h {pc(self.caller.offset)}" {{ assumption }}
  unfold_at caller_ [caller_body_def]
  have both_ "loaded prefix_body h {pc(self.caller.offset)} /\ loaded active_body h ({pc(self.caller.offset)} + extent prefix_body)"
    {{ apply grouped_load; assumption }}
  unfold_at both_ [prefix_body_size, add_assoc]
  unfold [in_place_def]
"""
        for i, (prefix, pos, defs) in enumerate((
            ("prefix", self.caller.offset, "size_def"),
            ("active", self.begin, "caller_steps_def, size_def"),
            ("helper", self.helper.offset, "leaf_steps_def, size_def"),
        )):
            result += ("  split\n" if i < 2 else "") + rf"""  {{ apply installed_within
    {{ apply {prefix}_body_decoded
      {{ unfold_at h2 [aligned_def]; unfold [aligned_def]; exists "k + {pos//4}"; arith }} {{ assumption }} }}
    {{ arith }} {{ unfold [{defs}]; arith }} }}
"""
        return result + "qed\n"


    def finish(self, room):
        return rf"""
theorem certify_gap: !padding. extent padding = {self.gap} ==>
  direct ({self.corridor}) /\ guarded ({self.corridor})
proof
  intro
  have span "extent ({self.corridor}) = {self.span}" {{ apply corridor_size; assumption }}
  split
  {{ unfold [direct_def]; intro
    apply from_returns {{ assumption }}
    rewrite [span]
    apply direct_body {{ assumption }} {{ assumption }} {{ unfold_at h4 [span]; assumption }}
    apply corridor_installed "padding" >> assumption }}
  unfold [guarded_def]; intro
  have input "asked R W r h" {{ assumption }}; unfold_at input [asked_def]
  apply guarded_inside "{room}" "{self.corridor}" "promises 18 wanted r h" "R" "W" "r" "z" "c" "p" "{pc(self.caller.offset)}" "h" "nf" "vf" "lo" "g" "k"
    {{ rewrite [span]
      apply protected_body {{ assumption }} {{ assumption }} {{ unfold_at h4 [span]; assumption }}
      apply corridor_installed "padding" >> assumption }}
    {{ intro; apply promised_top "18" "wanted" "r" "h" >> {{ assumption | arith }} }}
    {{ assumption }} {{ assumption }} {{ assumption }} {{ assumption }} {{ assumption }} {{ assumption }} {{ assumption }} {{ assumption }} {{ assumption }} {{ assumption }} {{ assumption }}
qed

theorem checked_route: routed packet
proof
  unfold [routed_def]
  split
  {{ unfold [viable_def]; have exists_ "frame_possible" {{ apply frame_entry }}; unfold_at exists_ [frame_possible_def]; exists "r" "h"; split >> assumption }}
  exists "caller_body" "helper_body"
  split {{ apply packet_shape }} split {{ apply caller_body_size }} split {{ apply helper_body_size }}
  intro; rewrite [chain_join]; apply certify_gap; assumption
qed
"""


@dataclass(frozen=True)
class PathRoute(AllocatedRoute):
    leaf: dict
    extra = ("foreign", "retained_access")

    @classmethod
    def select_path(cls, route):
        if route.span >= 1 << 20 or len(route.caller.data) + len(route.helper.data) > 512:
            raise Rejected("expected at most 128 body words within one megabyte")
        caller, helper = route.caller, route.helper
        try:
            ops = path_steps(caller.data)
            leaf = path_steps(helper.data)
        except ValueError as error:
            raise Rejected(str(error)) from error
        frames = [at for at, op in ops.items() if op.op == "Subsp"]
        if len(frames) != 1 or frames[0] >= route.placement["call"]:
            raise Rejected("expected one allocation before the linked call")
        return cls(caller, helper, route.placement, 0, ops, leaf)

    def bodies(self, compiler, text, policy, room, build):
        area = re.findall(rb"ordinary \(r (\d+)\) \((\d+|r \d+(?: \* [248])?)\) h", policy)
        slots = {int(i): width.decode() for i, width in area}
        fixed = (int(size) for size in slots.values() if size.isdecimal())
        top = room + (max(fixed, default=0) + 15) // 16 * 16
        definitions = [s.decode() + "_def" for s in re.findall(rb"^define (policy_spec_\w+)", policy, re.M)]
        caller = sequence([op.term for op in self.frame.values()])
        helper = sequence([op.term for op in self.leaf.values()])
        steps = rf"""
define caller_steps = {caller};
define leaf_steps = {helper};
define frame_possible = ?r h. asked (\i. T) (\i. T) r h /\ (!i. i < 31 ==> r i < WORD);
theorem frame_entry: frame_possible
proof
  unfold [frame_possible_def]; exists "(\i. if i = 31 then {top} else 0)" "(\x. 0)"
  unfold [asked_def, permits_def, ordinary_def, separate_def]
  simp [WORD_def]; conjs >> {{ intro; {{ arith | {{ have ne "~(i = 31)" {{ arith }}; simp }} }} }}
qed
"""
        build("layout", (steps + self.decode()).encode())
        plain = PathProof(self, room, slots, definitions, False).section()
        guarded = PathProof(self, room, slots, definitions, True).section()
        return plain + guarded


@dataclass(frozen=True)
class FramedRoute(AllocatedRoute):
    end: int
    saved: list

    @property
    def exit(self):
        return self.caller.offset + self.end

    def bodies(self, compiler, text, policy, room, build):
        bare = replace_stack(text, room, 0)
        rules, _ = window.typed(compiler, bare, 1)
        rules = re.sub(r"\basked\b", "admitted", rules)
        rules = re.sub(r"\bwanted\b", "agreed", rules)
        spec = window.outcome_rules(rules.split("define available", 1)[0], self.exit, (0,), self.saved)
        spec += r"define frame_possible = ?r h. asked (\i. T) (\i. T) r h /\ (!i. i < 31 ==> r i < WORD);" + "\n"
        body = self.caller.data[self.start:]
        route = f"{self.begin},{self.end-self.start},{len(body)},{self.helper.offset}"
        regs = ",".join(map(str, self.saved))
        candidate, pieces = compiler.render(
            ("candidate.thy", "pieces.txt"), "call-window", body + self.helper.data, bare,
            OUTPUT, route, regs
        )
        if pieces:
            raise Rejected("the linked body needs a separate lemma")
        spec += """theorem register_choice: !p x y. x < WORD ==> y < WORD ==> (if p then x else y) < WORD
proof intro; cases "p" >> simp qed
"""
        build("segment", spec.encode() + candidate)
        build("layout", self.decode().encode())
        build("middle", self.middle(room, rules, candidate).encode())
        plain = Frame(self, room, False).section()
        guarded = Frame(self, room, True).section()
        return plain + guarded

    def middle(self, room, rules, candidate):
        base = f"DIFF (r 31) {room}"
        inputs = f"(UPDATE r 31 ({base}))"
        excluded = "".join(f"~(i = {i}) ==> " for i in self.saved)
        held = f"!i. 16 <= i ==> ~scratch i ==> {excluded}q i = {inputs} i"
        defs = ["ready0_def", "code0_def"]
        defs.extend(n.decode() + "_def" for n in re.findall(rb"^define (batch0_\d+|part\d+) ", candidate, re.M))
        specs = re.findall(r"^define (spec_\w+)", rules, re.M)
        aliases = "".join(f", {s}_def, policy_{s}_def" for s in specs)
        slots = dict(re.findall(r"ordinary \(r (\d+)\) \((\d+)\) h", rules))
        facts = []
        rewrite = ""
        for reg, size in slots.items():
            facts.append(rf"""  have saved{reg} "ordinary (r {reg}) {size} m"
    {{ apply stack_input "{base}" "{room}" "h" >> assumption }}""")
        fields = dict.fromkeys(re.findall(r"load (\d+) h \(\(r (\d+)\) \+ (\d+)\)", rules))
        fields.update({(w, r, ""): None for w, r in re.findall(r"load (\d+) h \(r (\d+)\)", rules)})
        for i, (width, reg, off) in enumerate(fields):
            if reg in slots:
                at = f"r {reg} + {off}" if off else f"r {reg}"
                facts.append(rf"""  have same{i} "load {width} m ({at}) = load {width} h ({at})"
    {{ apply stack_load "r {reg}" "{slots[reg]}" "{base}" "{room}" >> {{ assumption | arith }} }}""")
                rewrite += f", same{i}"
        return rf"""
theorem stack_input: !b n h a k m.
  separate a k b n ==> framed (byte_in b n) h m ==> ordinary a k h ==> ordinary a k m
proof
  intro; unfold_at h3 [ordinary_def]; unfold [ordinary_def]
  split {{ assumption }} intro
  have eq "m (a + i) = h (a + i)"
  {{ unfold_at h2 [framed_def]; apply h2; unfold_at h1 [separate_def]; unfold [byte_in_def]
    cases h1 >> {{ intro; arith }} }}
  rewrite [eq]; apply h4; assumption
qed

theorem stack_load: !a k b n h m w o.
  separate a k b n ==> framed (byte_in b n) h m ==> a <= o ==> o + w <= a + k ==>
  load w m o = load w h o
proof
  intro; apply load_same; intro
  unfold_at h2 [framed_def]; apply h2
  unfold_at h1 [separate_def]; unfold [byte_in_def]
  cases h1 >> {{ intro; arith }}
qed

theorem fixed_stack: !f p. ready0 f p ==> ready0 (hushed f) p
proof
  intro
  unfold_at h1 [{", ".join(defs)}]
  unfold [{", ".join(defs)}]
  conjs >> {{ simp | {{ apply hushed_is {{ assumption }} {{ simp [keeps_sp_def, akeeps_sp_def] }} }} }}
qed

theorem through_segment: !r h f p R W m (u:num -> num) z c nf vf P.
  ready0 f p ==> p + {self.span} < WORD ==> asked R W r h ==>
  framed (byte_in ({base}) {room}) h m ==>
  at0 p {inputs} m (Mach u z c {pc(self.begin)} m nf vf) ==>
  (!v q y d i j. q 0 = v ==> ({held}) ==> q 31 = {base} ==> wanted r h v m ==>
      returns f R W (Mach q y d {pc(self.exit)} m i j) P) ==>
  returns f R W (Mach u z c {pc(self.begin)} m nf vf) P
proof
  intro
  have initial "asked R W r h" {{ assumption }}; unfold_at initial [asked_def]
{chr(10).join(facts)}
  have legal "admitted R W {inputs} m"
  {{ simp [admitted_def, UPDATE_def{aliases}{rewrite}] >> {{ conjs >> {{ assumption | arith }} }} }}
  apply follow "window_end p {inputs} m"
  {{ apply run_window >> assumption }}
  apply mach_induct; intro
  have hit "window_end p {inputs} m (Mach x0 x1 x2 x3 x4 x5 x6)" {{ assumption }}
  unfold_at hit [window_end_def, window_at_def]
  have pc_ "x3 = {pc(self.exit)}" {{ assumption }}
  have mem_ "x4 = m" {{ assumption }}
  have eq_ "{held.replace('q i', 'x0 i')}" {{ assumption }}
  rewrite [pc_, mem_]; apply h6 "v" {{ assumption }} {{ assumption }}
  {{ have sp_ "x0 31 = {inputs} 31" {{ apply eq_ >> {{ simp [scratch_def] | arith }} }}
    simp_at sp_ [UPDATE_def]; assumption }}
  have done_ "agreed {inputs} m v m" {{ assumption }}
  unfold_at done_ [agreed_def, UPDATE_def, select_no{aliases}{rewrite}]
  unfold [wanted_def{aliases}]; exists "h"
  split {{ unfold_at h4 [framed_def]; assumption }}
  conjs >> {{ assumption | simp }}
qed
"""


def replace_stack(text, old, new):
    label = str(old).encode()
    result, n = re.subn(rb"(?m)^([ \t]*stack[ \t]+)" + label + rb"$", rb"\g<1>" + str(new).encode(), text)
    if n != 1:
        raise Rejected("supply one declaration with an explicit stack size")
    return result


class Frame(Proof):
    def __init__(self, route, room, protected):
        ops = {route.caller.offset + pos: op for pos, op in route.frame.items()}
        super().__init__(route.caller.data, route.caller.offset, room, "promises 18 wanted", frame=ops)
        self.route = route
        self.protected = protected

    def section(self):
        relation = "returns f R W"
        name = "direct_body"
        if self.protected:
            name = "protected_body"
            relation = f"calms (byte_in ({self.b}) {self.room}) f (off_stack R ({self.b}) (r 31)) (off_stack W ({self.b}) (r 31))"
        self.lines = [
            f"""theorem {name}: !f R W (r:num -> num) z c p (h:num -> num) nf vf.
    asked R W r h ==> (!i. i < 31 ==> r i < WORD) ==> p + {self.route.span} < WORD ==>
    in_place f p ==>
    {relation} (Mach r z c {pc(self.entry)} h nf vf) (promises 18 wanted r h)
proof
  intro
  have original "asked R W r h" {{ assumption }}
  unfold_at h4 [in_place_def]
  have active "installed caller_steps f {pc(self.route.begin)}" {{ assumption }}
  have ready "ready0 f p" {{ unfold [ready0_def]; apply placed_steps >> assumption }}
  unfold_at active [caller_steps_def, installed_def, add_assoc]
  unfold_at h4 [installed_def, add_assoc]
  unfold_at h1 [asked_def]"""
        ]
        self.add('have width "WORD = 18446744073709551616" { rewrite [WORD_def] }')
        self.add(f'have full "r 31 = {self.room} + {self.b}" {{ apply diff_spec; assumption }}')
        self.add(f'have topped "r 31 = {self.b} + {self.room}" {{ arith }}')
        self.add(f'have floor "MOD ({self.b}) 16 = 0" {{ apply stack_floor "{self.b}" "{self.room // 16}" "r 31" >> {{ assumption | arith }} }}')
        for reg in self.registers:
            self.add(f'have reg{reg} "r {reg} < WORD" {{ apply h2; arith }}')
        self.walk(self.entry, stop=self.route.begin)
        self.framed()
        ready = "apply fixed_stack; assumption" if self.protected else "assumption"
        self.add(f'apply through_segment "r" "h" {{ {ready} }} {{ assumption }} {{ assumption }} {{ assumption }}')
        self.add('  { apply arrive0 >> { simp [put_apply] | { intro; simp [put_apply] >> { ifs >> arith } } } }')
        self.add("intro")
        self.walk(self.route.exit)
        return "\n".join(self.lines) + "\nqed\n"

    def end(self):
        self.add('apply transfer_return "r 30" { assumption } { simp [put_apply] }')
        if self.protected:
            self.add("apply calms_leave")
        self.add(f'unfold [promises_def]; exists "v" "{self.store}"; split')
        excluded = "".join(f"~(i = {i}) ==> " for i in self.registers)
        self.add(f'{{ have saved_ "!i. 16 <= i ==> ~scratch i ==> {excluded}q i = (UPDATE r 31 ({self.b})) i" {{ assumption }}')
        restores = "".join(f'cases "i = {reg}" {{ simp [put_apply] }}; ' for reg in self.registers)
        self.add('  unfold [observed_def]; conjs >> { simp [put_apply] | { intro; cases "i = 31" { simp [put_apply]; arith }; '
                 + restores + f'have eq_ "q i = (UPDATE r 31 ({self.b})) i" {{ apply saved_ >> {{ assumption | arith }} }}; '
                 + 'simp [put_apply, eq_] } } }')
        self.add("assumption")


class PathProof(Proof):
    def __init__(self, route, room, slots, definitions, protected):
        caller, helper = route.caller.offset, route.helper.offset
        ops = {caller + at: op for at, op in route.frame.items()}
        ops.update({helper + at: op for at, op in route.leaf.items()})
        super().__init__(route.caller.data, caller, room, "promises 18 wanted", helper, frame=ops)
        self.protected = protected
        self.slots = slots
        self.span = route.span
        self.definitions = ", ".join(["wanted_def", *definitions])

    def section(self):
        return super().section(span=self.span)

    def wanted(self):
        self.add(f'unfold [{self.definitions}]; exists "h"; split {{ assumption }}')
        self.add("simp; conjs >> { arith | { intro; { arith | { ifs >> arith } } } | { ifs >> arith } }")

    def load(self, pos, i):
        if i.op == "Ldst":
            size, _, t, n, _, off = i.args
            targets, k = [t], 1 << size
        elif i.op == "Ldp":
            _, _, t, u, n, _, off = i.args
            targets, k = [t, u], 8
        else:
            raise Rejected(f"expected a fixed field at byte {pos}")
        base = self.word[n]
        slot = next((k for r, k in self.slots.items() if base == f"r {r}"), None)
        if slot is None or 31 in targets or len(set(targets)) != len(targets):
            raise Rejected(f"expected an input field at byte {pos}")
        if slot.isdecimal() and off + k * len(targets) > int(slot):
            raise Rejected(f"read beyond input at byte {pos}")
        slot = f"({slot})"
        self.framed()
        self.add(f'have limit{pos} "{base} + {slot} < WORD" {{ have area "ordinary ({base}) {slot} h" {{ assumption }}; unfold_at area [ordinary_def]; assumption }}')
        for idx, reg in enumerate(targets):
            at = off + k * idx
            self.add(f'have cell{pos}_{idx} "load {k} ({self.store}) ({base} + {at}) = load {k} h ({base} + {at}) /\\ load {k} h ({base} + {at}) < WORD"')
            self.add(f'  {{ apply field_word "{base}" "{slot}" "{self.b}" "{self.room}" >> {{ assumption | arith | {{ note sizes read_limits; arith }} }} }}')
            self.add(f"simp_at cell{pos}_{idx}")
            self.word[reg] = f"load {k} h ({base} + {at})" if at else f"load {k} h ({base})"
        if i.op == "Ldp":
            self.add(f'apply step_pair_load_near "2" "8" "{t}" "{u}" "{n}" "{off}" "{base}" "{base} + {off}" "{self.word[t]}" "{self.word[u]}" "p + {pos + 4}"')
            self.add("  { assumption } { simp [put_apply] } { arith } { simp } { apply wadd_small >> arith } { arith }")
        else:
            self.add(f'apply step_load_near "{size}" "1" "{k}" "{t}" "{n}" "{off}" "{base}" "{base} + {off}" "{self.word[t]}" "p + {pos + 4}"')
            self.add("  { assumption } { simp [put_apply] } { arith } { simp [pow2_num] } { apply wadd_small >> arith } { arith }")
        permission = "R"
        if self.protected and self.word[31] != self.b:
            top = "r 31" if self.store == "h" else f"{self.b} + {self.room}"
            permission = f"off_stack R ({self.b}) ({top})"
        self.add(f'  {{ apply narrow_read "{permission}" "{base}" "{slot}" {{ {{ assumption | {{ apply field_permits "{base}" "{slot}" "{self.b}" "{self.room}" >> {{ assumption | arith }} }} }} }} {{ arith }} }}')
        self.add("  { arith } { arith } { simp [aldv_def] } { arith }")
        if i.op == "Ldp":
            self.add("  { simp [aldv_def, add_assoc] } { arith }")
        self.add("  { assumption }")
