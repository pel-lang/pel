from dataclasses import dataclass
import json
import re

import component
from author.transfer import chain, gap, interval, literal
from verify import OUTPUT, Rejected, digest


def unique(pairs):
    result = dict(pairs)
    if len(result) != len(pairs):
        raise ValueError
    return result


def group(program, sites):
    symbols = {}
    copies = {}
    entries = []
    for site in sites:
        symbol = site["symbol"]
        if symbol not in symbols:
            _, symbols[symbol] = component.extract(program, symbol, True)
        mapping = site.copy()
        at = mapping.pop("offset")
        size = mapping["bytes"]
        key = json.dumps(mapping, sort_keys=True), symbols[symbol][at:at + size]
        offsets = copies.get(key)
        if offsets is None or at < offsets[-1] + size:
            offsets = copies[key] = []
            entries.append((mapping, offsets))
        offsets.append(at)
    return [dict(entry, offset=at[0]) if len(at) == 1 else dict(entry, offsets=at) for entry, at in entries]


def typed(compiler, text, count):
    page, = compiler.render(("policy.thy",), "window-page", text, OUTPUT)
    rules = page.decode("ascii")
    effect = r"(\r h t. T) wanted" if count == 1 else r"shown (\r h answer after. T)"
    checks = re.findall(r"^define (obligation_input_\d+) = ", rules, re.MULTILINE)
    if checks != [f"obligation_input_{i}" for i in range(len(checks))]:
        raise Rejected("expected consecutively numbered input obligations")
    requirements = " /\\ ".join(["available", *checks])
    if not {
        r"define available = ?r h. asked (\i. T) (\i. T) r h;",
        f"define callable = {requirements};",
        rf"define policy image = callable /\ viable asked /\ covered 18 asked {effect} 0 image;",
    }.issubset(rules.splitlines()):
        raise Rejected("expected an ordinary stackless declaration with one or two word results")
    return rules, len(checks)


def fixed_view(kind):
    return re.fullmatch(r"&\[u(?:8|16|32|64); [1-9][0-9]*\]", kind) is not None


def parameters(page):
    if page.stack != "0" or page.releases or page.acts or page.tables or page.ghosts or page.cleared:
        raise Rejected("use a read-only declaration with stack 0 and no effects")
    words = ("u8", "u16", "u32", "u64", "usize", "bool")
    results = page.row["results"]
    if not page.ensures or not 1 <= len(results) <= 2 or any(kind not in words for kind in results):
        raise Rejected("declare one or two word results with an ensures clause")
    slots = 0
    for _, name in page.parameters:
        if name in words or fixed_view(name):
            slots += 1
        elif name in ("&[u8]", "&[u16]", "&[u32]", "&[u64]"):
            slots += 2
        else:
            raise Rejected(f"unsupported input type for an instruction range: {name}")
    if not 1 <= slots <= 12:
        raise Rejected("expected one to twelve input words")
    return slots


@dataclass(frozen=True)
class Site:
    symbol: str
    offsets: tuple
    size: int
    inputs: tuple
    outputs: tuple
    image: bytes
    placement: dict
    guide: bytes | None = None
    clobbers: tuple = ()
    decision: tuple | None = None
    predicate = "sliced"

    @property
    def offset(self):
        return self.offsets[0]

    @classmethod
    def select(cls, program, page, data, *, guide=None):
        count = parameters(page)
        try:
            if len(data) > 4096:
                raise ValueError
            info = json.loads(data.decode("ascii"), object_pairs_hook=unique)
        except (ValueError, RecursionError):
            raise Rejected("expected one small JSON object with distinct site fields") from None
        has_handoff = isinstance(info, dict) and "handoff" in info
        if has_handoff:
            handoff = info.pop("handoff")
            if "entry" in info or "lookup" in info:
                raise Rejected("select a handoff separately from an entry or lookup")
        has_entry = isinstance(info, dict) and "entry" in info
        if has_entry:
            entry = info.pop("entry")
            if "lookup" in info:
                raise Rejected("specify a decision without a table lookup at entry")
        has_table = isinstance(info, dict) and "lookup" in info
        if has_table:
            target = info.pop("lookup")
        repeated = isinstance(info, dict) and "offsets" in info
        fields = {"symbol", "offsets" if repeated else "offset", "bytes", "inputs", "output", "program"}
        if not isinstance(info, dict) or info.keys() not in (fields, fields | {"clobbers"}):
            raise Rejected("the site needs symbol, offset, bytes, inputs, output and program")
        if info["program"] != digest(program):
            raise Rejected("the site was selected for a different executable")
        symbol = info["symbol"]
        if not isinstance(symbol, str) or len(symbol) > 255 or not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_0-9]+)*", symbol):
            raise Rejected("invalid containing symbol")
        size = info["bytes"]
        if type(size) is not int or size % 4 or not 4 <= size <= 512:
            raise Rejected("expected an aligned byte offset and one to 128 instructions")
        offsets = info["offsets"] if repeated else [info["offset"]]
        if repeated and (not isinstance(offsets, list) or not 2 <= len(offsets) <= 32):
            raise Rejected("expected two to 32 offsets for repeated instructions")
        if any(type(i) is not int or i < 0 or i % 4 for i in offsets):
            raise Rejected("expected an aligned byte offset and one to 128 instructions")
        if any(a + size > b for a, b in zip(offsets, offsets[1:])):
            raise Rejected("expected increasing offsets of nonoverlapping ranges")
        offset = offsets[0]
        inputs, output = info["inputs"], info["output"]
        if not isinstance(inputs, list) or len(inputs) != count:
            raise Rejected(f"expected {count} input registers in declaration order")
        decision = None
        if isinstance(output, dict):
            if repeated or has_table or guide is not None or page.row["results"] != ["bool"]:
                raise Rejected("use one boolean decision with a single instruction range")
            if set(output) != {"false", "true"}:
                raise Rejected("name the false and true byte offsets of the decision")
            exits = output["false"], output["true"]
            if (any(type(pc) is not int or pc % 4 for pc in exits)
                    or exits[0] == exits[1] or min(exits) <= offset or offset + size not in exits):
                raise Rejected("expected distinct aligned exits including the end of the range")
            decision = tuple(pc - offset for pc in exits)
            outputs = ()
        elif len(page.row["results"]) == 2:
            if not isinstance(output, list) or len(output) != 2:
                raise Rejected("expected two output registers in declaration order")
            outputs = tuple(output)
        else:
            outputs = (output,)
        slot = 0
        for _, kind in page.parameters:
            if inputs[slot] is None:
                raise Rejected("only an unused slice length can be null")
            slot += 2 if kind.startswith("&[") and not fixed_view(kind) else 1
        registers = [n for n in inputs if n is not None]
        if any(type(n) is not int or not (0 <= n < 16 or 19 <= n <= 28) for n in registers):
            raise Rejected("use input registers x0 to x15 or x19 to x28")
        clobbers = info.get("clobbers", [])
        if (not isinstance(clobbers, list) or ("clobbers" in info and not clobbers)
                or any(type(n) is not int or not 19 <= n <= 28 for n in clobbers)
                or clobbers != sorted(set(clobbers))):
            raise Rejected("list any extra clobbered registers once in increasing order, x19 to x28")
        if any(type(n) is not int or not (0 <= n < 16 or n in clobbers) for n in outputs):
            raise Rejected("use result registers x0 to x15 or explicitly clobbered registers")
        if len(set(registers)) != len(registers) or len(set(outputs)) != len(outputs):
            raise Rejected("use distinct inputs and distinct outputs")
        _, image = component.extract(program, symbol, True)
        if len(image) > 16384 or offsets[-1] + size > len(image):
            raise Rejected("the selected instructions must fit in one symbol of at most 16384 bytes")
        if decision is not None and offset + max(decision) + 4 > len(image):
            raise Rejected("both exits must point to instructions in the containing symbol")
        block = image[offset:offset + size]
        if any(image[i:i + size] != block for i in offsets[1:]):
            raise Rejected("the selected ranges must have identical instruction bytes")
        placement = component.match(program, symbol, image)
        if page.macos and placement["platform"] != "macos-arm64":
            raise Rejected("this declaration requires macOS")
        site = cls(symbol, tuple(offsets), size, tuple(inputs), outputs, image, placement, guide, tuple(clobbers), decision)
        if has_handoff:
            from author.handoff import Handoff

            return Handoff.bind(site, page, handoff)
        if has_entry:
            from author.entered import Entered

            return Entered.bind(site, page, entry)
        if has_table:
            from author.lookup import Lookup

            return Lookup.select_table(program, page, site, target)
        return site

    def link(self, program):
        return ["--linked", program, self.symbol], dict(Symbol=self.symbol)

    def statement(self, compiler, text):
        rules, checks = typed(compiler, text, 1 if self.decision else len(self.outputs))
        renamed = re.sub(r"\b(asked|wanted)\b", lambda m: "admitted" if m[0] == "asked" else "agreed", rules)
        source = declaration(renamed, self.offsets, self.size, self.inputs, self.outputs, self.clobbers,
                             bool(checks), self.decision)

        def submit(prover, model, policy, package):
            return self.produce(compiler, text, prover, model, policy, package, checks)

        return source.encode("ascii"), submit

    def padding(self, name, data, groups):
        return padding(name, data, groups)

    def produce(self, compiler, text, prover, model, policy, package, checks):
        end = self.offset + self.size
        block = self.image[self.offset:end]
        registers = ",".join("-" if n is None else str(n) for n in self.inputs)
        mode, source = ("window", text) if self.guide is None else ("guided-window", self.guide)
        output = ",".join(map(str, self.outputs))
        if self.decision is not None:
            output = "edges=" + ",".join(map(str, self.decision))
        candidate, pieces = compiler.render(
            ("candidate.thy", "pieces.txt"), mode, block, source, OUTPUT, registers, output,
            *([",".join(map(str, self.clobbers))] if self.clobbers else [])
        )
        if pieces:
            raise Rejected("the instruction range needs a separate lemma")
        imports = [*model, policy]
        code, _ = prover.build("slice", imports, [candidate])
        groups = {}
        fragments = []
        parts = []
        cursor = 0
        for i, at in enumerate(self.offsets):
            name = f"gap{i}" if len(self.offsets) > 1 else "before_span"
            fragments.append(self.padding(name, self.image[cursor:at], groups))
            if not i:
                fragments.append(literal("active_span", block))
            parts.extend([name, "active_span"])
            cursor = at + self.size
        fragments.append(self.padding("after_span", self.image[cursor:], groups))
        parts.append("after_span")
        fragments.append(interval("containing", parts, len(self.image), groups))
        if len(self.offsets) > 1:
            fragments.append(positions(parts, self.offsets))
        body, _ = prover.build("image", [*imports, code], ["".join(fragments).encode()])
        proof = placement(self.offsets, self.size, self.inputs, checks, self.decision)
        last, _ = prover.build("result", [*imports, code, body], [proof.encode()], "checked_slice")
        (package / "body.bin").write_bytes(self.image)
        return code, body, last


def padding(name, data, groups):
    if len(data) <= 512:
        return literal(name, data)
    return "".join(gap(name, data, groups))


def lengths(inputs):
    return [f"len{i}" for i, n in enumerate(inputs) if n is None]


def outcome_rules(typed, span, outputs, clobbers, decision=None):
    exclusions = "".join(f"~(i = {n}) ==> " for n in clobbers)
    if decision is None:
        values = "v" if len(outputs) == 1 else "v w"
        bindings = " /\\ ".join(f"u {n} = {v}" for n, v in zip(outputs, values.split()))
        result = rf"pc = p + {span} /\ {bindings}"
    else:
        no, yes = decision
        values = "v"
        result = rf"((v = 0 /\ pc = p + {no}) \/ (v = 1 /\ pc = p + {yes}))"
    return typed + rf"""

primrec window_at:
  (!u z c pc m nf vf p (r:num -> num) h {values}.
    window_at (Mach u z c pc m nf vf) p r h {values} <=>
      {result} /\ m = h /\
      (!i. 16 <= i ==> ~scratch i ==> {exclusions}u i = r i));

define window_end p (r:num -> num) (h:num -> num) t =
  ?{values}. window_at t p r h {values} /\ agreed r h {values} h;

"""


def declaration(typed, offsets, span, inputs, outputs, clobbers, checked, decision=None):
    guard = "callable /\\ " if checked else ""
    extra = lengths(inputs)
    variables = "".join(f" {name}" for name in extra)
    witness = "?" + variables.lstrip() + ". " if extra else ""
    args = "r"
    for i, n in enumerate(inputs):
        value = f"len{i}" if n is None else f"(r {n})"
        args = f"(UPDATE {args} {i} {value})"
    head = typed + f"\ndefine input_registers (r:num -> num){variables} = {args};\n"
    if decision and min(decision) < span:
        head += "define cut_fetch x (f:num -> instr) q = if q = x then Undefined else f q;\n"
    text = outcome_rules(head, span, outputs, clobbers, decision)
    membership = rf"{guard}viable (\R W r h. {witness}admitted R W (input_registers r{variables}) h)"
    if len(offsets) > 1:
        clauses = " /\\\n  ".join(f"copy_at image {i}" for i in offsets)
        text += f"define copy_at image pos =\n{outcome('pos', span, variables)}\n"
        return text + f"define sliced image =\n  {membership} /\\\n  {clauses};\n"
    return text + f"define sliced image =\n  {membership} /\\\n{outcome(offsets[0], span, variables, decision)}"


def outcome(offset, span, variables, decision=None):
    fetch = f"within (p + {offset}) (p + {offset} + {span}) (fetch h)"
    if decision and min(decision) < span:
        fetch = f"cut_fetch (p + {offset} + {min(decision)}) ({fetch})"
    exit_bound = f"  {offset + max(decision)} + 4 <= extent image /\\\n" if decision else ""
    return rf"""  {offset} + {span} <= extent image /\
{exit_bound}  (!R W (r:num -> num) z c p (h:num -> num) nf vf{variables}.
    aligned p ==> loaded image h p ==> p + extent image < WORD ==>
    untouched W p (p + extent image) ==> admitted R W (input_registers r{variables}) h ==>
    ?t. reaches ({fetch}) R W (Mach r z c (p + {offset}) h nf vf) t /\
        runs R W (Mach r z c (p + {offset}) h nf vf) t /\
        window_end (p + {offset}) (input_registers r{variables}) h t);
"""


def positions(parts, offsets):
    proof = [r"""
theorem suffix_load: !x y h p.
  loaded (join x y) h p ==> loaded y h (p + extent x)
proof
  intro
  have both "loaded x h p /\ loaded y h (p + extent x)" { apply grouped_load; assumption }
  cases both; assumption
qed
"""]
    for i, offset in enumerate(offsets):
        tail = chain(parts[2 * i + 1:])
        if i:
            base = f"p + {offsets[i - 1]} + extent active_span"
            prev = f"apply suffix_load; apply position{i - 1}; assumption"
        else:
            base = "p"
            prev = "unfold_at h1 [containing_parts]; assumption"
        proof.append(rf"""
theorem position{i}: !h p. loaded containing h p ==> loaded ({tail}) h (p + {offset})
proof
  intro
  have addr "p + {offset} = {base} + extent gap{i}" {{ rewrite [gap{i}_size, active_span_size]; arith }}
  rewrite [addr]; apply suffix_load; {prev}
qed

theorem copy{i}: !h p. loaded containing h p ==> loaded active_span h (p + {offset})
proof
  intro
  have both "loaded active_span h (p + {offset}) /\ loaded ({chain(parts[2 * i + 2:])}) h (p + {offset} + extent active_span)"
    {{ apply grouped_load; apply position{i}; assumption }}
  cases both; assumption
qed
""")
    return "".join(proof)


def repeat_at(offsets):
    items = []
    for i, offset in enumerate(offsets):
        check = f"""apply safe_copy
    {{ rewrite [containing_size]; arith }}
    {{ intro; unfold_at h1 [aligned_def]; unfold [aligned_def]; exists "k + {offset // 4}"; arith }}
    {{ apply copy{i} }}"""
        items.append(f"split {{ {check} }}" if i + 1 < len(offsets) else check)
    return "\n  ".join(items)


def safe_copy(span):
    return rf"""
theorem safe_copy: !pos.
  pos + {span} <= extent containing ==>
  (!p. aligned p ==> aligned (p + pos)) ==>
  (!h p. loaded containing h p ==> loaded active_span h (p + pos)) ==>
  copy_at containing pos
proof
  intro
  unfold [copy_at_def]; split {{ assumption }}
  intro
  have aligned_entry "aligned (p + pos)" {{ apply h2; assumption }}
  have ready "installed (list0 Nil) (fetch h) (p + pos)"
    {{ apply region_installed {{ assumption }} {{ apply h3; assumption }} }}
{run_proof("pos", span, "h7")}
qed
"""


FIRST_EXIT = r"""
theorem cut_subset: !x f p. cut_fetch x f p = Undefined \/ f p = cut_fetch x f p
proof
  intro; unfold [cut_fetch_def]; cases "p = x"
  { left; simp }
  { right; simp }
qed

theorem decision_returns: !x lo hi R W r z c p h nf vf P.
  untouched W lo hi ==>
  returns (cut_fetch x (within lo hi (fetch h))) R W (Mach r z c p h nf vf) P ==>
  ?t. reaches (cut_fetch x (within lo hi (fetch h))) R W (Mach r z c p h nf vf) t /\
      runs R W (Mach r z c p h nf vf) t /\ P t
proof
  intro; unfold_at h2 [returns_def]
  exists "t"; split { assumption }
  have path "reaches (within lo hi (fetch h)) R W (Mach r z c p h nf vf) t"
    { apply widen "cut_fetch x (within lo hi (fetch h))" "R" "W" "Mach r z c p h nf vf" "t" { assumption }
      intro; apply cut_subset }
  split
  { note dyn reaches_runs "within lo hi (fetch h)" "R" "W" "Mach r z c p h nf vf" "t"
    apply dyn "h"
    { intro; simp [memory_def] }
    { intro1; intro1; intro1; apply fetch_fixed "W" >> assumption } }
  { assumption }
qed

"""


def placement(offsets, span, inputs, checks, decision=None):
    facts = "".join(f", fact_input_{i}" for i in range(checks))
    guard = f"split {{ simp [callable_def, inhabited{facts}] }}\n  " if checks else ""
    variables = "".join(f" {name}" for name in lengths(inputs))
    witnesses = "".join(f' "r {i}"' for i, n in enumerate(inputs) if n is None)
    initial = "r"
    for i, n in enumerate(inputs):
        if n is not None:
            initial = f"(UPDATE {initial} {n} (r {i}))"
    opening = rf"""
theorem region_installed: !h p.
  aligned p /\ loaded active_span h p ==> installed (list0 Nil) (fetch h) p
proof
  unfold [active_span_def, list0_def]
  repeat {{ apply load_word {{ compute [understood_def, names18_def, names18_in_def, names18_at_def, decode_def, reg_def, sext_def, word_def] | simp [understood_def, names18_def, names18_in_def, names18_at_def, decode_def, wdecode_def, reg_def, sext_def, word_def] }} }}
  intro; apply load_nil >> assumption
qed

theorem region_entry: !p (r:num -> num) (h:num -> num) z c nf vf{variables}.
  at0 p (input_registers r{variables}) h (Mach r z c p h nf vf)
proof
  intro; apply arrive0 >> {{ simp [input_registers_def, UPDATE_def] >> {{ intro; ifs >> {{ arith | simp }} }} }}
qed

"""
    if decision and min(decision) < span:
        opening += FIRST_EXIT
    if len(offsets) > 1:
        opening += safe_copy(span)
    start = opening + rf"""theorem checked_slice: sliced containing
proof
  unfold [sliced_def]
  {guard}split
  {{ unfold [viable_def]; note live inhabited; unfold_at live [available_def]
    exists "{initial}" "h"{witnesses}
    simp [admitted_def, input_registers_def, UPDATE_def] >> {{ unfold_at h1 [admitted_def]; conjs >> assumption }} }}
"""
    if len(offsets) > 1:
        return start + "  " + repeat_at(offsets) + "\nqed\n"
    offset = offsets[0]
    exits = "  split { arith }\n" if decision else ""
    return start + rf"""  rewrite [containing_size]
  split {{ arith }}
{exits}  intro
  have aligned_entry "aligned (p + {offset})" {{ unfold_at h1 [aligned_def]; unfold [aligned_def]; exists "k + {offset//4}"; arith }}
  have in_text "loaded (join before_span (join active_span after_span)) h p" {{ unfold_at h2 [containing_parts]; assumption }}
  have pieces "loaded before_span h p /\ loaded (join active_span after_span) h (p + extent before_span)"
    {{ apply grouped_load; assumption }}
  unfold_at pieces [before_span_size]
  have ready "installed (list0 Nil) (fetch h) (p + {offset})"
    {{ apply region_installed {{ assumption }} {{ have both "loaded active_span h (p + {offset}) /\ loaded after_span h (p + {offset} + extent active_span)" {{ apply grouped_load; assumption }}; cases both; assumption }} }}
{run_proof(offset, span, "h4", decision)}
qed
"""


def run_proof(offset, span, untouched, decision=None):
    stopped = decision and min(decision) < span
    finish = "decision_returns" if stopped else "from_returns"
    ready = "apply at_decision; assumption" if stopped else "assumption"
    return rf"""  have protected "untouched W (p + {offset}) (p + {offset} + {span})"
    {{ unfold [untouched_def]; intro; unfold_at {untouched} [untouched_def]; apply {untouched} "q" >> {{ arith | assumption }} }}
  have inside "installed (list0 Nil) (within (p + {offset}) (p + {offset} + {span}) (fetch h)) (p + {offset})"
    {{ apply installed_within {{ assumption }} {{ arith }} {{ unfold [list0_def, size_def]; arith }} }}
  have ready_here "ready0 (within (p + {offset}) (p + {offset} + {span}) (fetch h)) (p + {offset})"
    {{ unfold [ready0_def]; have ready_pair "code0 (within (p + {offset}) (p + {offset} + {span}) (fetch h)) (p + {offset}) /\ installed Nil (within (p + {offset}) (p + {offset} + {span}) (fetch h)) (p + {offset} + {span})" {{ apply cut0; assumption }}; cases ready_pair; assumption }}
  apply {finish} {{ assumption }}
  apply run_window {{ {ready} }} {{ arith }} {{ assumption }} {{ apply region_entry }}"""
