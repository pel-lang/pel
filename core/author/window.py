from dataclasses import dataclass
import json
import re
import shutil

import component
from author.transfer import gap, interval, literal
from verify import OUTPUT, Rejected, digest


def unique(pairs):
    result = dict(pairs)
    if len(result) != len(pairs):
        raise ValueError
    return result


def parameters(page):
    if page.stack != "0" or page.releases or page.acts or page.tables or page.ghosts or page.cleared:
        raise Rejected("use a read-only declaration with stack 0 and no effects")
    words = ("u8", "u16", "u32", "u64", "usize", "bool")
    results = page.row["results"]
    if not page.ensures or not 1 <= len(results) <= 2 or any(kind not in words for kind in results):
        raise Rejected("declare one or two word results with an ensures clause")
    slots = 0
    for _, name in page.parameters:
        if name in words:
            slots += 1
        elif name in ("&[u8]", "&[u16]", "&[u32]", "&[u64]"):
            slots += 2
        else:
            raise Rejected(f"unsupported input type for an instruction range: {name}")
    if not 1 <= slots <= 8:
        raise Rejected("expected one to eight input words")
    return slots


@dataclass(frozen=True)
class Site:
    symbol: str
    offset: int
    size: int
    inputs: tuple
    outputs: tuple
    image: bytes
    placement: dict
    guide: bytes | None = None

    predicate = "sliced"

    @classmethod
    def select(cls, program, page, data, *, guide=None):
        count = parameters(page)
        try:
            if len(data) > 4096:
                raise ValueError
            info = json.loads(data.decode("ascii"), object_pairs_hook=unique)
        except (ValueError, RecursionError):
            raise Rejected("expected one small JSON object with distinct site fields") from None
        if not isinstance(info, dict) or info.keys() != {"symbol", "offset", "bytes", "inputs", "output", "program"}:
            raise Rejected("the site needs symbol, offset, bytes, inputs, output and program")
        if info["program"] != digest(program):
            raise Rejected("the site was selected for a different executable")
        symbol = info["symbol"]
        if not isinstance(symbol, str) or len(symbol) > 255 or not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_0-9]+)*", symbol):
            raise Rejected("invalid containing symbol")
        offset, size = info["offset"], info["bytes"]
        if type(offset) is not int or type(size) is not int or offset < 0 or offset % 4 or size % 4 or not 4 <= size <= 512:
            raise Rejected("expected an aligned byte offset and one to 128 instructions")
        inputs, output = info["inputs"], info["output"]
        if not isinstance(inputs, list) or len(inputs) != count:
            raise Rejected(f"expected {count} input registers in declaration order")
        if len(page.row["results"]) == 2:
            if not isinstance(output, list) or len(output) != 2:
                raise Rejected("expected two output registers in declaration order")
            outputs = tuple(output)
        else:
            outputs = (output,)
        if any(type(n) is not int or not (0 <= n < 16 or 19 <= n <= 28) for n in inputs):
            raise Rejected("use input registers x0 to x15 or x19 to x28")
        if any(type(n) is not int or not 0 <= n < 16 for n in outputs):
            raise Rejected("use result registers x0 to x15")
        if len(set(inputs)) != count or len(set(outputs)) != len(outputs):
            raise Rejected("use distinct inputs and distinct outputs")
        _, image = component.extract(program, symbol, True)
        if len(image) > 16384 or offset + size > len(image):
            raise Rejected("the selected instructions must fit in one symbol of at most 16384 bytes")
        placement = component.match(program, symbol, image)
        if page.macos and placement["platform"] != "macos-arm64":
            raise Rejected("this declaration requires macOS")
        return cls(symbol, offset, size, tuple(inputs), outputs, image, placement, guide)

    def link(self, program):
        return ["--linked", program, self.symbol], dict(Symbol=self.symbol)

    def statement(self, compiler, text):
        page, = compiler.render(("policy.thy",), "page", text, OUTPUT)
        rules = page.decode("ascii")
        effect = r"(\r h t. T) wanted" if len(self.outputs) == 1 else r"shown (\r h answer after. T)"
        if not {
            r"define available = ?r h. asked (\i. T) (\i. T) r h;",
            "define callable = available;",
            rf"define policy image = callable /\ viable asked /\ covered 18 asked {effect} 0 image;",
        }.issubset(rules.splitlines()):
            raise Rejected("expected an ordinary stackless declaration with one or two word results")
        renamed = re.sub(r"\b(asked|wanted)\b", lambda m: "admitted" if m[0] == "asked" else "agreed", rules)
        source = declaration(renamed, self.offset, self.size, self.inputs, self.outputs)

        def submit(prover, model, policy, package):
            self.produce(compiler, text, prover, model, policy, package)

        return source.encode("ascii"), submit

    def produce(self, compiler, text, prover, model, policy, package):
        end = self.offset + self.size
        block = self.image[self.offset:end]
        registers = ",".join(map(str, self.inputs))
        mode, source = ("window", text) if self.guide is None else ("guided-window", self.guide)
        candidate, pieces = compiler.render(
            ("candidate.thy", "pieces.txt"), mode, block, source, OUTPUT, registers, ",".join(map(str, self.outputs))
        )
        if pieces:
            raise Rejected("the instruction range needs a separate lemma")
        imports = [*model, policy]
        code, _ = prover.build("slice", imports, [candidate])
        groups = {}
        before = padding("before_span", self.image[:self.offset], groups)
        after = padding("after_span", self.image[end:], groups)
        parts = ["before_span", "active_span", "after_span"]
        image = before + literal("active_span", block) + after + interval("containing", parts, len(self.image), groups)
        body, _ = prover.build("image", [*imports, code], [image.encode()])
        proof = placement(self.offset, self.size, self.inputs)
        last, _ = prover.build("result", [*imports, code, body], [proof.encode()], "checked_slice")
        for i, part in enumerate([*model[3:], code, body, last]):
            shutil.copyfile(part.path, package / f"{i:03}.holproof")
        (package / "body.bin").write_bytes(self.image)


def padding(name, data, groups):
    if len(data) <= 512:
        return literal(name, data)
    return "".join(gap(name, data, groups))


def declaration(typed, offset, span, inputs, outputs):
    args = "r"
    for i, n in enumerate(inputs):
        args = f"(UPDATE {args} {i} (r {n}))"
    values = "v" if len(outputs) == 1 else "v w"
    bindings = " /\\ ".join(f"u {n} = {v}" for n, v in zip(outputs, values.split()))
    return typed + rf"""
define input_registers (r:num -> num) = {args};

primrec window_at:
  (!u z c pc m nf vf p (r:num -> num) h {values}.
    window_at (Mach u z c pc m nf vf) p r h {values} <=>
      pc = p + {span} /\ {bindings} /\ m = h /\
      (!i. 16 <= i ==> ~scratch i ==> u i = r i));

define window_end p (r:num -> num) (h:num -> num) t =
  ?{values}. window_at t p r h {values} /\ agreed r h {values} h;

define sliced image =
  viable (\R W r h. admitted R W (input_registers r) h) /\
  {offset} + {span} <= extent image /\
  (!R W (r:num -> num) z c p (h:num -> num) nf vf.
    aligned p ==> loaded image h p ==> p + extent image < WORD ==>
    untouched W p (p + extent image) ==> admitted R W (input_registers r) h ==>
    ?t. reaches (within (p + {offset}) (p + {offset} + {span}) (fetch h)) R W (Mach r z c (p + {offset}) h nf vf) t /\
        runs R W (Mach r z c (p + {offset}) h nf vf) t /\
        window_end (p + {offset}) (input_registers r) h t);
"""


def placement(offset, span, inputs):
    initial = "r"
    for i, n in enumerate(inputs):
        initial = f"(UPDATE {initial} {n} (r {i}))"
    return rf"""
theorem region_installed: !h p.
  aligned p /\ loaded active_span h p ==> installed (list0 Nil) (fetch h) p
proof
  unfold [active_span_def, list0_def]
  repeat {{ apply load_word {{ compute [understood_def, names18_def, names18_in_def, names18_at_def, decode_def, reg_def, sext_def, word_def] }} }}
  intro; apply load_nil >> assumption
qed

theorem region_entry: !p (r:num -> num) (h:num -> num) z c nf vf.
  at0 p (input_registers r) h (Mach r z c p h nf vf)
proof
  intro; apply arrive0 >> {{ simp [input_registers_def, UPDATE_def] >> {{ intro; ifs >> {{ arith | simp }} }} }}
qed

theorem checked_slice: sliced containing
proof
  unfold [sliced_def]
  split
  {{ unfold [viable_def]; note live inhabited; unfold_at live [available_def]
    exists "{initial}" "h"; unfold_at h1 [admitted_def]
    simp [admitted_def, input_registers_def, UPDATE_def] >> {{ conjs >> assumption }} }}
  rewrite [containing_size]
  split {{ arith }}
  intro
  have aligned_entry "aligned (p + {offset})" {{ unfold_at h1 [aligned_def]; unfold [aligned_def]; exists "k + {offset//4}"; arith }}
  have in_text "loaded (join before_span (join active_span after_span)) h p" {{ unfold_at h2 [containing_parts]; assumption }}
  have pieces "loaded before_span h p /\ loaded (join active_span after_span) h (p + extent before_span)"
    {{ apply grouped_load; assumption }}
  unfold_at pieces [before_span_size]
  have ready "installed (list0 Nil) (fetch h) (p + {offset})"
    {{ apply region_installed {{ assumption }} {{ have both "loaded active_span h (p + {offset}) /\ loaded after_span h (p + {offset} + extent active_span)" {{ apply grouped_load; assumption }}; cases both; assumption }} }}
  have protected "untouched W (p + {offset}) (p + {offset} + {span})"
    {{ unfold [untouched_def]; intro; unfold_at h4 [untouched_def]; apply h4 "q" >> {{ arith | assumption }} }}
  have inside "installed (list0 Nil) (within (p + {offset}) (p + {offset} + {span}) (fetch h)) (p + {offset})"
    {{ apply installed_within {{ assumption }} {{ arith }} {{ unfold [list0_def, size_def]; arith }} }}
  have ready_here "ready0 (within (p + {offset}) (p + {offset} + {span}) (fetch h)) (p + {offset})"
    {{ unfold [ready0_def]; have ready_pair "code0 (within (p + {offset}) (p + {offset} + {span}) (fetch h)) (p + {offset}) /\ installed Nil (within (p + {offset}) (p + {offset} + {span}) (fetch h)) (p + {offset} + {span})" {{ apply cut0; assumption }}; cases ready_pair; assumption }}
  apply from_returns {{ assumption }}
  apply run_window {{ assumption }} {{ arith }} {{ assumption }} {{ apply region_entry }}
qed
"""
