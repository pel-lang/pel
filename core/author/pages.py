import argparse
import contextlib
import re
import shutil
import sys
import tempfile
from dataclasses import dataclass
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import component
import offer
from author import bookends, capacity, counts, page_call, page_memory, scopes, stack_moves, unmap
from verify import MODEL, ROOT, Prover, Rejected, Worker, basis, theory_files


CORE = Path(__file__).resolve().parents[1]


def sources(
    blocks, unmaps=False, operands=False, pairs=False, moves=False, frame=False, ordinary=False,
    memory=False,
):
    common = {"clear", "minus", "ghost", "rings"}
    selected = []
    found = set()

    def move(text, names=None):
        def extract(match):
            name = match[1].decode("ascii")
            if names is not None and name not in names:
                return match[0]
            selected.append(match[0])
            found.add(name)
            return b""

        return re.sub(
            rb"^(?:define|datatype|primrec) (\w+)\b[^;]*;",
            extract,
            text,
            flags=re.MULTILINE,
        )

    _, parts = next(theory_files(ROOT / "prover/theories", ["bridge"]))
    bridge = [move(part, common) for part in parts]
    if found != common:
        raise Rejected("cannot locate the page model definitions")
    theory = CORE / "proof"
    regions = move(
        (theory / "regions.thy").read_bytes(),
        {"add_region", "grant_region", "revoke_region"}
        | ({"visits"} if frame else set()),
    )
    replies = move((theory / "replies.thy").read_bytes())
    mappings = move((theory / "mappings.thy").read_bytes())
    rules = [regions, replies, mappings, (theory / "locations.thy").read_bytes()]
    if blocks or unmaps or operands or moves:
        rules.append(move((theory / "page_size.thy").read_bytes()))
        rules.append(move((theory / "stages.thy").read_bytes()))
    if operands:
        rules.append(move((theory / "counts.thy").read_bytes()))
    if unmaps:
        rules.append(move((theory / "release_status.thy").read_bytes()))
        rules.append(move((theory / "unmap.thy").read_bytes()))
    if moves:
        rules.append(move((theory / "stack_moves.thy").read_bytes()))
    if pairs:
        rules.append(move((theory / "lifetimes.thy").read_bytes()))
    if frame:
        for name in ("bookends", "ledger", "settle", "reserved", "scopes", "wrapper", "capacity"):
            rules.append(move((theory / (name + ".thy")).read_bytes()))
    if ordinary:
        rules.append(move((theory / "page_call.thy").read_bytes()))
    if memory:
        rules.append(move((theory / "page_memory.thy").read_bytes()))
    return b"\n\n".join(selected), bridge, rules


@dataclass(frozen=True)
class Piece:
    at: int

    def limit(self, platform):
        return 0

    def demand(self, platform):
        return f"site_at {self.at} {self.test(platform)} image"


@dataclass(frozen=True)
class Count(Piece):
    stop: int
    stack: bool
    value: int

    def span(self, platform):
        return self.stop - self.at

    def test(self, platform):
        return counts.test(self.stack, self.value, self.span(platform))

    def submit(self, name, platform, code):
        return counts.point(name, self.stack, self.value, code)


@dataclass(frozen=True)
class Moves(Piece):
    ops: tuple

    def span(self, platform):
        return len(self.ops) * 4

    def test(self, platform):
        return f"({stack_moves.test(self.ops)})"

    def submit(self, name, platform, code):
        return stack_moves.point(name, self.ops, code)


@dataclass(frozen=True)
class Site(Piece):
    action: str
    width: int = 0
    bad: int = 0
    slot: int = 0
    status: int = 8

    @property
    def unmaps(self):
        return self.action in ("unmap", "unmap_value")

    @property
    def gate(self):
        if self.unmaps:
            return 8 if self.width == 1 else 12
        return 40 if self.width == 1 else 44

    def span(self, platform):
        gate = 16 if platform == "linux" else 12
        if self.unmaps:
            return self.gate + gate + (20 if self.action == "unmap_value" else 16)
        return self.gate + gate + 4 if self.width else gate

    def test(self, platform):
        if self.unmaps:
            return unmap.test(platform, self)
        if self.width:
            cap = (1 << 63) // self.width
            return f"{platform}_allocate {self.width} {cap} {self.gate} {self.span(platform)} {self.bad - self.at}"
        return f"{platform}_{self.action}"

    def limit(self, platform):
        if self.unmaps:
            return self.at + self.span(platform)
        return self.bad + 4 if self.width else 0

    def demand(self, platform):
        end = self.limit(platform)
        if end:
            return f"mapped_block {self.at} {end} ({self.test(platform)}) image"
        return super().demand(platform)

    def submit(self, name, platform, code):
        if self.unmaps:
            return unmap.generate(name, platform, self, code, block)
        if self.width:
            return allocation(name, platform, self, code)
        return point(name, platform, self.action, code)


@dataclass(frozen=True)
class Pair:
    initial: Count
    take: Site
    final: Count
    free: Site

    def demand(self, platform):
        initial, take, final, free = self.initial, self.take, self.final, self.free
        stack = "T" if initial.stack else "F"
        both = "T" if free.action == "unmap_value" else "F"
        tail = free.gate + (16 if platform == "linux" else 12)
        if (
            initial.stack != final.stack
            or initial.value != final.value
            or take.width != free.width
            or take.bad != free.at + tail + 12
            or initial.stop != take.at
            or final.stop != free.at
        ):
            raise Rejected("the allocation and cleanup do not agree")
        cap = (1 << 63) // take.width
        return (
            f"{platform}_pages {stack} {initial.value} {take.width} {cap} "
            f"{free.slot} {free.status} {both} {initial.at} {take.at} "
            f"{take.gate} {take.span(platform)} {final.at} {free.at} "
            f"{free.gate} {tail} {free.span(platform)} image"
        )

    def prove(self, platform):
        initial, take, final, free = self.initial, self.take, self.final, self.free
        offsets = [initial.at, take.at, final.at, free.at]
        aligned = "\n    ".join(
            f'{{ apply shifted_address {{ assumption }} {{ unfold [aligned_def]; exists "{offset // 4}"; arith }} }}'
            for offset in offsets
        )
        return f"""unfold [{platform}_pages_def]
    apply page_pair_intro "{initial.span(platform)}" "{final.span(platform)}" "{take.bad - take.at}"
    {{ simp }} {{ apply {platform}_sp }}
    {{ arith }} {{ arith }} {{ arith }}
    {{ assumption }}
    {{ unfold_at checked{take.at} [{platform}_allocate_def]; simp; assumption }}
    {{ assumption }}
    {{ unfold_at checked{free.at} [{platform}_unmap_def]; simp; assumption }}
    intro; conjs
    {aligned}"""


def policy(platform, sites, pairs=(), frame=None, ordinary=False, memory=False):
    clauses = [site.demand(platform) for site in (*sites, *pairs)]
    if frame is not None:
        clauses.extend(bookends.predicates(frame))
        if ordinary:
            model = page_memory if memory else page_call
            clauses.extend(["definition_ok", model.demand(platform, frame)])
        else:
            clauses.append(scopes.demand(platform, frame))
        clauses.append(capacity.demand(platform, frame))
    return "define mapped_sites image = " + " /\\ ".join(clauses) + ";\n"


def literal(data):
    return "".join(f"Byte {x} (" for x in data) + "End" + ")" * len(data)


def point(name, platform, action, data):
    linux = platform == "linux"
    selector = 8 if linux else 16
    ring = 0 if linux else 16
    number = {
        ("linux", "acquire"): 222,
        ("linux", "release"): 215,
        ("macos", "acquire"): 197,
        ("macos", "release"): 73,
    }[platform, action]
    flags = 34 if linux else 4098
    kind = f"{platform}_{action}"
    if linux:
        continuation = (
            "Cons (Ext (AddI 1 0 1 31 0 4095)) (Cons (Ext (Csel 1 1 1 7 31 0 3)) Nil)"
        )
    else:
        continuation = "Cons (Ext (Csel 1 0 0 7 0 31 2)) Nil"
    program = f"Cons (Movz {selector} {number}) (Cons Undefined ({continuation}))"
    memory = (
        "".join(f"if x = {i} then {b} else " for i, b in enumerate(data, start=4)) + "0"
    )
    if action == "acquire":
        args = f"if i = 1 then 4096 else if i = 2 then 3 else if i = 3 then {flags} else if i = 4 then 18446744073709551615 else 0"
        take = "left; simp [request_pages_def, UPDATE_def]"
    else:
        args = "if i = 0 then 65536 else if i = 1 then 4096 else 0"
        take = "right; unfold [release_pages_def]; simp [UPDATE_def, WORD_def, permits_def]; intro; arith"
    return f"""
define {name} = {literal(data)};

theorem {name}_decoded: !h p.
  aligned p /\\ loaded {name} h p ==> installed ({program}) (fetch h) p
proof
  unfold [{name}_def]
  repeat {{ apply load_word {{ compute [understood_def, names18_def, names18_in_def, names18_at_def, decode_def, reg_def, sext_def, word_def] }} }}
  intro; apply load_nil >> assumption
qed

theorem {name}_checked: {kind} {name}
proof
  unfold [{kind}_def, page_site_def]; conjs
  {{ simp [{name}_def, extent_def] }}
  {{ exists "\\x. {memory}" "\\i. {args}" "\\i. T" "\\i. 65536 <= i" "\\p n. p = 65536 /\\ n = 4096"
    conjs
    {{ simp [{name}_def, loaded_def] }}
    {{ unfold [untouched_def]; intro; arith }}
    {{ unfold [page_request_def]; {take} }} }}
  {{ intro
    have decoded "installed ({program}) (fetch h) p" {{ apply {name}_decoded >> assumption }}
    unfold_at decoded [installed_def]
    have trap "rings {ring} h (p + 4)"
    {{ have raw "loaded {name} h p" {{ assumption }}
      unfold_at raw [{name}_def]
      apply packet_ring "{data[0]}" "{data[1]}" "{data[2]}" "{data[3]}" "{literal(data[8:])}" >> assumption }}
    have step "p + 8 = p + 4 + 4" {{ arith }}
    have next "p + 12 = p + 4 + 4 + 4" {{ arith }}
    apply {platform}_page_event >> {{ assumption | {{ rewrite [step, next]; assumption }} }} }}
qed
"""


def allocation(name, platform, site, data):
    linux = platform == "linux"
    selector, create, flags, remove, ring = (
        (8, 222, 34, 215, 0) if linux else (16, 197, 4098, 73, 16)
    )
    gate = site.gate
    span = len(data)
    width = site.width
    k = width.bit_length() - 1
    cap = (1 << 63) // width
    q = gate - 24
    bad = site.bad - site.at
    off = bad - span + 4
    empty = span - q - 4
    instructions = [
        f"Ext (LogI 1 1 8 31 1 {k + 1} 0)",
        "Cmp 1 8",
        "Movz 7 12",
        f"Bhs {bad - 12}",
    ]
    if k:
        instructions.append(f"Ext (AddR 1 0 0 0 1 31 1 {k})")
    instructions.extend(
        [
            "Movz 0 0",
            f"Cbz 1 {empty}",
            "Movz 2 3",
            f"Movz 3 {flags}",
            "Ext (Movw 1 0 4 0 0)",
            "Movz 5 0",
            f"Movz {selector} {create}",
            "Undefined",
        ]
    )
    if linux:
        instructions.extend(["Ext (AddI 1 0 1 31 0 4095)", "Ext (Csel 1 1 1 7 31 0 3)"])
    else:
        instructions.append("Ext (Csel 1 0 0 7 0 31 2)")
    instructions.append(f"Ext (Cbr 1 1 7 {off})")
    scale = (
        "left; simp"
        if k == 0
        else "right; conjs { simp } { apply code_window >> { arith | assumption } } { apply wadd_small >> arith }"
    )
    program, memory, header = block(name, site, data, ring, instructions)
    return f"""{header}
theorem {name}_checked: {site.test(platform)} {name}
proof
  unfold [{platform}_allocate_def, map_block_def]; conjs
  {{ simp [{name}_def, extent_def] }}
  {{ exists "\\x. {memory}"; simp [{name}_def, loaded_def] }}
  intro
  have code "installed ({program}) (fetch h) p" {{ apply {name}_decoded >> assumption }}
  simp_at code [installed_def, add_assoc]
  apply at_return "base" "length" {{ assumption }}
  apply map_prefix "{k}" "{width}" "{cap}" "{bad - 12}" "p + {bad}" "p + {q}" "{empty}" "p + {span}" "p + {gate}"
  {{ simp [page_stride_def] }}
  {{ apply code_window >> {{ arith | {{ simp [add_assoc]; assumption }} }} }}
  {{ apply code_window >> {{ arith | {{ simp [add_assoc]; assumption }} }} }}
  {{ apply code_window >> {{ arith | {{ simp [add_assoc]; assumption }} }} }}
  {{ apply code_window >> {{ arith | {{ simp [add_assoc]; assumption }} }} }}
  {{ arith }} {{ apply wadd_small >> arith }}
  {{ unfold [page_scale_def]; {scale} }}
  {{ apply code_window >> {{ arith | {{ simp [add_assoc]; assumption }} }} }}
  {{ apply code_window >> {{ arith | {{ simp [add_assoc]; assumption }} }} }}
  {{ arith }} {{ apply wadd_small >> arith }}
  {{ apply code_window >> {{ arith | {{ simp [add_assoc]; assumption }} }} }}
  {{ apply code_window >> {{ arith | {{ simp [add_assoc]; assumption }} }} }}
  {{ apply code_window >> {{ arith | {{ simp [add_assoc]; assumption }} }} }}
  {{ apply code_window >> {{ arith | {{ simp [add_assoc]; assumption }} }} }}
  {{ arith }} {{ arith }} {{ simp }}
  intro
  apply page_branch "p + {gate} + 4" "{ring}" "page_request {selector} {create} {flags} {remove} owns" "{selector}" "{create}" "base" "length" "{platform}_page_answer" "R" "W" "Mach u F F (p + {gate}) h n o" "UPDATE u {selector} {create}" "h" "p + {gate} + {span - gate - 4}" "{off}"
  {{ apply {platform}_page_event >> {{ assumption | arith | {{ apply {name}_trap; assumption }} | {{ simp [add_assoc]; assumption }} }} }}
  {{ apply request_bound_{platform} }}
  {{ assumption }} {{ arith }} {{ arith }}
  {{ simp [add_assoc]; assumption }}
  {{ apply wadd_small >> arith }} {{ apply wadd_small >> arith }}
qed
"""


def block(name, site, data, ring, instructions):
    gate = site.gate
    program = (
        "".join(f"Cons ({i}) (" for i in instructions) + "Nil" + ")" * len(instructions)
    )
    memory = (
        "".join(f"if x = {i} then {b} else " for i, b in enumerate(data, start=4)) + "0"
    )
    prefix = literal(data[:gate])
    suffix = literal(data[gate:])
    header = f"""
define {name} = {literal(data)};

theorem {name}_decoded: !h p.
  aligned p /\\ loaded {name} h p ==> installed ({program}) (fetch h) p
proof
  unfold [{name}_def]
  repeat {{ apply load_word {{ compute [understood_def, names18_def, names18_in_def, names18_at_def, decode_def, reg_def, sext_def, word_def] }} }}
  intro; apply load_nil >> assumption
qed

theorem {name}_trap: !h p. loaded {name} h p ==> rings {ring} h (p + {gate} + 4)
proof
  intro
  have same "join ({prefix}) ({suffix}) = {name}" {{ simp [join_def, {name}_def] }}
  have code "loaded (join ({prefix}) ({suffix})) h p" {{ rewrite [same]; assumption }}
  have both "loaded ({prefix}) h p /\\ loaded ({suffix}) h (p + extent ({prefix}))"
  {{ apply grouped_load; assumption }}
  have len "extent ({prefix}) = {gate}" {{ simp [extent_def] }}
  unfold_at both [len]
  apply packet_ring "{data[gate]}" "{data[gate + 1]}" "{data[gate + 2]}" "{data[gate + 3]}" "{literal(data[gate + 8 :])}" >> assumption
qed
"""
    return program, memory, header


def pieces(platform, sites, body, pairs=(), frame=None, ordinary=False, memory=False):
    declarations = []
    parts = []
    packets = {}
    checks = []
    previous = 0

    def gap(data):
        for i in range(0, len(data), 128):
            chunk = data[i : i + 128]
            name = f"gap{len(parts)}"
            declarations.append(f"define {name} = {literal(chunk)};\n")
            parts.append((name, len(chunk)))

    for site in sites:
        size = site.span(platform)
        end = site.at + size
        if site.at < previous or size <= 0 or site.at % 4 or size % 4:
            raise Rejected("page sites must be disjoint and instruction-aligned")
        if end > len(body) or site.limit(platform) > len(body):
            raise Rejected("a page operation extends past the end of the image")
        gap(body[previous : site.at])
        code = body[site.at : end]
        key = site.test(platform), code
        if key not in packets:
            name = f"transfer{len(packets)}"
            declarations.append(site.submit(name, platform, code))
            packets[key] = name
        packet = packets[key]
        checks.append((site, len(parts), packet))
        parts.append((packet, size))
        previous = end

    if ordinary:
        if frame is None or previous != frame.wrapper or previous >= len(body):
            raise Rejected("expected the called body immediately after the wrapper")
        parts.append(("body", len(body) - previous))
    else:
        gap(body[previous:])
    for i in reversed(range(len(parts))):
        tail = f"rest{i + 1}" if i + 1 < len(parts) else "End"
        declarations.append(f"define rest{i} = join {parts[i][0]} {tail};")
    image = "".join(f"join {name} (" for name, _ in parts) + "End" + ")" * len(parts)
    declarations.append(f"define emitted = {image};\n")
    statements = ["theorem covered_sites: mapped_sites emitted", "proof"]
    rest = ", ".join(f"rest{i}_def" for i in range(len(parts)))
    statements.append(
        f'  have same "rest0 = emitted" {{ rewrite [emitted_def, {rest}]; simp }}'
    )
    statements.append(
        '  have at0 "suffix_at 0 rest0 emitted" { rewrite [same]; apply whole_suffix }'
    )
    offset = 0
    for i, (name, size) in enumerate(parts):
        offset += size
        tail = f"rest{i + 1}" if i + 1 < len(parts) else "End"
        statements.append(f"  unfold_at at{i} [rest{i}_def]")
        statements.append(f'  have at{i + 1} "suffix_at {offset} {tail} emitted"')
        statements.append(
            f'  {{ apply next_suffix "{offset - size}" "{name}" {{ assumption }} {{ simp [{name}_def, extent_def] }} }}'
        )
    statements.append(
        f'  have total "extent emitted = {len(body)}" {{ apply suffix_end; assumption }}'
    )
    for site, index, packet in checks:
        goal = site.demand(platform).removesuffix(" image")
        statements.append(f'  have checked{site.at} "{goal} emitted"')
        steps = []
        if site.limit(platform):
            steps.append("unfold [mapped_block_def]; split { rewrite [total]; simp }")
        tail = f"rest{index + 1}" if index + 1 < len(parts) else "End"
        steps.append(
            f'apply suffix_site "{tail}" "{packet}" {{ assumption }} {{ apply {packet}_checked }}'
        )
        statements.append("  { " + "\n    ".join(steps) + " }")
    for pair in pairs:
        goal = pair.demand(platform).removesuffix(" image")
        statements.append(f'  have paired{pair.initial.at} "{goal} emitted"')
        statements.append("  { " + pair.prove(platform) + " }")
    if frame is not None:
        statements.append(bookends.prove(frame))
        statements.append(scopes.prove(platform, frame, pairs))
        statements.append(capacity.prove(platform, frame))
        if ordinary:
            model = page_memory if memory else page_call
            statements.append(model.prove(platform, frame))
            statements.append('  have correct "definition_ok" { apply source_valid }')
    statements.append("  unfold [mapped_sites_def]; conjs >> assumption")
    statements.append("qed")
    return "\n".join(declarations + statements) + "\n"


def read_sites(texts, platform):
    sites = []
    end = 0
    for text in texts:
        if op := re.fullmatch(r"(acquire|release)@([0-9]{1,7})", text):
            site = Site(int(op[2]), op[1])
        elif op := re.fullmatch(r"map([1248])@([0-9]{1,7}):([0-9]{1,7})", text):
            site = Site(int(op[2]), "map", int(op[1]), int(op[3]))
            if site.bad % 4 or site.bad <= site.at + site.span(platform):
                raise Rejected(
                    "select a distinct forward failure instruction after the allocation"
                )
        else:
            raise Rejected(
                "expected acquire@OFFSET, release@OFFSET or mapWIDTH@START:FAIL"
            )
        if site.at % 4 or site.at < end:
            raise Rejected("give disjoint instruction-aligned sites in order")
        sites.append(site)
        end = site.at + site.span(platform)
        if max(site.bad + 4, end) >= 1 << 20:
            raise Rejected("a site exceeds the supported image size")
    if not sites:
        raise Rejected("select at least one site")
    return sites


def read_body(args):
    if args.linked:
        program, symbol = args.linked
        data = Path(program).read_bytes()
        _, body = component.extract(data, symbol, True)
        if component.match(data, symbol, body)["platform"] != args.platform + "-arm64":
            raise Rejected("the linked program targets another platform")
    elif args.image is not None:
        body = args.image.read_bytes()
    else:
        raise Rejected("select a machine image with --image or --linked")
    if not 0 < len(body) < 1 << 20 or len(body) % 4:
        raise Rejected("expected a nonempty sequence of AArch64 instructions")
    return body


def request(platform, sites, pairs=(), frame=None, definition=None, memory=False):
    if definition is not None and frame is None:
        raise Rejected("the page body needs a complete wrapper")
    ordinary = definition is not None
    transfers = [s for s in sites if isinstance(s, Site)]
    definitions, bridge, rules = sources(
        any(s.width for s in transfers),
        any(s.unmaps for s in transfers),
        any(isinstance(s, Count) for s in sites),
        bool(pairs),
        any(isinstance(s, Moves) for s in sites),
        frame is not None,
        ordinary,
        memory,
    )
    goal = policy(platform, sites, pairs, frame, ordinary, memory).encode()
    claim = b"\n".join([definitions, *([definition] if ordinary else []), goal])
    return claim, bridge, rules, definitions if ordinary else None


def prepare(binaries, recipe, local=None, submission=None):
    claim, bridge, rules, prefix = recipe
    with (
        tempfile.TemporaryDirectory() as tmp,
        contextlib.closing(Worker(binaries / "pel-prover", "--worker")) as worker,
    ):
        prover = Prover(worker, Path(tmp))
        model = basis(prover, ROOT / "prover/theories", MODEL[:4])
        policy_node, _ = prover.build("policy", model[:3], [claim])
        if local is not None:
            for section in [*model[:3], policy_node]:
                shutil.copyfile(section.path, local / section.path.name)
            (local / "predicate").write_bytes(b"mapped_sites\n")
        if submission is None:
            return
        out, body, script = submission
        common = policy_node
        if prefix is not None:
            common, _ = prover.build("framework", model[:3], [prefix])
        support = [*model, common]
        basic, _ = prover.build("support", support, bridge)
        lemmas, _ = prover.build("operations", [*support, basic], rules)
        inputs = [*model, policy_node]
        for node in (basic, lemmas):
            if prefix is not None:
                imports = [arg for part in inputs for arg in ("--use", part.library)]
                worker.prove([*imports, "--still", node.library])
            inputs.append(node)
        proof, _ = prover.build("mapped", inputs, [script], "covered_sites")
        for i, node in enumerate((model[3], basic, lemmas, proof)):
            shutil.copyfile(node.path, out / f"{i:03}.holproof")
        (out / "body.bin").write_bytes(body)


def produce(args):
    sites = read_sites(args.sites, args.platform)
    recipe = request(args.platform, sites)
    if args.mode != "submit" and (args.image is not None or args.linked):
        raise Rejected("the recipient chooses the sites independently of the image")
    if args.mode == "show":
        sys.stdout.buffer.write(recipe[0])
        return
    if args.out is None:
        raise Rejected("specify a fresh output directory with --out")
    with offer.publish(args.out) as out:
        if args.mode == "claim":
            prepare(args.bin, recipe, local=out)
        else:
            body = read_body(args)
            script = pieces(args.platform, sites, body).encode()
            prepare(args.bin, recipe, submission=(out, body, script))


def main():
    parser = argparse.ArgumentParser(
        description="Check allocation and release sites in an AArch64 image."
    )
    parser.add_argument("mode", choices=["show", "claim", "submit"])
    parser.add_argument("platform", choices=["linux", "macos"])
    parser.add_argument("sites", nargs="+", metavar="ACTION@BYTE")
    parser.add_argument("--bin", type=Path, default=ROOT / "target/release")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--image", type=Path)
    group.add_argument("--linked", nargs=2, metavar=("PROGRAM", "SYMBOL"))
    parser.add_argument("--out", type=Path)
    try:
        produce(parser.parse_args())
    except (OSError, Rejected) as error:
        sys.exit(str(error))


if __name__ == "__main__":
    main()
