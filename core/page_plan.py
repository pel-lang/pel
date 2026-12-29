import contextlib
import json
import sys
import tempfile
from dataclasses import asdict, dataclass
from pathlib import Path

import component
import offer
from author import capacity, page_memory, pages
from verify import Compiler, OUTPUT, Rejected, digest, invoke, sources


@dataclass(frozen=True)
class Mapping:
    name: str
    width: int
    operand: str
    count: int
    slot: int
    load: int
    start: int
    store: int
    cleanup: int
    empty: int
    failure: int

    def loading(self, start, stop):
        return pages.Count(start, stop, self.operand == "stack", self.count)


@dataclass(frozen=True)
class Layout:
    inputs: int
    value: bool
    frame: int
    outgoing: int
    wrapper: int
    mappings: tuple[Mapping, ...]

    def adjustments(self):
        return [min(self.frame - i, 4080) for i in range(0, self.frame, 4080)]

    def save(self):
        ops = [("Subsp", n) for n in self.adjustments()]
        ops.append(("Strx", 30, self.outgoing))
        for i in range(self.inputs):
            dst = self.outgoing + 24 + 8 * i
            if i >= 20:
                ops.append(("Ldrx", 8, self.frame + 8 * (i - 20)))
            elif i >= 12:
                ops.append(("Vfmovx", 8, i - 12))
            ops.append(("Strx", i if i < 12 else 8, dst))
        return tuple(ops)

    def invoke(self, start):
        ops = []
        for i in reversed(range(min(self.inputs, 20))):
            ops.append(("Ldrx", i if i < 12 else 8, self.outgoing + 24 + 8 * i))
            if i >= 12:
                ops.append(("Vfmovd", i - 12, 8))
        ops.append(("Bl", self.wrapper - start - len(ops) * 4))
        return tuple(ops)

    def finish(self, saving):
        op = "Strx" if saving else "Ldrx"
        ops = [(op, int(self.value), self.outgoing + 8)]
        if self.value:
            ops.insert(int(saving), (op, 0, self.outgoing + 16))
        if not saving:
            ops.append(("Ldrx", 30, self.outgoing))
            ops.extend(("Addsp", n) for n in reversed(self.adjustments()))
            ops.append(("Ret",))
        return tuple(ops)

    def sites(self, platform):
        sites = [pages.Moves(0, self.save())]
        pairs = []
        opened = []
        for row in self.mappings:
            site = pages.Site(row.start, "map", row.width, row.failure)
            if site.at + site.span(platform) != row.store:
                raise Rejected(f"unexpected allocation extent for '{row.name}'")
            load = row.loading(row.load, row.start)
            sites.extend([load, site])
            opened.append((load, site))
            sites.append(pages.Moves(row.store, (("Strx", 0, row.slot),)))
        start = self.mappings[-1].store + 4
        call = pages.Moves(start, self.invoke(start))
        sites.extend(
            [call, pages.Moves(start + call.span(platform), self.finish(True))]
        )
        for row in reversed(self.mappings):
            site = pages.Site(
                row.empty,
                "unmap_value" if self.value else "unmap",
                row.width,
                slot=row.slot,
                status=self.outgoing + 8,
            )
            if site.at + site.span(platform) != row.failure + (8 if self.value else 4):
                raise Rejected(f"unexpected cleanup extent for '{row.name}'")
            load = row.loading(row.cleanup, row.empty)
            sites.extend([load, site])
            pairs.append(pages.Pair(*opened.pop(), load, site))
        sites.append(pages.Moves(site.at + site.span(platform), self.finish(False)))
        offset = 0
        for piece in sites:
            if piece.at != offset:
                raise Rejected(f"page layout does not match the frame at {offset}")
            offset += piece.span(platform)
        if offset != self.wrapper:
            raise Rejected("the page layout must cover the entire wrapper")
        return sites, pairs


def layout(compiler, chosen, name, platform, body):
    (table,) = compiler.render(
        ("pages.tsv",), "page-plan", chosen, name, OUTPUT, platform, body
    )
    header, *rows = table.decode().splitlines()
    symbol, inputs, value, frame, outgoing, wrapper = header.split("\t")
    if symbol != name or not rows or value not in ("0", "1"):
        raise Rejected("expected a page layout for the selected helper")
    mappings = []
    for row in rows:
        local, width, operand, *fields = row.split("\t")
        if operand not in ("stack", "literal") or width not in ("1", "2", "4", "8"):
            raise Rejected(f"unexpected count or width for '{local}'")
        mappings.append(Mapping(local, int(width), operand, *map(int, fields)))
    return Layout(
        int(inputs),
        bool(int(value)),
        int(frame),
        int(outgoing),
        int(wrapper),
        tuple(mappings),
    )


def replay(binaries, local, package, program, name, selected, python):
    go = binaries / "pel-accept"
    claim = json.loads(invoke(go, "--identify", local))["Claim"]
    request = ("--verify", local, claim, package, "--linked", program, name)
    receipt = json.loads(invoke(go, *request))
    if not (
        receipt["Accepted"]
        and receipt["Claim"] == claim
        and receipt["Predicate"] == "mapped_sites"
        and receipt["Linked"] == selected["sha256"]
        and receipt["Symbol"] == name
        and receipt["Platform"] == selected["platform"]
        and receipt["Image"] == selected["image"]
        and receipt["Bytes"] == selected["bytes"]
    ):
        raise Rejected("the receipt does not match the selected page sites")
    if python:
        checker = pages.CORE / "check/submission.py"
        independently = json.loads(
            invoke(sys.executable, "-IB", checker, *request, home=binaries)
        )
        if independently != receipt:
            raise Rejected("the checkers disagree about the page sites")
    return receipt


def require(args):
    checking = args.command == "check"
    names = args.function if checking else args.more
    if checking:
        others = (
            args.types
            or args.component is not None
            or args.contract
            or args.code
            or args.write_contract
            or args.focus
            or args.lemmas
            or args.unneeded
            or args.found
            or args.find is not None
            or args.jobs is not None
            or args.without
            or args.host
            or args.link
            or args.seconds is not None
        )
    else:
        others = (
            args.image
            or args.records
            or getattr(args, "convention", False)
        )
    if (
        not args.program
        or len(names) != 1
        or args.file.suffix != ".pel"
        or args.watch
        or args.object
        or getattr(args, "entry", None) is not None
        or others
    ):
        raise Rejected(
            "--pages needs FILE.pel ENTRY --pages HELPER --program EXECUTABLE"
        )
    return names[0]


def evaluate(binaries, args, tmp, package):
    entry = require(args)
    name = args.pages
    data = args.program.read_bytes()
    _, body = component.extract(data, name, True)
    if not 0 < len(body) < 1 << 20:
        raise Rejected("expected a nonempty page helper under one MiB")
    selected = component.match(data, name, body)
    selected.update(path=str(args.program), image=digest(body))
    platform = selected["platform"].removesuffix("-arm64")
    files = sources(args.file, platform)
    compiler = Compiler(binaries / "pel-core", tmp)
    (chosen,) = compiler.render(
        ("chosen.pel",), "select", files.source, entry, OUTPUT, *files.imports()
    )
    plan = layout(compiler, chosen, name, platform, body)
    sites, pairs = plan.sites(platform)
    frame = plan if plan.inputs <= 12 and plan.frame <= 4080 else None
    local = tmp / "policy"
    local.mkdir()
    checking = args.command == "check"
    definition = None
    preamble = b""
    memory = False
    if args.definition:
        if frame is None:
            raise Rejected("a body proof needs a supported page wrapper")
        model = ("page-body", chosen, name, OUTPUT)
        kind, reference, obligations = compiler.render(
            ("page.kind", "reference.thy", "demands.thy"), *model
        )
        if kind not in (b"scalar", b"memory"):
            raise Rejected("unknown page body model")
        memory = kind == b"memory"
        definition = reference + b"\n" + obligations
        if checking:
            output = "page.ops" if memory else "candidate.thy"
            source, proof = compiler.render(
                ("source.thy", output), *model, body[plan.wrapper :]
            )
            if memory:
                proof = page_memory.candidate(plan, proof)
            preamble = source + b"\n" + proof + b"\n"
    submission = None
    recipe = pages.request(platform, sites, pairs, frame, definition, memory)
    if checking:
        script = pages.pieces(platform, sites, body, pairs, frame, args.definition, memory)
        submission = (package, body, preamble + script.encode())
    pages.prepare(binaries, recipe, local, submission)
    receipt = replay(
        binaries, local, package, args.program, name, selected, args.python
    )
    if args.program.read_bytes() != data or sources(args.file, platform) != files:
        raise Rejected("the program or source changed during the page check")
    report = dict(
        accepted=True,
        scope="page-sites",
        program_status="open",
        entry=entry,
        symbol=name,
        layout=asdict(plan),
        wrapper="proved" if args.definition else "conditional" if frame is not None else "blocks",
        body_status="proved" if args.definition else "open",
        error_at=list(capacity.triggers(frame)) if frame is not None else None,
        program=selected,
        receipt=receipt,
        python=args.python,
    )
    if memory:
        report["body_model"] = "memory"
    return report


def run(binaries, args):
    try:
        with tempfile.TemporaryDirectory() as temp, contextlib.ExitStack() as contexts:
            tmp = Path(temp)
            if args.command == "check":
                if args.out is None:
                    package = tmp / "proof"
                    package.mkdir()
                else:
                    package = contexts.enter_context(offer.publish(args.out))
            else:
                package = args.bundle
            result = evaluate(binaries, args, tmp, package)
    except (Rejected, OSError, ValueError) as error:
        if args.json:
            print(
                json.dumps(dict(accepted=False, scope="page-sites", reason=str(error)))
            )
            return 1
        raise Rejected(str(error)) from None
    if args.json:
        print(json.dumps(result, indent=2))
        return 0
    rows = result["layout"]["mappings"]
    print(
        f"{args.pages} in {args.program}, {len(rows)} allocation and release sites checked"
    )
    if args.verbose:
        for row in rows:
            print(
                f"  {row['name']} uses {row['width']}-byte elements, allocation at {row['start']}, failure at {row['failure']}"
            )
    if result["wrapper"] != "blocks":
        if args.definition:
            print("The wrapper and the called body satisfy the page contract.")
        else:
            print("The wrapper proof assumes the called body meets its frame contract.")
        if any("literal" in limit for limit in result["error_at"]):
            print("A fixed count is too large. The wrapper returns an error regardless of the body.")
        elif result["error_at"]:
            print("An oversized input count implies an error even without the body assumption.")
        if args.verbose:
            for limit in result["error_at"]:
                if "literal" in limit:
                    print(f"  {limit['name']} exceeds the element limit")
                else:
                    print(f"  {limit['name']} if x{limit['register']} >= {limit['threshold']}")
    else:
        print("The checks cover individual blocks in this frame.")
    if args.definition:
        print("Callers and the enclosing program remain open.")
    else:
        print("The called body, callers and enclosing program remain open.")
    return 0
