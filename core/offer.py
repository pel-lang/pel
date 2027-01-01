import argparse
import contextlib
from pathlib import Path
import re
import shutil
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from author.hol import BOOL, BYTES, Trace, atom, bound, const, declarations, lam
from verify import (
    CALLER,
    Compiler,
    LEAF,
    MODEL,
    OUTPUT,
    Prover,
    ROOT,
    Rejected,
    Worker,
    basis,
    declare,
    explain,
    imports,
)


@contextlib.contextmanager
def publish(output):
    if output.exists():
        raise Rejected(f"{output} already exists")
    output.parent.mkdir(exist_ok=True, parents=True)
    with tempfile.TemporaryDirectory(dir=output.parent) as tmp:
        target = Path(tmp) / "export"
        target.mkdir()
        yield target
        target.rename(output)


def public_names(text, level):
    n = str(level).encode()
    text = re.sub(rb"\bpolicy" + n + rb"(?=_def\b|\b)", b"published", text)
    return re.sub(rb"\blayer" + n + rb"_", b"published_", text)


def load(args, path):
    return declare([rule.read_bytes() for rule in args.relation], path.read_bytes())


def issue(args, out):
    selected = next((name for name in ("symbol", "routed", "site") if getattr(args, name) is not None), None)
    selection = "--" + (selected or "site")
    if (selected is not None) != bool(args.program):
        raise Rejected(f"use {selection} and --program together")
    if args.program and (args.callee or args.relation or args.source.suffix != ".peli"):
        raise Rejected(f"use {selection} with a single .peli declaration and no additional options")
    if args.function and not args.reference:
        raise Rejected("a public function belongs to a reference")
    if args.relation and (args.theory or args.prefix or args.fold):
        raise Rejected("a relation belongs to a Pel declaration")
    policy = load(args, args.source)
    with tempfile.TemporaryDirectory() as tmp:
        store = Path(tmp)
        if args.theory:
            predicate = args.theory
        else:
            compiler = Compiler(args.bin / "pel-core", store)
            if args.program:
                import component
                from author.classifier import Classifier
                from author.window import Site
                from contract import Unsaid

                try:
                    program, page = args.program.read_bytes(), component.declared(policy)
                    if args.routed is not None:
                        from author.call_window import Route

                        selected = Route.select(program, page.name, args.routed)
                        if page.macos and selected.placement["platform"] != "macos-arm64":
                            raise Rejected("this declaration requires macOS")
                    elif args.symbol is not None:
                        selected = Classifier.select_function(program, page, args.symbol)
                    else:
                        selected = Site.select(program, page, args.site.read_bytes())
                    policy, _ = selected.statement(compiler, policy)
                except Unsaid as error:
                    raise Rejected(str(error)) from None
                predicate = selected.predicate
            elif args.interval_entry is not None:
                from author.retained import declaration

                entry = args.interval_entry
                if args.callee or entry < 0 or entry >= 1 << 20 or entry % 4:
                    raise Rejected("use --interval-entry with an aligned byte offset below 1048576 and without --callee")
                policy, _, _ = declaration(compiler, policy, entry)
                predicate = "retained"
            elif args.prefix or args.fold:
                mode = "fold" if args.fold else "prefix"
                policy, _ = compiler.relation((mode, policy))
                predicate = "policy"
            elif args.reference:
                if args.function:
                    used = imports(args.source)
                    choice = ("select", policy, args.function, OUTPUT, *used)
                    (policy,) = compiler.render(("chosen.pel",), *choice)
                reference, demands = compiler.render(
                    ("reference.thy", "demands.thy"), "reference", policy, OUTPUT
                )
                predicate = "implements"
                policy = b"\n".join(
                    (
                        reference,
                        demands,
                        b"define implements image = definition_ok /\\ guaranteed image;\n",
                    )
                )
            else:
                if args.caller:
                    call = ("caller", "1", policy, OUTPUT, CALLER)
                else:
                    call = ("interface" if args.callee else "page", policy, OUTPUT)
                (policy,) = compiler.render(("policy.thy",), *call)
                predicate = "policy"
                if args.caller:
                    policy = public_names(policy, 1)
                    predicate = "published"
        with contextlib.closing(Worker(args.bin / "pel-prover", "--worker")) as worker:
            prover = Prover(worker, store)
            foundation = basis(prover, ROOT / "prover/theories", MODEL[:3])
            law, _ = prover.build("policy", foundation, [policy])
            for part in [*foundation, law]:
                shutil.copyfile(part.path, out / part.path.name)
        (out / "predicate").write_text(predicate + "\n", encoding="ascii")


def adapter(compiler, text, dependency):
    (law,) = compiler.render(("policy.thy",), "caller", "1", dependency, OUTPUT, CALLER)
    inputs = re.findall(rb"define (obligation_input_[0-9]+) ", text)
    definitions = [
        "callable",
        "available",
        "asked",
        *(k.decode("ascii") for k in inputs),
    ]
    rules = ", ".join(
        f"{prefix}{name}_def" for name in definitions for prefix in ("", "published_")
    )
    proof = (ROOT / "core/proof/adapter.thy").read_bytes()
    step = f"""
theorem transforms1: !image. policy image ==> published image
proof
  intro; unfold_at h1 [policy_def]
  have pre "published_asked = asked" {{ repeat {{ apply ext_eq; intro }}; simp [published_asked_def, asked_def] }}
  have post "published_wanted = wanted" {{ repeat {{ apply ext_eq; intro }}; simp [published_wanted_def, wanted_def] }}
  have same "published_callable = callable" {{ simp [{rules}] }}
  unfold [published_def, pre, post, same]
  split {{ assumption }} {{ apply relax_registers; assumption }}
qed
"""
    return public_names(law, 1), proof + step.encode("ascii")


def caller(args, out):
    sources = [load(args, source) for source in args.source]
    return prepare_callers(args.bin, load(args, args.interface), sources, out)


def layers(compiler, dependency, sources):
    if len(sources) > 8:
        raise Rejected("expected at most eight callers")
    outputs = ("policy.thy", "interface.peli", "caller.thy", "front.bin", "saved", "origins.tsv")
    saved = LEAF.encode("ascii")
    for level, source in enumerate(sources, 1):
        outer = level == len(sources)
        law, dependency, script, front, saved, origins = compiler.render(
            outputs,
            "caller",
            str(level),
            source,
            OUTPUT,
            dependency,
            saved.decode("ascii"),
            "outer" if outer else "inner",
        )
        yield law, dependency, script, front, origins


def prepare_callers(binaries, dependency, sources, out):
    with (
        tempfile.TemporaryDirectory() as tmp,
        contextlib.closing(Worker(binaries / "pel-prover", "--worker")) as worker,
    ):
        store = Path(tmp)
        compiler = Compiler(binaries / "pel-core", store)
        prover = Prover(worker, store)
        model = basis(prover, ROOT / "prover/theories")
        (text,) = compiler.render(("policy.thy",), "interface", dependency, OUTPUT)
        policy, _ = prover.build("policy", model[:3], [text])
        for node in [*model[3:], policy]:
            shutil.copyfile(node.path, out / node.path.name)
        if not sources:
            law, script = adapter(compiler, text, dependency)
            selected, _ = prover.build("policy1", model[:3], [law])
            operation, _ = prover.build(
                "caller1", [*model, policy, selected], [script], "transforms1"
            )
            shutil.copyfile(operation.path, out / operation.path.name)
            (out / "front1.bin").write_bytes(b"")
            return
        for level, layer in enumerate(layers(compiler, dependency, sources), 1):
            law, dependency, script, front, origins = layer
            selected, _ = prover.build(f"policy{level}", model[:3], [law])
            try:
                operation, _ = prover.build(
                    f"caller{level}",
                    [*model, policy, selected],
                    [script],
                    f"transforms{level}",
                )
            except Rejected as error:
                reason = explain(error, origins.decode())
                raise Rejected(f"caller {level}, {reason}", reason.inner) from error
            path = operation.path
            if level == len(sources):
                (out / path.name).write_bytes(public_names(path.read_bytes(), level))
            else:
                shutil.copyfile(selected.path, out / selected.path.name)
                shutil.copyfile(path, out / path.name)
            (out / f"front{level}.bin").write_bytes(front)
            policy = selected
        return dependency


def pieces(source):
    return sorted(p.stem for p in source.glob("piece*.holproof"))


def exact(source, out):
    if next(source.glob("assembly*.holproof"), None):
        raise Rejected("the reference selects the leaf alone, export it separately")
    roles = ["decoding", "bridge", "source", *pieces(source), "candidate", "delivery"]
    for i, role in enumerate(roles):
        shutil.copyfile(source / (role + ".holproof"), out / f"{i:03}.holproof")
    names = dict(declarations(source / "base.holproof", {"T", "/\\"}))
    names["source_valid"] = ok = const("definition_ok", BOOL)
    image = const("body", BYTES)
    names["delivered"] = atom("guaranteed", BOOL, image)
    promised = atom("guaranteed", BOOL, bound(0, BYTES))
    names["implements"] = lam(BYTES, atom("/\\", BOOL, ok, promised))
    t = Trace(names)
    pair = t.conjunction(t.named("source_valid"), t.named("delivered"))
    seal = t.reduce(t.definition("implements"), image)
    t.write(out / f"{len(roles):03}.holproof", t.eqmp(t.sym(seal), pair))


def compact(source, out, bin_dir):
    if not (source / "client.holproof").is_file():
        raise Rejected("a compact submission needs a client declaration")
    if any((source / (name + ".holproof")).exists() for name in MODEL):
        raise Rejected("a compact submission must omit all model files")
    if next(source.glob("assembly*.holproof"), None):
        raise Rejected("a linked chain needs a full export")
    with tempfile.TemporaryDirectory() as tmp, contextlib.closing(
        Worker(bin_dir / "pel-prover", "--worker")
    ) as worker:
        model = basis(Prover(worker, Path(tmp)), ROOT / "prover/theories")
        paths = {proof.path.stem: proof.path for proof in model}
        pack(source, out, model=paths)


def pack(source, out, reference=False, *, model=None):
    shutil.copyfile(source / "body.bin", out / "body.bin")
    if reference or not (source / "client.holproof").exists():
        return exact(source, out)
    roles = [
        "decoding",
        "bridge",
        "reference",
        "demands",
        "source",
        *pieces(source),
        "candidate",
        "delivery",
    ]
    depth = len(list(source.glob("assembly*.holproof")))
    if depth:
        roles.append("policy")
    roles.append("client")
    for level in range(1, depth + 1):
        if level < depth:
            roles.append(f"policy{level}")
        roles.extend([f"caller{level}", f"assembly{level}"])
    for i, name in enumerate(roles):
        path = (model or {}).get(name, source / (name + ".holproof"))
        dest = out / f"{i:03}.holproof"
        if depth and i >= len(roles) - 2:
            dest.write_bytes(public_names(path.read_bytes(), depth))
        else:
            shutil.copyfile(path, dest)


def routing(args, out):
    root = ROOT / "core/proof"
    with (
        tempfile.TemporaryDirectory() as tmp,
        contextlib.closing(Worker(args.bin / "pel-prover", "--worker")) as worker,
    ):
        prover = Prover(worker, Path(tmp))
        model = basis(prover, ROOT / "prover/theories")
        semantics, _ = prover.build(
            "routing", model[:3], [(root / "routing.thy").read_bytes()]
        )
        rule, _ = prover.build(
            "dispatch", [*model, semantics], [(root / "dispatch.thy").read_bytes()]
        )
        for part in [*model[3:], semantics, rule]:
            shutil.copyfile(part.path, out / part.path.name)


def main():
    parser = argparse.ArgumentParser(
        description="Prepare a local claim or a submission"
    )
    commands = parser.add_subparsers(dest="command", required=True)
    claim = commands.add_parser("claim", help="choose a local specification")
    claim.add_argument("source", type=Path)
    claim.add_argument("output", type=Path)
    claim.add_argument("--function", help="choose one public function of the source")
    claim.add_argument(
        "--callee",
        action="store_true",
        help="for callers that are proved apart, without stack or tables",
    )
    claim.add_argument("--bin", type=Path, default=ROOT / "target/release")
    claim.add_argument("--program", type=Path, help="select the local executable with --site, --symbol or --routed")
    mode = claim.add_mutually_exclusive_group()
    mode.add_argument("--symbol", metavar="NAME", help="select a linked byte classifier from entry to return")
    mode.add_argument("--site", type=Path, metavar="FILE.json", help="select an instruction range and register mapping")
    mode.add_argument("--routed", metavar="HELPER", help="check a call using separate code regions")
    mode.add_argument("--interval-entry", type=int, metavar="OFFSET",
                      help="start at this caller byte offset within a linked interval")
    mode.add_argument("--prefix", action="store_true", help="select a record relation")
    mode.add_argument("--fold", action="store_true", help="select a byte reduction")
    mode.add_argument(
        "--reference",
        action="store_true",
        help="select exact behavior and source obligations",
    )
    mode.add_argument(
        "--caller", action="store_true", help="preserve registers from x18"
    )
    mode.add_argument(
        "--theory",
        metavar="PREDICATE",
        help="use a HOL theory instead of a Pel declaration",
    )
    wrap = commands.add_parser(
        "caller", help="prove a caller using a callee declaration alone"
    )
    wrap.add_argument("interface", type=Path)
    wrap.add_argument(
        "source",
        type=Path,
        nargs="*",
        help="omit to adapt the leaf to the caller convention without adding instructions",
    )
    wrap.add_argument("output", type=Path)
    wrap.add_argument("--bin", type=Path, default=ROOT / "target/release")
    for command in (claim, wrap):
        command.add_argument(
            "--relation",
            type=Path,
            action="append",
            default=[],
            help="make a fold available to the declarations and sources",
        )
    route = commands.add_parser("routing", help="prepare the conditional linking rules")
    route.add_argument("output", type=Path)
    route.add_argument("--bin", type=Path, default=ROOT / "target/release")
    submit = commands.add_parser("pack", help="package a proof for an independent recipient")
    submit.add_argument("source", type=Path)
    submit.add_argument("output", type=Path)
    submit.add_argument("--bin", type=Path, default=ROOT / "target/release")
    form = submit.add_mutually_exclusive_group()
    form.add_argument(
        "--compact",
        action="store_true",
        help="restore model proofs for a compact client bundle from pel check",
    )
    form.add_argument(
        "--reference",
        action="store_true",
        help="export a source proof even with a client contract",
    )
    args = parser.parse_args()
    try:
        with publish(args.output) as out:
            if args.command == "claim":
                issue(args, out)
            elif args.command == "caller":
                caller(args, out)
            elif args.command == "routing":
                routing(args, out)
            elif args.compact:
                compact(args.source, out, args.bin)
            else:
                pack(args.source, out, args.reference)
    except (Rejected, OSError, ValueError) as e:
        sys.exit(str(e))


if __name__ == "__main__":
    main()
