import contextlib
from functools import lru_cache, partial
import json
import os
import shutil
import sys
import tempfile
from pathlib import Path

import component
import objects
import stack_plan
from activity import Activity
from author.events import Events, Prefixes
from author.execution import Execution, RetainedExecution
from author.process import Process, ProcessPrefixes
from author.joined import Joined
from author.watch import Dependencies
from contract import Unsaid
from verify import InstalledCompiler, OUTPUT, ROOT, SYSTEM, Rejected, Session, Sources, destination, digest, public, sources


def confirm_name(name, interface, declare):
    if name and declare(interface).name != name:
        raise Rejected("the definition names another function")


def translate(compiler, source, name, declare):
    defined, interface, model = compiler.render(
        ("defined.pel", "definition.peli", "model.pel"), "definition", source, OUTPUT
    )
    confirm_name(name, interface, declare)
    return source, defined, interface, model


def derive(compiler, files, names, *, declare=component.declared):
    choices = names or public(files.source)
    if len(choices) > 1:
        raise Rejected("select one function for its definition")
    name = choices[0] if choices else None
    source = files.entry(compiler, name) if name else files.source
    return translate(compiler, source, name, declare)


def suggestions(compiler, args, files, source):
    rows, example, revised = compiler.render(
        ("suggestions.tsv", "example.txt", "suggested.pel"), "definition-requires", source, OUTPUT
    )
    modules = {path.stem: (path, text) for path, text in files.modules}
    modules["."] = args.file, files.source
    edits = []
    refused = "cannot map these bounds back to the original source files"
    for row in rows.decode().splitlines():
        name, module, line, at, insert = row.split("\t")
        if module not in modules:
            raise Rejected(refused)
        path, data = modules[module]
        start = 0
        for _ in range(int(line) - 1):
            start = data.find(b"\n", start) + 1
            if not start:
                raise Rejected(refused)
        original = data[start:].split(b"\n", 1)[0]
        left = source[:int(at)].rsplit(b"\n", 1)[-1]
        right = source[int(at):].split(b"\n", 1)[0]
        if left and original.count(left) == 1:
            offset = start + original.index(left) + len(left)
        elif original.endswith(right):
            offset = start + len(original) - len(right)
        else:
            raise Rejected(refused)
        edits.append(dict(file=str(path), function=name, line=int(line), sha256=digest(data),
                          byte_offset=offset, insert=insert))
    edits.sort(key=lambda e: (e["file"], -e["byte_offset"]))
    changed = {str(path): text for path, text in modules.values()}
    for edit in edits:
        path, at = edit["file"], edit["byte_offset"]
        data = changed[path]
        changed[path] = data[:at] + edit["insert"].encode() + data[at:]
    proposed = Sources(changed[str(args.file)], tuple((p, changed[str(p)]) for p, _ in files.modules))
    if derive(compiler, proposed, args.function)[0] != revised:
        raise Rejected(refused)
    errors = {}

    def ordinary(label, text):
        try:
            image, = compiler.render(("body.bin",), "compile", text, OUTPUT)
            if not image:
                raise Rejected("no function bytes returned")
            return image
        except (OSError, Rejected) as e:
            errors[label] = str(e)
            return None

    before = ordinary("original", source)
    after = ordinary("revised", revised)
    same = None if errors else before == after
    if args.json:
        images = dict(same=same, errors=errors, original_sha256=before and digest(before),
                      revised_sha256=after and digest(after))
        print(json.dumps(dict(advisory=True, edits=edits, example=example.decode(), ordinary=images,
                              selected_sha256=digest(source), revised_sha256=digest(revised))))
        return
    print("Suggested input bounds for review. No files changed.")
    for edit in edits:
        print(f"  {edit['file']} line {edit['line']} ({edit['function']}) at byte {edit['byte_offset']}")
        print(f"    insert {edit['insert']!r}")
    print("One example under these bounds")
    print(example.decode(), end="")
    if errors:
        print("Could not compare ordinary function bytes.")
        for version, why in errors.items():
            print(f"  {version} build failed. {why}")
    elif same:
        print("Both versions compiled to identical ordinary function bytes.")
    else:
        print("These edits would change the ordinary function bytes. Rebuild the object after editing.")
    print("Review all affected callers. Recheck the edited source and its object with --definition --object FILE.")


def inspect(binaries, args):
    if args.json and not args.suggest_requires:
        raise Rejected("define --json requires --suggest-requires")
    files = sources(args.file)
    with tempfile.TemporaryDirectory() as folder:
        compiler = InstalledCompiler(binaries / "pel-core", Path(folder))
        source, _, interface, model = derive(compiler, files, args.function)
        if args.suggest_requires:
            return suggestions(compiler, args, files, source)
        if args.example is not None or args.sample is not None:
            request = ["example", *args.example] if args.example is not None else ["sample", args.sample]
            if any("\n" in item or "\r" in item for item in request):
                raise Rejected("expected one line per example argument")
            report, = compiler.render(
                ("example.txt",), "definition-example", source, OUTPUT, "\n".join(request).encode()
            )
            sys.stdout.buffer.write(report)
            return
    sys.stdout.buffer.write(model if args.executable else interface)


def options(args, checking):
    if checking:
        incompatible = (
            args.types or args.component is not None or args.contract or args.code
            or args.focus or args.lemmas or args.unneeded or args.found
            or args.find is not None or args.jobs is not None or args.without
            or args.host or args.link
        )
        if args.watch and (args.out or args.write_contract or args.seconds is not None):
            raise Rejected("--watch cannot export a definition or use --seconds")
    else:
        incompatible = (
            args.watch or args.records
            or args.object and args.image
        )
    if incompatible or args.file.suffix != ".pel":
        mode = f"--{args.execution or 'definition'}"
        raise Rejected(f"{mode} needs a .pel file and compatible options")
    names = args.function if checking else args.more
    if args.execution == "process" and (
        not args.program or len(names) != 1 or args.entry or args.object or getattr(args, "image", None)
    ):
        raise Rejected("--process needs one entry name and a Linux --program without other selections")
    if args.entry is not None and (not args.program or not names or not args.entry):
        raise Rejected("--entry needs --program and one or more named functions")
    if len(set(names)) != len(names) or any(not n.isascii() or not n.isidentifier() for n in names):
        raise Rejected("choose distinct function names")
    if args.isolate and (len(names) > 1 or args.entry or args.watch):
        raise Rejected("--isolate needs one function without --entry or --watch")
    if len(names) > 1 and (
        args.object or (args.write_contract if checking else args.image)
    ):
        raise Rejected("choose a single function for a separate object, image or declaration")
    return names or [None]


def target(obj, data):
    if data is not None and obj is not None and obj[:4] != data[:4]:
        raise Rejected("object and program target different systems")
    binary = data if data is not None else obj
    if binary is None:
        return SYSTEM
    if binary.startswith(objects.ELF):
        return "linux"
    if binary.startswith(objects.MACHO):
        return "macos"
    raise Rejected("expected an ELF or Mach-O file")


def snapshot(args):
    data = args.program.read_bytes() if args.program else None
    obj = args.object.read_bytes() if args.object else None
    return sources(args.file, target(obj, data)), obj, data


class Target:
    def __init__(self, name, scratch, translator=None):
        self.name = name
        self.scratch = scratch
        self.translator = translator
        declare = partial(component.declared, reader=translator.ask) if translator else component.declared
        self.declare = lru_cache(maxsize=1)(declare)
        self.previous = self.place = None

    def prove(self, session, defined, interface, image, linked, bundle):
        key = interface, image
        if self.previous == key:
            return self.place(linked), True
        if self.scratch is not None:
            self.previous = self.place = None
            bundle = self.scratch
            if bundle.exists():
                shutil.rmtree(bundle)
        receipt = session.check(
            defined, image, bundle, interface=interface, compact=bundle is not None, linked=linked
        )
        if self.scratch is not None:
            self.place = session.linked_claim(bundle, interface, image)
            self.previous = key
        return receipt, False

    @staticmethod
    def projected(body):
        if body[:1] == b"\x01":
            raise Rejected(body[1:].decode())
        if body[:1] != b"\x00":
            raise Rejected("missing function in compiler response")
        return body[1:]

    def translated(self, session, body):
        return translate(session.compiler, self.projected(body), self.name, self.declare)

    def ordinary(self, session, source):
        image, = session.compiler.render(("body.bin",), "compile", source, OUTPUT)
        return image

    def prepare(self, session, body):
        prepared = None
        if self.translator and body[:1] == b"\0":
            prepared = self.translator.read(self.name, body[1:])
        if prepared is None:
            source, defined, interface, _ = self.translated(session, body)
            image = self.ordinary(session, source)
        else:
            source = body[1:]
            defined, interface, image = prepared
            confirm_name(self.name, interface, self.declare)
        reused = self.previous == (interface, image)
        work = {}
        if not reused:
            receipt, _ = self.prove(session, defined, interface, image, None, None)
            confirm(receipt, interface, image)
            fields = ("TotalMs", "PreparationMs", "SourceMs", "MachineMs", "DeliveryMs",
                      "ReplayMs", "Replayed", "Hits", "Files", "CompilerJobs", "CompilerHits",
                      "Obligations", "ReusedObligations", "ReusedSteps")
            work = {key: receipt[key] for key in fields if key in receipt}
        place = self.place

        def bind(program, data):
            located = component.match(data, self.name, image)
            receipt = place((program, self.name))
            confirm(receipt, interface, image)
            component.confirm(receipt, located)
            return dict(scope="definition", symbol=self.name, selected=digest(source),
                        program=located, program_status="open", proof_reused=reused, proof_work=work,
                        accepted=True, receipt=receipt)

        return bind

    def evaluate(self, session, args, files, obj, data, program, bundle, body):
        planned = None
        if args.execution:
            if args.execution == "process":
                if self.name not in public(files.source):
                    raise Rejected("select a public entry for the Linux process")
                session.select_program(data)
            name = self.name
            if body is not None:
                source = self.projected(body)
            else:
                if args.infer_stack and name is None and (names := public(files.source)):
                    if len(names) != 1:
                        raise Rejected("choose one public function for stack inference")
                    name = names[0]
                source = files.entry(session.compiler, name) if name else files.source
            if args.infer_stack:
                source, planned, result = session.planned(source, name, args.stack_bytes)
            else:
                result = session.selected(source, name)
            interface = None
        else:
            if body is None:
                names = [self.name] if self.name else []
                fields = derive(session.compiler, files, names, declare=self.declare)
            else:
                fields = self.translated(session, body)
            source, defined, interface, _ = fields
            page = self.declare(interface)
            result = dict(scope="definition", symbol=page.name, selected=digest(source))
        symbol = result["symbol"]
        image = None
        if obj is not None:
            if args.execution:
                offset, image = component.extract(obj, symbol)
            else:
                offset, image = component.selected(obj, page)
            result["object"] = dict(at=offset, sha256=digest(obj), bytes=len(image))
        if args.command == "verify" and image is None:
            image = (args.image or bundle / "body.bin").read_bytes()
        if args.isolate:
            ordinary, result["caller"] = session.assembled(source, symbol, target(obj, data), args.isolate)
            if image is not None and image != ordinary:
                raise Rejected("the image differs from the compiled caller and isolated functions")
            image = ordinary
        elif args.command == "check" or planned is not None:
            ordinary = self.ordinary(session, source)
            if planned is not None and ordinary != planned:
                raise Rejected("the planned stack bound changed the ordinary image")
            if image is not None and image != ordinary:
                what = "object" if obj is not None else "submitted image"
                raise Rejected(f"the {what} differs from the ordinary compiled function")
            image = ordinary
            if isinstance(session, RetainedExecution):
                _, actual = component.extract(data, symbol, True, retained=True)
                if len(actual) >= len(image) and not actual.startswith(image):
                    image = actual
        linked = None
        if data is not None:
            retained = args.execution == "execution" and args.entry and obj is None and not args.infer_stack
            result["program"] = component.match(data, symbol, image, retained=bool(retained))
            result["program_status"] = "open"
            if args.execution == "process":
                session.placement(result, data, image)
            linked = program, symbol
        if args.execution:
            receipt = session.verify_execution(result, source, image, linked, bundle, args.command == "check")
        elif args.command == "check":
            receipt, reused = self.prove(session, defined, interface, image, linked, bundle)
            if args.watch:
                result["proof_reused"] = reused
        else:
            receipt = session.receive(
                None, bundle, interface=interface, image=image, linked=linked
            )
        if not args.execution:
            confirm(receipt, interface, image)
        if linked:
            component.confirm(receipt, result["program"])
        return dict(result, accepted=True, receipt=receipt), interface


def confirm(receipt, interface, image):
    if not receipt["OK"] or receipt["Image"] != digest(image) or receipt["Interface"] != digest(interface):
        raise Rejected("the receipt differs from the requested definition or image")


def program_bodies(session, entry, files, names):
    if entry not in public(files.source):
        raise Rejected(f"expected a public entry '{entry}'")
    selected = session.choose(files.source, entry, files.imports(), focus=True)
    outputs = tuple(str(i) for i in range(len(names)))
    return session.compiler.render(outputs, "entries", selected, OUTPUT, *names)


def group(session, args, targets, inputs, folder, save, project):
    checking = args.command == "check"
    files, obj, data = inputs
    program = folder / "program"
    if data is not None:
        program.write_bytes(data)
    bodies = [None] * len(targets)
    if args.entry is not None:
        names = tuple(target.name for target in targets)
        bodies = project(session, args.entry, files, names)
    output = args.out if checking else args.bundle
    bundle = folder / "proof" if checking and output else output
    reports = []
    for target, body in zip(targets, bodies, strict=True):
        try:
            part = bundle
            if part is not None and len(targets) > 1:
                part = part / "symbols" / target.name
                if checking:
                    destination(part)
            report, interface = target.evaluate(
                session, args, files, obj, data, program, part, body
            )
        except (Rejected, Unsaid, OSError) as error:
            report = dict(accepted=False, symbol=target.name, reason=str(error))
        reports.append(report)
    if not args.watch and inputs != current(args):
        raise Rejected("the source, object or program changed during the check")
    accepted = all(r["accepted"] for r in reports)
    if accepted and checking:
        if args.write_contract:
            save(args.write_contract, interface)
        if output:
            bundle.rename(destination(output))
    if len(reports) == 1:
        return reports[0]
    scope = {"events": "events", "execution": "executions"}.get(args.execution, "definitions")
    if args.prefixes:
        scope = "event-prefixes"
    result = dict(scope=scope, accepted=accepted, definitions=reports)
    if data is not None:
        result.update(program_status="open", executable=digest(data))
    return result


def show(args, result):
    if args.json:
        print(json.dumps(result, indent=None if args.watch else 2), flush=True)
        return
    for item in result.get("definitions", [result]):
        name = item.get("symbol")
        if not item["accepted"]:
            label = f"refused '{name}'" if name else "refused"
            print(f"{label}: {item['reason']}")
            continue
        if item.get("scope") == "process-prefixes":
            print(f"{name} matches every finite call prefix from Linux entry and any exit request")
            print(f"  {item['entry']['size']} bytes of initial room, assuming the declared ELF layout is loaded")
        elif item.get("scope") == "event-prefixes":
            print(f"{name} matches every finite call prefix and any return")
        elif item.get("scope") == "process":
            print(f"{name} matches the source from Linux entry through the exit_group request")
            print(f"  {item['entry']['size']} bytes of initial room, assuming the declared ELF layout is loaded")
        elif item.get("scope") == "events":
            print(f"{name} matches the source call order, arguments, replies and result")
        elif item.get("scope") == "execution":
            if "stack" in item:
                stack = item["stack"]
                stack_plan.describe_bound(name, stack["bytes"], stack["origin"])
            print(f"{name} satisfies the execution rules and contract from your source")
        else:
            print(f"{name} satisfies the generated result and safety conditions")
        if item.get("scope") in ("process-prefixes", "event-prefixes"):
            print("  assumes the declared reply rules, omits private history clauses and leaves termination open")
        elif "system" in item:
            print("  assumes the calls return under the declared rules, with unused history fields omitted")
        if item.get("scope") in ("process", "process-prefixes"):
            print(f"  executable text {item['receipt']['Text']}")
        else:
            print(f"  machine code {item['receipt']['Image']}")
        for helper in item.get("caller", {}).get("helpers", []):
            callers = {}
            for site in helper["sites"]:
                callers.setdefault(site["caller"], []).append(f"+{site['at']}")
            for caller, offsets in callers.items():
                print(f"  calls {helper['name']} from {caller} at {', '.join(offsets)} bytes")
        if "program" in item:
            print(f"  checked at byte offset {item['program']['at']} in {args.program}")
            component.show_padding(item["program"], "  ")
    if result.get("program_status") == "open":
        print("  the rest of the program is open")
    sys.stdout.flush()


def current(args):
    try:
        return snapshot(args)
    except (Rejected, OSError, UnicodeError) as error:
        return str(error)


def run(binaries, args, save):
    checking = args.command == "check"
    checker = ROOT / "hol/check.py" if args.python else None
    try:
        names = options(args, checking)
        if checking and args.execution == "execution" and args.entry and not args.object and not args.infer_stack:
            session_type = RetainedExecution
        elif args.execution:
            if args.prefixes:
                session_type = {"events": Prefixes, "process": ProcessPrefixes}[args.execution]
            else:
                session_type = {"execution": Execution, "events": Events, "process": Process}[args.execution]
        else:
            session_type = Joined if args.isolate else Session
        parent = destination(args.out).parent if checking and args.out else None
        watched = Dependencies(binaries, checker) if args.watch and args.execution else None
        grouped = len(names) > 1 and (args.python or (not checking and not args.execution))
        with (
            tempfile.TemporaryDirectory(dir=parent) as folder,
            contextlib.ExitStack() as checks,
            contextlib.closing(Activity()) as changes,
        ):
            project = lru_cache(maxsize=1)(program_bodies)
            root = Path(folder)
            previous = session = active = None
            while True:
                inputs = current(args)
                revision = watched.revision() if watched else None
                if (inputs, revision) == previous:
                    changes.pause()
                    continue
                if args.watch:
                    paths = [args.file, args.program, args.object]
                    if not isinstance(inputs, str):
                        paths.extend(p for p, _ in inputs[0].modules)
                    changes.follow(b"\0".join(os.fsencode(p.resolve()) for p in paths if p))
                try:
                    if isinstance(inputs, str):
                        raise Rejected(inputs)
                    if session is None or revision != active:
                        checks.close()
                        session = None
                        project.cache_clear()
                        read = watched.confirm(revision) if watched else Path.read_bytes
                        opened = checks.enter_context(session_type(
                            binaries, ROOT / "prover/theories", checker,
                            group=grouped or (watched is not None and args.python),
                            revisions=args.watch, read_theory=read,
                        ))
                        if watched:
                            watched.confirm_compiler(opened.compiler.binary)
                        session = opened
                        targets = [Target(n, root / str(k) if args.watch else None) for k, n in enumerate(names)]
                        active = revision
                    result = group(session, args, targets, inputs, root, save, project)
                except (Rejected, Unsaid, OSError) as error:
                    result = dict(accepted=False, reason=str(error))
                if args.watch and (inputs != current(args) or (watched and revision != watched.revision())):
                    previous = None
                    continue
                show(args, result)
                if not args.watch:
                    return 0 if result["accepted"] else 1
                previous = inputs, revision
    except (Rejected, Unsaid, OSError) as error:
        show(args, dict(accepted=False, reason=str(error)))
        return 1
