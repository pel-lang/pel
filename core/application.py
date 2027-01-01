from contextlib import ExitStack, closing, contextmanager
import functools
import json
import os
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
import time

from activity import Activity
from obligations import destination, identity, publish
from switches import ROOT

SYSTEM = "macos" if sys.platform == "darwin" else "linux"


class Usage(ValueError):
    pass


def main_source(text):
    cleaned = re.sub(rb'//[^\n]*|"(?:[^"\\]|\\.)*(?:"|$)', b" ", text)
    return re.search(rb"\bfn\s+main\s*\(\s*\)", cleaned) is not None


def loop_guidance(name, args, kind):
    project = args.file.parent if args.file.name == "main.pel" else args.file
    options = ["--exact-result"] if args.exact_result or getattr(args, "expressions", False) else []
    options.extend(build_options(args))
    if name not in args.keep_call:
        options.extend(["--keep-call", name])
    for path in args.host:
        options.extend(["--host", str(path)])
    for policy, obj in args.link:
        options.extend(["--link", str(policy), str(obj)])
    check = shlex.join(["pel", "check", str(project), name, *options])
    if kind == "ordered":
        sites = shlex.join(["pel", "sites", str(project), name, "--program", "PATH", "--out", "DIR"])
        search = f"For a proposed guide to the ordered scan in an existing executable, try {sites}"
    else:
        search = "To search the existing executable with a reviewed declaration, use pel sites FILE.peli --loops --program PATH"
    return (f"To check a separate entry in a new build, try {check}. "
            f"Use --keep-call {name} with pel build as well. {search}")


def symbol_issue(error, name, unit=None, args=None):
    import component

    if isinstance(error, component.Relocation) and unit and "." not in name:
        calls = set(unit.get("calls", ()))
        if len(calls) == 1:
            helper, = calls
            if helper.isascii() and helper.isidentifier() and helper != name:
                return f"{error}. For one direct call, try --through {helper}"
    if isinstance(error, component.MissingSymbol) and "." in name:
        if unit and "loop" in unit and args is not None:
            return f"{error}. {loop_guidance(name, args, unit['loop'])}"
        return (f"{error}. Try pel check with --expressions to check matching instruction ranges. "
                f"To keep an out-of-line call, pass --keep-call {name} to both build and check")
    return str(error)


def function_name(name):
    parts = name.split(".")
    return len(parts) <= 2 and all(p.isascii() and p.isidentifier() for p in parts)


def checked_symbols(args):
    if args.command != "check" or not args.function or args.function == ["main"]:
        return ()
    names = tuple(args.function)
    if len(set(names)) != len(names) or "main" in names:
        raise Usage("choose distinct functions of the program")
    return names


def build_options(args):
    flags = ["--without-search"] if args.without_search else []
    for name in getattr(args, "keep_call", ()):
        flags.extend(["--keep-call", name])
    return flags


def validate_options(args):
    symbols = checked_symbols(args)
    if args.function and args.function not in ("main", ["main"]) and not symbols:
        raise Usage("a program with fn main() starts at main")
    common = {"work", "command", "file", "function", "link", "without_search", "keep_call"}
    allowed = {"build": {"system", "out", "obligations", "host", "objects", "watch"}, "run": {"args", "host"}, "check": {"types", "json"}}
    if args.command == "check" and (args.component is not None or symbols):
        allowed["check"] = {"component", "json", "python", "watch", "host", "out", "seconds"}
        if symbols:
            allowed["check"].update(("exact_result", "requests"))
            if getattr(args, "through", None) is not None:
                allowed["check"].update(("through", "contract"))
        if args.component is not None and args.function:
            raise Usage("--component takes its function name from the declaration")
        if args.watch and (args.out or args.seconds is not None):
            raise Usage("use --out and --seconds without --watch")
    elif args.command == "check" and args.types:
        allowed["check"].add("watch")
        if args.watch and args.json:
            raise Usage("--watch goes on until Ctrl-C, use --json without it")
    for key, value in vars(args).items():
        if key in common or key in allowed[args.command]:
            continue
        if value or key in ("seconds", "find", "jobs") and value is not None:
            flag = "--" if key == "args" else "--" + key.replace("_", "-")
            raise Usage(f"{flag} is unavailable for a program with fn main()")


def compiler():
    path = ROOT / "target/release/pel-compiler"
    if not path.is_file():
        raise Usage(f"build the compiler with sh {ROOT / 'core/build.sh'}")
    return path


def compile_unit(folder, system, path, source, options):
    subprocess.run([compiler(), "project", system, path, ROOT / "lib", folder, *options], input=source, check=True)
    return inventory((folder / "units").read_text())


def inventory(listing):
    units, calls, compositions, locals_seen = {}, [], [], set()
    for row in listing.splitlines():
        kind, name, *extra = row.split("\t")
        if kind == "call":
            calls.append((name, extra[0]))
        elif (kind == "parallel" and len(extra) == 2 and name in units
              and units[name]["kind"] == "body" and "parallel" not in units[name]):
            units[name]["parallel"] = extra
        elif kind == "compose" and len(extra) == 3:
            compositions.append((name, *extra))
        elif (kind == "local" and name in units and units[name]["kind"] == "body"
              and name.startswith("pel_local.") and "symbol" not in units[name] and len(extra) == 2
              and function_name(extra[0]) and "." in extra[0] and extra[0] not in locals_seen
              and extra[1] == name.replace(".", "_", 1) and extra[1].isascii() and extra[1].isidentifier()):
            locals_seen.add(extra[0])
            units[name].update(function=extra[0], symbol=extra[1])
        elif (kind == "entry" and name in units and units[name]["kind"] == "body"
              and extra == [f"pel_body_{name}"] and "symbol" not in units[name]):
            units[name]["symbol"] = extra[0]
        elif kind == "branches" and name in units and len(extra) == 1 and extra[0].isdecimal():
            units[name]["direct_branches"] = int(extra[0])
        elif (kind == "loop" and extra in (["counted"], ["ordered"]) and name.startswith("pel_local.")
              and name in units and units[name]["kind"] == "body" and "loop" not in units[name]):
            units[name]["loop"] = extra[0]
        elif kind == "inline" and not extra and name in units and units[name]["kind"] == "body":
            units[name]["inlined"] = True
        elif kind in ("body", "import", "host", "component") and name not in units:
            units[name] = {"kind": kind, "status": "open", "calls": []}
            if kind == "component":
                units[name]["module"] = extra[0]
            if kind == "host" and extra:
                if len(extra) != 3 or extra[0] not in ("C", "posix") or not all(s.isdecimal() for s in extra[1:]):
                    raise Usage("invalid native calling convention")
                units[name]["abi"] = extra[0]
                pointers, tail = map(int, extra[1:])
                if tail > 7:
                    raise Usage("invalid native variadic arguments")
                if tail:
                    units[name]["variadic_from"] = tail
                if pointers > 255:
                    raise Usage("invalid native pointer arguments")
                if pointers:
                    units[name]["pointer_args"] = [i for i in range(8) if pointers & (1 << i)]
        else:
            raise Usage("inconsistent compiler inventory")
    if any(unit.get("symbol") in units for unit in units.values()):
        raise Usage("conflicting program entry")
    for name, to in calls:
        if name not in units or to not in units:
            raise Usage("unresolved call in compiler inventory")
        units[name]["calls"].append(to)
    for unit in units.values():
        if "parallel" in unit and (unit["calls"] != unit["parallel"]
                                   or any(units[key]["kind"] != "body" for key in unit["parallel"])):
            raise Usage("inconsistent parallel workers in compiler inventory")
    for name, symbol, first, second in compositions:
        if (name not in units or units[name]["kind"] != "body"
                or not re.fullmatch(r"pel_compose_[A-Za-z0-9_.]+", symbol)
                or symbol in units or first == second
                or any(stage not in units[name]["calls"] or units[stage]["kind"] != "body"
                       for stage in (first, second))):
            raise Usage("inconsistent composition in compiler inventory")
        units[name].setdefault("compositions", []).append({
            "symbol": symbol, "first": first, "second": second, "status": "open",
        })
    return units


@functools.cache
def linker():
    plan = subprocess.check_output([compiler(), "linker"])
    head, _, tail = plan.partition(b"\0\0")
    before = os.fsdecode(head).split("\0")
    after = os.fsdecode(tail).split("\0")
    if not all(before) or not all(after):
        raise Usage("invalid link command from the compiler")
    return before, after


def start_link(folder, output, *files):
    try:
        objects = [folder / "unit.o"]
        for path in files:
            if path.suffix == ".c":
                obj = path.with_suffix(".o")
                subprocess.run(["cc", "-O3", "-include", folder / "pel_host.h", "-c", path, "-o", obj], check=True)
                path = obj
            objects.append(path)
        if any(path.suffix == ".c" for path in files):
            return subprocess.Popen(["cc", *objects, "-o", output])
        before, after = linker()
        return subprocess.Popen([*before, *objects, *after, "-o", output])
    except FileNotFoundError as error:
        raise Usage(f"install the system build tools to run {error.filename}") from None


def link(folder, output, *files):
    with start_link(folder, output, *files) as job:
        if job.wait():
            raise subprocess.CalledProcessError(job.returncode, job.args)


def output_paths(paths, originals, root, folder):
    protect(paths, originals, root, (folder / "inputs").iterdir())


def protect(paths, originals, root, inputs):
    modules = {p.name.casefold() for p in inputs}
    for name in tuple(modules):
        if name.endswith((".pel", ".peli")):
            stem = name.partition(".")[0]
            modules.update((stem + ".pel", stem + ".macos.pel", stem + ".linux.pel", stem + ".peli"))
    outputs = set()
    for path in paths:
        place = path.parent.resolve(strict=True) / path.name
        if place in outputs or path.is_symlink() or path.is_dir():
            raise Usage(f"choose a separate output path for {path}")
        if path.exists() and any(path.samefile(p) for p in [*originals, *outputs] if p.exists()):
            raise Usage(f"{path} is an input or another output")
        if path.name.casefold() in modules and any(
            path.parent.samefile(parent) for parent in (root.parent, ROOT / "lib") if parent.exists()
        ):
            raise Usage(f"{path} would replace or shadow a module")
        outputs.add(place)


def install(source, path):
    with tempfile.TemporaryDirectory(dir=path.parent) as temp:
        staged = Path(temp) / "output"
        staged.write_bytes(source.read_bytes())
        staged.chmod(source.stat().st_mode & 0o777)
        staged.replace(path)


def library(args, source, policy):
    import component
    from verify import Rejected

    page = component.declared(policy)
    out = args.out or Path(page.name + ".o")
    head = out.with_suffix(".h")
    with tempfile.TemporaryDirectory() as temp:
        folder = Path(temp)
        decl = folder / "selected.peli"
        decl.write_bytes(policy)
        options = ["--contract", page.name, decl]
        if args.assume_inputs:
            options.append("--assume-inputs")
        compile_unit(folder, args.system, args.file, source, options)
        output_paths([out, head], [args.file, args.contract], args.file, folder)
        code = folder / "unit.o"
        header = folder / "interface.h"
        try:
            header.write_text(page.header())
        except KeyError as exc:
            raise Rejected(f"unsupported C header type {exc.args[0]}") from None
        install(header, head)
        install(code, out)
    print(f"wrote {out} and {head}")
    if args.assume_inputs:
        print("the caller must establish all preconditions")
    print(f"open machine claim for {page.name}, check it with pel check {args.contract} --object {out}")
    return 0


def analyze(args, units):
    functions = len(units)
    if args.json:
        print(json.dumps({"entry": "main", "types": "checked", "status": "open",
                          "proved": False, "functions": units}, indent=2))
    else:
        print("types, ownership and loans checked")
        print(f"open machine obligations for {functions} function{'s' if functions != 1 else ''} and the program")
        if not args.types:
            print("use 'pel check --types' for source checks only")
    return 0 if args.types else 1


def run_program(binary, arguments):
    try:
        code = subprocess.run([binary, *arguments]).returncode
    except KeyboardInterrupt:
        return 130
    return 128 - code if code < 0 else code


def link_files(pairs):
    seen = set()
    for declaration, obj in pairs:
        name = declaration.stem
        if declaration.suffix != ".peli" or not name.isascii() or not name.isidentifier() or name in seen:
            raise Usage("each --link needs a distinct module name in FILE.peli")
        seen.add(name)
        yield name, declaration, obj


def links(folder, pairs):
    options, external, objects = [], {}, {}
    for i, (name, declaration, obj) in enumerate(link_files(pairs)):
        policy = folder / f"import{i}.peli"
        code = folder / f"import{i}.o"
        policy.write_bytes(declaration.read_bytes())
        code.write_bytes(obj.read_bytes())
        external[name] = {"policy": identity(policy.read_bytes()), "object": identity(code.read_bytes())}
        options.extend(["--import", name, policy])
        objects[name] = code
    return options, external, objects


def request(process, op):
    process.stdin.write(op)
    process.stdin.flush()
    header = process.stdout.readline().split()
    allowed = {b"!": (b"same", b"dirty"), b"@": (b"paths",), b"%": (b"inputs",),
               b"?": (b"units", b"built", b"error", b"same")}[op]
    if len(header) != 2 or header[0] not in allowed or not header[1].isdigit():
        raise Usage("the compiler stopped watching the program")
    kind, size = header[0], int(header[1])
    data = process.stdout.read(size)
    if len(data) != size:
        raise Usage("incomplete reply from the compiler")
    return kind, data if op in (b"@", b"%") else data.decode()


def poll(process):
    kind, data = request(process, b"?")
    if kind == b"same":
        return None
    if kind == b"error":
        return data
    try:
        return inventory(data)
    except Usage as error:
        return str(error)


def updates(process):
    with closing(Activity()) as changes:
        pending = None
        while True:
            latest = poll(process)
            if latest is not None:
                changes.follow(request(process, b"@")[1])
                pending = latest
                time.sleep(0.008)
                continue
            if pending is not None:
                yield pending
                pending = None
            changes.pause()


def watch(args):
    validate_options(args)
    command = [compiler(), "watch", args.file, ROOT / "lib"]
    for files in link_files(args.link):
        command.extend(files)
    try:
        with subprocess.Popen(command, stdin=subprocess.PIPE, stdout=subprocess.PIPE) as process:
            for index, reply in enumerate(updates(process)):
                if index:
                    print(f"\n{time.strftime('%H:%M:%S')} changed")
                if isinstance(reply, str):
                    print(reply)
                else:
                    analyze(args, reply)
                sys.stdout.flush()
                print("waiting for a change, Ctrl-C ends", file=sys.stderr, flush=True)
    except KeyboardInterrupt:
        return 0


class LastLink:
    def __init__(self, reuse):
        self.reuse = reuse
        self.previous = None

    @contextmanager
    def launch(self, folder, files):
        path = folder / "program"
        if self.reuse:
            objects = [folder / "unit.o", *files]
            inputs = tuple((obj.relative_to(folder), obj.read_bytes()) for obj in objects)
            if self.previous and self.previous[0] == inputs:
                path.write_bytes(self.previous[1])
                yield None
                return
        with start_link(folder, path, *files) as job:
            yield job
        if self.reuse and not job.returncode:
            self.previous = inputs, path.read_bytes()


class Generation:
    def __init__(self, process, folder, components, reused, total, job, exports, confirmed=False):
        self.process = process
        self.folder = folder
        self.components = components
        self.reused = reused
        self.total = total
        self.job = job
        self.exports = exports
        self.confirmed = confirmed

    def program(self):
        from verify import Rejected

        if self.job and self.job.wait():
            raise Rejected("link failed")
        return self.folder / "program"

    @functools.cached_property
    def executable(self):
        return self.program().read_bytes()

    @functools.cached_property
    def object(self):
        return (self.folder / "unit.o").read_bytes()

    def selected(self, name):
        if "." in name:
            return next((unit for unit in self.exports.values() if unit.get("function") == name), {})
        return self.exports.get(name, {})

    def claim(self, index, symbol, name):
        from verify import Rejected

        if symbol:
            error = self.folder / f"claim-{index}.error"
            if error.exists():
                raise Rejected(error.read_text())
            return (self.folder / f"claim-{index}.peli").read_bytes(), self.object
        if name not in self.components:
            raise Rejected(f"no linked component for module '{name}'")
        policy, obj = self.components[name]
        return policy.read_bytes(), obj.read_bytes()

    def current(self):
        if self.job:
            self.job.wait()
        self.confirmed = request(self.process, b"!")[0] == b"same"
        return self.confirmed


def loaded(process):
    data = request(process, b"%")[1]
    inputs = {}
    start = 0
    while start < len(data):
        end = data.find(b"\0", start)
        if end <= start or end + 33 > len(data):
            raise Usage("invalid input list from the compiler")
        name = os.fsdecode(data[start:end])
        if name in inputs:
            raise Usage("duplicate compiler input")
        inputs[name] = data[end + 1:end + 33].hex()
        start = end + 33
    return inputs


def present(process, state, requested):
    if not requested:
        if request(process, b"!")[0] == b"same":
            yield state
        return
    files = loaded(process)
    unchanged = False
    while request(process, b"!")[0] == b"same":
        info = {"inputs": files, "unchanged": unchanged}
        if not unchanged and isinstance(state, Generation):
            info["build"] = {"reused": state.reused, "total": state.total}
        yield state, info
        unchanged = True


def generations(args, out=None, *, proposal=None, combined=False):
    requested = getattr(args, "requests", False)
    if any(p.suffix != ".c" for p in args.host):
        raise Usage("--host expects a C source file")
    links = list(link_files(args.link))
    linker = LastLink(args.watch and out is None and not args.host and not links)
    originals = [args.file, *args.host, *(p for pair in args.link for p in pair)]
    with tempfile.TemporaryDirectory() as temp:
        frame = Path(temp) / "frame"
        command = [compiler(), "watch-build", args.file, ROOT / "lib", SYSTEM, frame]
        command.extend(build_options(args))
        names = (proposal,) if proposal else checked_symbols(args)
        for name in names:
            command.extend(["--claim-result" if args.exact_result else "--claim", name])
        for files in links:
            command.extend(files)
        if combined:
            command.extend(["--claim-chain", *names])
        for path in args.host:
            command.extend(["--host", path])
        with (subprocess.Popen(command, stdin=subprocess.PIPE, stdout=subprocess.PIPE) as process,
              closing(Activity()) as changes):
            imports = {name: frame / f"import{i}.o" for i, (name, _, _) in enumerate(links)}
            ready = False
            while True:
                kind, data = request(process, b"?")
                if kind == b"same":
                    if ready and not requested:
                        print("waiting for a change, Ctrl-C ends", file=sys.stderr, flush=True)
                        ready = False
                    changes.pause()
                    continue
                try:
                    if args.watch and not requested:
                        changes.follow(request(process, b"@")[1])
                    if kind == b"built":
                        counts, listing = data.split("\n", 1)
                        reused, total = map(int, counts.split())
                        units = inventory(listing)
                        if proposal and not getattr(args, "through", None):
                            state = Generation(process, frame, {}, reused, total, None, units)
                            yield from present(process, state, False)
                            ready = args.watch and state.confirmed
                            continue
                        if out is not None:
                            output_paths([out], originals, args.file, frame)
                        objects = imports.copy()
                        collect_components(frame, units, {}, objects)
                        parts = {name: (path.with_suffix(".peli") if name in imports
                                        else frame / "inputs" / f"{name}.peli", path)
                                 for name, path in objects.items()}
                        files = [*objects.values(), *adapter_files(frame, args.host)]
                        try:
                            with linker.launch(frame, files) as job:
                                state = Generation(process, frame, parts, reused, total, job, units)
                                yield from present(process, state, requested)
                                ready = args.watch and state.confirmed
                            continue
                        except subprocess.CalledProcessError:
                            result = "link failed"
                    elif kind == b"error":
                        result = data
                    else:
                        raise Usage("unexpected build reply from the compiler")
                    yield from present(process, result, requested)
                    ready = args.watch
                finally:
                    if frame.exists():
                        shutil.rmtree(frame)


def watch_build(args):
    from verify import Rejected

    validate_options(args)
    if args.system != SYSTEM:
        raise Usage("build an executable on its target system")
    if args.objects or args.obligations:
        raise Usage("save --objects or --obligations in a single build without --watch")
    out = args.out or Path(args.file.stem)
    try:
        with closing(generations(args, out)) as builds:
            for state in builds:
                if isinstance(state, str):
                    print(state, flush=True)
                else:
                    if not state.current():
                        continue
                    try:
                        install(state.program(), out)
                    except Rejected as error:
                        print(error, flush=True)
                    else:
                        print(f"wrote {out}, reused {state.reused} of {state.total} functions, machine obligations open", flush=True)
    except KeyboardInterrupt:
        return 0


def collect_components(folder, units, external, objects):
    for unit in units.values():
        if unit["kind"] != "component":
            continue
        name = unit["module"]
        part = folder / "parts" / name
        code = part / "unit.o"
        policy = folder / "inputs" / f"{name}.peli"
        external[name] = {"policy": identity(policy.read_bytes()), "object": identity(code.read_bytes())}
        objects[name] = code


@contextmanager
def keep_objects(path, objects):
    if path is None:
        yield
        return
    with ExitStack() as undo:
        path.mkdir(mode=0o700)
        undo.callback(path.rmdir)
        for name, source in objects.items():
            target = path / f"{name}.o"
            with target.open("xb") as out:
                undo.callback(target.unlink)
                out.write(source.read_bytes())
        yield
        undo.pop_all()


def adapter_files(folder, sources):
    header = folder / "pel_host.h"
    if not header.exists():
        if sources:
            raise Usage("--host requires at least one extern fn")
        return []
    if any(p.suffix != ".c" for p in sources):
        raise Usage("--host expects a C source file")
    return [folder / "pel.platform.o", *(folder / f"host{i+1}.c" for i in range(len(sources)))]


def hosts(folder, sources):
    files = adapter_files(folder, sources)
    if not files:
        return {}, []
    records = {p.name: identity(p.read_bytes()) for p in [folder / "pel_host.h", files[0]]}
    for path, src in zip(files[1:], sources):
        data = src.read_bytes()
        path.write_bytes(data)
        records[path.name] = identity(data)
    return records, files


def application(args, source):
    validate_options(args)
    system = getattr(args, "system", SYSTEM)
    if system != SYSTEM and args.command == "build":
        raise Usage("build an executable on its target system")
    with tempfile.TemporaryDirectory() as temp:
        folder = Path(temp)
        options, external, objects = links(folder, args.link)
        options.extend(build_options(args))
        if args.command == "check":
            options.append("--types")
        units = compile_unit(folder, system, args.file, source, options)
        if args.command == "check":
            return analyze(args, units)
        native, adapters = hosts(folder, args.host)
        collect_components(folder, units, external, objects)
        files = [*objects.values(), *adapters]
        binary = folder / "program"
        if args.command == "run":
            link(folder, binary, *files)
            return run_program(binary, args.args)
        out = args.out or Path(args.file.stem)
        paths = [p for p in (out, args.obligations, args.objects) if p is not None]
        originals = [args.file, *args.host, *(p for pair in args.link for p in pair)]
        if native:
            objects["pel.platform"] = folder / "pel.platform.o"
        output_paths(paths, originals, args.file, folder)
        program = folder / "unit.o"
        objects["pel.program"] = program
        if args.obligations is None:
            link(folder, binary, *files)
            with keep_objects(args.objects, objects):
                install(binary, out)
        else:
            from verify import digest

            try:
                output, target_path = destination(out), destination(args.obligations)
            except ValueError as e:
                raise Usage(str(e)) from None
            with tempfile.TemporaryDirectory(dir=output.parent) as directory:
                binary = Path(directory) / "program"
                link(folder, binary, *files)
                report = {
                    "format": "pel-program-obligations-v1",
                    "status": "open",
                    "entry": "main",
                    "target": {"architecture": "aarch64", "system": system},
                    "compiler_sha256": digest(compiler().read_bytes()),
                    "inputs": {p.name: identity(p.read_bytes()) for p in sorted((folder / "inputs").iterdir())},
                    "components": external,
                    "host": native,
                    "functions": units,
                    "object": identity(program.read_bytes()),
                    "executable": identity(binary.read_bytes()),
                    "open": ["function_behavior", "memory_and_effects", "calls", "runtime", "linkage", "program_behavior"],
                }
                if any("parallel" in unit for unit in units.values()):
                    report["open"].extend(["thread_lifetimes", "memory_visibility", "thread_runtime"])
                with keep_objects(args.objects, objects):
                    publish(output, target_path, binary, report)
            print(f"wrote open machine obligations to {target_path}")
    print(f"wrote {out}")
    return 0
