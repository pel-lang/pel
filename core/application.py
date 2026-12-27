from contextlib import ExitStack, contextmanager
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

import component
from obligations import destination, identity, publish
from verify import ROOT, SYSTEM, Rejected, digest


class Usage(ValueError):
    pass


def main_source(text):
    cleaned = re.sub(rb'//[^\n]*|"(?:[^"\\]|\\.)*(?:"|$)', b" ", text)
    return re.search(rb"\bfn\s+main\s*\(\s*\)", cleaned) is not None


def validate_options(args):
    if args.function and args.function not in ("main", ["main"]):
        raise Usage("a program with fn main() starts at main")
    common = {"work", "command", "file", "function", "link"}
    allowed = {"build": {"system", "out", "obligations", "host", "objects"}, "run": {"args", "host"}, "check": {"types", "json"}}
    if args.command == "check" and args.types:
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
    units, calls = {}, []
    for row in listing.splitlines():
        kind, name, *extra = row.split("\t")
        if kind == "call":
            calls.append((name, extra[0]))
        elif kind in ("body", "import", "host", "component") and name not in units:
            units[name] = {"kind": kind, "status": "open", "calls": []}
            if kind == "component":
                units[name]["module"] = extra[0]
        else:
            raise Usage("inconsistent compiler inventory")
    for name, to in calls:
        if name not in units or to not in units:
            raise Usage("unresolved call in compiler inventory")
        units[name]["calls"].append(to)
    return units


def link(folder, output, *files):
    try:
        subprocess.run(["cc", "-O3", folder / "unit.o", *files, "-o", output], check=True)
    except FileNotFoundError:
        raise Usage("install the system C toolchain to link an executable") from None


def output_paths(paths, originals, root, folder):
    modules = {p.name.casefold() for p in (folder / "inputs").iterdir()}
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


def poll(process):
    process.stdin.write(b"?")
    process.stdin.flush()
    header = process.stdout.readline().split()
    if len(header) != 2 or header[0] not in (b"units", b"error", b"same") or not header[1].isdigit():
        raise Usage("the compiler stopped watching the program")
    kind, size = header[0], int(header[1])
    data = process.stdout.read(size)
    if len(data) != size:
        raise Usage("incomplete reply from the compiler")
    if kind == b"same":
        return None
    if kind == b"error":
        return data.decode()
    try:
        return inventory(data.decode())
    except Usage as error:
        return str(error)


def updates(process):
    pending = None
    while True:
        latest = poll(process)
        if latest is not None:
            pending = latest
            time.sleep(0.008)
            continue
        if pending is not None:
            yield pending
            pending = None
        time.sleep(0.04)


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
    if not objects:
        raise Usage("--objects needs a component or --link")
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


def hosts(folder, sources):
    header = folder / "pel_host.h"
    if not header.exists():
        if sources:
            raise Usage("--host requires at least one extern fn")
        return {}, []
    if any(p.suffix != ".c" for p in sources):
        raise Usage("--host expects a C source file")
    records = {"pel_host.h": identity(header.read_bytes())}
    objects = ["-include", header]
    for i, src in enumerate([ROOT / "lib/platform.c", *sources]):
        path = folder / ("platform.c" if not i else f"host{i}.c")
        data = src.read_bytes()
        path.write_bytes(data)
        records[path.name] = identity(data)
        objects.append(path)
    return records, objects


def application(args, source):
    validate_options(args)
    system = getattr(args, "system", SYSTEM)
    if system != SYSTEM and args.command == "build":
        raise Usage("build an executable on its target system")
    with tempfile.TemporaryDirectory() as temp:
        folder = Path(temp)
        options, external, objects = links(folder, args.link)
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
            originals.append(ROOT / "lib/platform.c")
        output_paths(paths, originals, args.file, folder)
        if args.obligations is None:
            link(folder, binary, *files)
            with keep_objects(args.objects, objects):
                install(binary, out)
        else:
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
                    "executable": identity(binary.read_bytes()),
                    "open": ["function_behavior", "memory_and_effects", "calls", "runtime", "linkage", "program_behavior"],
                }
                with keep_objects(args.objects, objects):
                    publish(output, target_path, binary, report)
            print(f"wrote open machine obligations to {target_path}")
    print(f"wrote {out}")
    return 0
