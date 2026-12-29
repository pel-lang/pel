import contextlib
import json
from pathlib import Path
import struct
import sys
import tempfile

import component
import definitions
import objects
import offer
import program
from author import invoke as proof
from check import submission
from contract import Unsaid
from verify import CONTRACT, HERE, OUTPUT, InstalledCompiler, Rejected, digest, invoke, public


def require(args):
    checking = args.command == "check"
    names = definitions.options(args, checking)
    if len(names) != 1 or args.watch or args.object or (args.write_contract if checking else args.image):
        raise Rejected(
            "--calls needs one named helper without --watch, --object, --image or --write-contract"
        )
    return names[0]


def helpers(compiler, selected, data, name, system):
    names = sorted({n for n, *_ in objects.functions(data) if n.isascii() and n.isidentifier()})
    if name not in names:
        raise Rejected(f"no executable entry for '{name}'")
    outputs = tuple(str(i) for i in range(len(names)))
    bodies = compiler.render(outputs, "entries", selected, OUTPUT, *names)
    isolated = {}
    for symbol, result in zip(names, bodies, strict=True):
        if result[:1] != b"\0":
            if symbol == name:
                raise Rejected(result[1:].decode() or f"no body for '{name}'")
            continue
        if symbol != name:
            try:
                _, actual = component.extract(data, symbol, True)
                (ordinary,) = compiler.render(
                    ("body.bin",), "compile", result[1:], OUTPUT, "--system", system
                )
            except Rejected:
                continue
            if ordinary != actual:
                continue
        isolated[symbol] = result[1:]
    return isolated


def placed(compiler, selected, helpers, data, name, system):
    body, symbols, calls = compiler.render(
        ("body.bin", "symbols.tsv", "calls.tsv"), "compile-isolated", selected, OUTPUT, system, *helpers
    )
    places = program.regions(symbols.decode(), helpers)
    start = None
    for symbol, offset, size in places:
        at, actual = component.extract(data, symbol, True)
        if start is None:
            start = at - offset
        if at != start + offset or actual != body[offset : offset + size]:
            raise Rejected(f"'{symbol}' differs from the recompiled isolated entry or its placement")
    if start < 0 or start % 4 or data[start : start + len(body)] != body:
        raise Rejected("the executable differs from the locally recompiled program body")
    if objects.held(data, objects.address(data, start), len(body)) != body:
        raise Rejected("the program body must occupy one continuous read-only mapping")
    sites = []
    adapter = None
    for row in calls.decode().splitlines():
        callee, caller, offset, stack, keep = row.split("\t")
        if callee != name:
            continue
        shape = proof.Adapter(int(stack), keep == "1")
        if keep not in ("0", "1") or adapter is not None and adapter != shape:
            raise Rejected("inconsistent adapter at the selected calls")
        adapter = shape
        sites.append(dict(caller=caller, at=start + int(offset)))
    if not sites:
        raise Rejected(f"no direct calls to '{name}' in the selected program")
    interval, _ = proof.select(data, name, [s["at"] for s in sites], adapter, origin=start)
    return interval, sites, dict(at=start, bytes=len(body), sha256=digest(body))


def replay(binaries, local, package, interval, python):
    executable = binaries / "pel-accept"
    pin = json.loads(invoke(executable, "--identify", local))["Claim"]
    original = submission.request(package)
    path = local.parent / "interval.bin"
    path.write_bytes(interval.image)
    request = ("--verify", local, pin, package, "--image", path)
    receipt = json.loads(invoke(executable, *request))
    if not (
        receipt["Accepted"]
        and receipt["Claim"] == pin
        and receipt["Predicate"] == "invoked"
        and receipt["Image"] == original["Image"] == digest(interval.image)
        and receipt["Bytes"] == len(interval.image)
        and receipt["Evidence"] == original["Evidence"]
    ):
        raise Rejected("the receipt differs from the selected call interval")
    if python:
        other = json.loads(
            invoke(sys.executable, "-IB", HERE / "check/submission.py", *request, home=binaries)
        )
        if other != receipt:
            raise Rejected("the checkers disagree about the call interval")
    if submission.request(package) != original:
        raise Rejected("the submission changed during verification")
    return receipt


def evaluate(binaries, args, folder, package):
    name = require(args)
    files, _, data = definitions.snapshot(args)
    if args.entry not in public(files.source):
        raise Rejected(f"expected a public entry '{args.entry}'")
    _, code = component.extract(data, name, True)
    linked = component.match(data, name, code)
    system = linked["platform"].removesuffix("-arm64")
    compiler = InstalledCompiler(binaries / "pel-core", folder)
    selected = files.entry(compiler, args.entry)
    bodies = helpers(compiler, selected, data, name, system)
    interval, sites, payload = placed(compiler, selected, bodies, data, name, system)
    source, defined, interface, _ = definitions.translate(compiler, bodies[name], name, component.declared)
    generated = compiler.render((*CONTRACT, "candidate.thy"), "prove", code, defined, OUTPUT)
    local = folder / "profile"
    local.mkdir()
    target = package if args.command == "check" else None
    proof.prepare(binaries, interval, generated, local=local, submission=target)
    receipt = replay(binaries, local, package, interval, args.python)
    if definitions.snapshot(args) != (files, None, data):
        raise Rejected("the program or source changed during the call check")
    calls = interval.calls
    adapter = calls.frame
    return dict(
        accepted=True,
        scope="calls",
        entry=args.entry,
        symbol=name,
        selected=digest(source),
        definition=digest(interface),
        program=linked,
        payload=payload,
        calls=sites,
        adapter=dict(
            at=calls.front,
            bytes=adapter.length,
            frame=adapter.room,
            stack_words=adapter.count,
            save_x15=adapter.keep,
        ),
        program_status="open",
        receipt=receipt,
        python=args.python,
    )


def run(binaries, args):
    try:
        with tempfile.TemporaryDirectory() as temp, contextlib.ExitStack() as contexts:
            folder = Path(temp)
            if args.command == "verify":
                package = args.bundle
            elif args.out:
                package = contexts.enter_context(offer.publish(args.out))
            else:
                package = folder / "proof"
                package.mkdir()
            result = evaluate(binaries, args, folder, package)
    except (Rejected, Unsaid, OSError, ValueError, objects.Unread, struct.error, IndexError) as error:
        if args.json:
            print(json.dumps(dict(accepted=False, scope="calls", reason=str(error))))
            return 1
        raise Rejected(str(error)) from None
    if args.json:
        print(json.dumps(result, indent=2))
        return 0
    print(f"Checked {result['symbol']} against its definition in {args.program}.")
    for site in result["calls"]:
        print(f"  {site['caller']} calls at byte {site['at']} and resumes at byte {site['at'] + 4}")
    print("Each branch assumes loaded protected code and a 16-byte-aligned stack pointer.")
    print("Registers x0 through x7, x15 and outgoing argument words must fit in 64 bits.")
    adapter = result["adapter"]
    if adapter["bytes"]:
        print(f"The adapter needs {adapter['frame']} readable and writable bytes below the stack pointer.")
    print("Reaching these branches and the rest of the program remain open.")
    return 0
