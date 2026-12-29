import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import component
import offer
from author.compose import caller_roles, compose
from check import submission
from contract import Unsaid, functions
from verify import ROOT, Compiler, Rejected, Session, digest, stamp


def invoke(command, data=None):
    run = subprocess.run(command, input=data, capture_output=True)
    if run.returncode:
        reason = (run.stderr or run.stdout).decode(errors="replace").strip()
        raise Rejected(reason or f"{Path(command[0]).name} stopped with {run.returncode}")
    return run.stdout


def claim(binaries, declaration, convention, store):
    profile = store / convention
    local = profile.with_suffix(".peli")
    local.write_bytes(declaration)
    invoke(
        [
            sys.executable,
            "-IB",
            ROOT / "core/offer.py",
            "claim",
            local,
            profile,
            "--bin",
            binaries,
            "--" + convention,
        ]
    )
    return profile


def receive(binaries, profile, package, text, python, *, program=None, obj=None, image=None):
    page = component.declared(text)
    readers = [[binaries / "pel-accept"]]
    if python:
        readers.append([sys.executable, "-IB", ROOT / "core/check/submission.py"])
    pin = json.loads(invoke([*readers[0], "--identify", profile]))["Claim"]
    requested = submission.request(package)
    body = (package / "body.bin").read_bytes()
    targets = ["--linked", program, page.name] if program else ["--image", image] if image else []
    receipts = []
    failures = []
    for reader in readers:
        try:
            receipt = json.loads(invoke([*reader, "--still", "--verify", profile, pin, package, *targets]))
            if not receipt.get("Accepted") or receipt["Claim"] != pin or receipt["Image"] != digest(body):
                raise Rejected("the receipt does not match the requested claim and code")
            receipts.append(receipt)
        except Rejected as e:
            failures.append(str(e))
    if failures:
        raise Rejected("\n".join(dict.fromkeys(failures)))
    receipt = receipts[0]
    if any(r["Evidence"] != requested["Evidence"] or r["Image"] != requested["Image"] for r in receipts):
        raise Rejected("the submission changed during verification")
    receipt["Python"] = python
    result = dict(accepted=True, symbol=page.name, scope="component", receipt=receipt)
    if obj:
        data = obj.read_bytes()
        offset, actual = component.selected(data, page)
        if actual != body:
            raise Rejected(f"the object symbol '{page.name}' differs from the proved code")
        result["object"] = dict(name=page.name, bytes=len(body), at=offset, sha256=digest(data))
    if program:
        file = program.read_bytes()
        linked = component.match(file, page.name, body)
        if obj and data[:4] != file[:4]:
            raise Rejected("object and program target different systems")
        if page.macos and linked["platform"] != "macos-arm64":
            raise Rejected("the declaration requires macOS")
        for answer in receipts:
            component.confirm(answer, linked)
        result.update(program=linked, program_status="open")
    return result


def callee(binaries, implementation, interface, target, store):
    target.mkdir()
    if isinstance(implementation, Path):
        count = submission.package_count(implementation)
        for name in ["body.bin", *(f"{i:03}.holproof" for i in range(count))]:
            path = implementation / name
            submission.regular(path, (1 << 20) - 1 if name == "body.bin" else 1 << 30)
            shutil.copyfile(path, target / name)
        with tempfile.TemporaryDirectory(dir=store) as tmp:
            profile = claim(binaries, interface, "callee", Path(tmp))
            receive(binaries, profile, target, interface, False)
        return
    build = store / "proof"
    with Session(binaries, ROOT / "prover/theories") as session:
        session.check(implementation, interface=interface, callee=True, compact=True, output=build)
        model = {proof.path.stem: proof.path for proof in session.base}
        offer.pack(build, target, model=model)


def prepare(binaries, interface, callers, wrapper, reuse, store):
    inputs = dict(interface=digest(interface), sources=[digest(text) for text in callers])
    if reuse:
        previous = json.loads((reuse / "caller/inputs.json").read_bytes())
        if not isinstance(previous, dict) or previous.get("inputs") != inputs:
            raise Rejected("the caller sources or helper declaration changed since the selected build")
        compiler = Compiler(binaries / "pel-core", store)
        for level, layer in enumerate(offer.layers(compiler, interface, callers), 1):
            _, generated, _, front, _ = layer
            file = f"front{level}.bin"
            if (reuse / "caller" / file).read_bytes() != front:
                raise Rejected(f"the code generated for caller {level} changed")
            (wrapper / file).write_bytes(front)
        for i, name in enumerate(caller_roles(len(callers))):
            path = reuse / "package" / f"{i:03}.holproof"
            submission.regular(path, 1 << 30)
            shutil.copyfile(path, wrapper / f"{name}.holproof")
    else:
        generated = offer.prepare_callers(binaries, interface, callers, wrapper)
    proofs = {name: stamp(wrapper / f"{name}.holproof") for name in caller_roles(len(callers))}
    if reuse and proofs != previous.get("proofs"):
        raise Rejected("a caller proof changed since the selected build")
    record = dict(inputs=inputs, proofs=proofs)
    (wrapper / "inputs.json").write_text(json.dumps(record, indent=2) + "\n")
    return generated


def build(binaries, args, out, store):
    contract, implementation = args.callee
    paths = [contract, *args.callers]
    supplied = implementation.is_dir()
    if not supplied:
        paths.append(implementation)
    frozen = {path: path.read_bytes() for path in paths}
    request = submission.request(implementation) if supplied else None
    interface = frozen[contract]
    callers = [frozen[p] for p in args.callers]
    wrapper = out / "caller"
    wrapper.mkdir()
    generated = prepare(binaries, interface, callers, wrapper, args.reuse, store)
    name = component.declared(generated).name
    entry = functions(callers[-1].decode()).get(name)
    if entry is None:
        raise Rejected("the caller source does not identify the compiled entry")
    declaration = entry.page().encode()
    (out / "contract.peli").write_bytes(declaration)
    helper = out / "callee"
    callee(binaries, frozen.get(implementation, implementation), interface, helper, store)
    profile = claim(binaries, declaration, "caller", store)
    package = out / "package"
    compose(profile, wrapper, helper, package)
    for proof in wrapper.glob("*.holproof"):
        proof.unlink()
    obj = out / "component.o"
    obj.write_bytes(
        invoke([binaries / "pel-receive", "--object", args.system, name], (package / "body.bin").read_bytes())
    )
    answer = receive(binaries, profile, package, declaration, args.python, obj=obj)
    if any(path.read_bytes() != source for path, source in frozen.items()):
        raise Rejected("source changed during composition")
    if supplied:
        selected = submission.request(helper)
        if request != submission.request(implementation) or any(
            request[key] != selected[key] for key in ("Evidence", "Image")
        ):
            raise Rejected("the supplied helper changed during composition")
    answer.update(
        declaration=declaration.decode(),
        callers=len(callers),
        caller_proofs_reused=len(callers) if args.reuse else 0,
        callee_provided=supplied,
        callee_image=digest((helper / "body.bin").read_bytes()),
    )
    return answer


def verify(binaries, args, store):
    if args.file.suffix != ".peli" or args.more or args.records or args.watch:
        raise Rejected("choose a single .peli file and a submission package")
    if args.image and args.program:
        raise Rejected("choose either --image or --program")
    text = args.file.read_bytes()
    profile = claim(binaries, text, args.convention, store)
    return receive(
        binaries,
        profile,
        args.bundle,
        text,
        args.python,
        program=args.program,
        obj=args.object,
        image=args.image,
    )


def run(binaries, args):
    try:
        with tempfile.TemporaryDirectory() as tmp:
            if args.command == "compose":
                with offer.publish(args.out) as out:
                    result = build(binaries, args, out, Path(tmp))
            else:
                result = verify(binaries, args, Path(tmp))
    except (Rejected, OSError, ValueError, Unsaid) as error:
        if args.json:
            print(json.dumps(dict(accepted=False, reason=str(error)), indent=2))
        else:
            print(f"refused: {error}", file=sys.stderr)
        return 1
    if args.json:
        print(json.dumps(result, indent=2))
        return 0
    if args.command == "compose":
        print(result["declaration"].strip())
        print(f"wrote {args.out / 'component.o'} and {args.out / 'package'}")
        if args.reuse:
            print(f"reused caller evidence from {args.reuse}")
    print(
        f"accepted {result['symbol']}, {result['receipt']['Bytes']} bytes, SHA-256 {result['receipt']['Image']}"
    )
    if args.python:
        print("both the Go and Python readers accepted the proof")
    if "program" in result:
        print(f"the claim covers this symbol in {args.program} only")
        component.show_padding(result["program"])
    return 0
