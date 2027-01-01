import contextlib
import json
from pathlib import Path
import shutil
import sys
import tempfile

from author import evidence
from check.submission import request, sequence_id
from composition import invoke
from verify import Compiler, MODEL, Prover, ROOT, Rejected, Worker, basis, digest


def replay(binaries, profile, package, image, predicate, placement, python, options, fields):
    readers = [[binaries / "pel-accept"]]
    if python:
        readers.append([sys.executable, "-IB", ROOT / "core/check/submission.py"])
    pin = json.loads(invoke([*readers[0], "--identify", profile]))["Claim"]
    selected = request(package)
    expected = dict(Accepted=True, Claim=pin, Predicate=predicate,
                    Image=digest(image), Bytes=len(image), Evidence=selected["Evidence"],
                    Linked=placement["sha256"], Platform=placement["platform"], **fields)
    if selected["Image"] != expected["Image"]:
        raise Rejected("the submitted image differs from the selected executable")
    args = ["--verify", profile, pin, package, *options]
    receipts = []
    for reader in readers:
        receipt = json.loads(invoke([*reader, *args]))
        if any(receipt.get(k) != v for k, v in expected.items()):
            raise Rejected("the receipt does not match the selected claim and code")
        if receipts and receipt != receipts[0]:
            raise Rejected("the two readers disagree")
        receipts.append(receipt)
    return receipts[0]


def prepare(compiler, prover, model, profile, package, text, selection, produce, shared=None):
    source, submit = selection.statement(compiler, text)
    policy, _ = prover.build("policy", model[:3], [source])
    shutil.copyfile(policy.path, profile / "policy.holproof")
    (profile / "predicate").write_bytes(selection.predicate.encode("ascii") + b"\n")
    if produce:
        package.mkdir()
        parts = submit(prover, model, policy, package)
        evidence.write(package, [*model[3:], *parts], shared)
    return source, policy


def record(bundle, text, executable, source):
    (bundle / "contract.peli").write_bytes(text)
    (bundle / "policy.thy").write_bytes(source)
    (bundle / "program").write_bytes(executable)


def install(profile, model):
    profile.mkdir()
    for part in model[:3]:
        shutil.copyfile(part.path, profile / part.path.name)


def check(binaries, bundle, text, selection, executable, python, produce):
    package = bundle / "submission"
    with tempfile.TemporaryDirectory() as tmp:
        store = Path(tmp)
        path = store / "executable"
        path.write_bytes(executable)
        compiler = Compiler(binaries / "pel-core", store)
        profile = store / "claim"
        with contextlib.closing(Worker(binaries / "pel-prover", "--worker")) as worker:
            prover = Prover(worker, store)
            model = basis(prover, ROOT / "prover/theories", MODEL if produce else MODEL[:3])
            install(profile, model)
            source, _ = prepare(compiler, prover, model, profile, package, text, selection, produce)
            if produce:
                record(bundle, text, executable, source)
        options, fields = selection.link(path)
        receipt = replay(binaries, profile, package, selection.image, selection.predicate,
                         selection.placement, python, options, fields)
    return dict(accepted=True, receipt=receipt, interface=digest(text), python=python,
                program=selection.placement, policy_source=digest(source))


def receive(readers, packet, expected):
    if packet["Image"] != expected["Image"]:
        raise Rejected("the submitted image differs from the selected executable")
    receipts = []
    reuse = {}
    for name, reader in readers.items():
        reply = reader.request(packet)
        if not isinstance(reply, dict):
            raise Rejected(f"invalid response from the {name} reader")
        if reply.get("Error"):
            raise Rejected(reply["Error"])
        receipt = reply.get("Result")
        if (not isinstance(receipt, dict) or receipt.get("Accepted") is not True or
                type(receipt.get("Steps")) is not int or receipt["Steps"] <= 0 or
                any(receipt.get(k) != v for k, v in expected.items())):
            raise Rejected("the receipt does not match the selected claim and code")
        if receipts and receipt != receipts[0]:
            raise Rejected("the two readers disagree")
        receipts.append(receipt)
        files, steps = reply.get("ReusedFiles"), reply.get("ReusedSteps")
        if type(files) is not int or type(steps) is not int or files < 0 or not 0 <= steps < receipt["Steps"]:
            raise Rejected(f"invalid reuse totals from the {name} reader")
        reuse[name] = dict(files=files, steps=steps)
    return receipts[0], reuse


def check_sites(binaries, bundle, text, sites, executable, python, produce):
    if not produce and {f.name for f in bundle.iterdir()} != {str(i) for i in range(len(sites))}:
        raise Rejected("expected one numbered proof directory per --site, in the same order")
    results = []
    with tempfile.TemporaryDirectory() as tmp, contextlib.ExitStack() as stack:
        store = Path(tmp)
        path = store / "program"
        path.write_bytes(executable)
        compiler = Compiler(binaries / "pel-core", store)
        profile = store / "claim"
        worker = stack.enter_context(contextlib.closing(Worker(binaries / "pel-prover", "--worker")))
        model = basis(Prover(worker, store), ROOT / "prover/theories", MODEL if produce else MODEL[:3])
        install(profile, model)
        target = sequence_id("target", [part.sha for part in model[:3]])
        readers = {"go": stack.enter_context(contextlib.closing(Worker(binaries / "pel-accept", "--batch")))}
        if python:
            second = Worker(sys.executable, "-IB", ROOT / "core/check/submission.py", "--batch")
            readers["python"] = stack.enter_context(contextlib.closing(second))
        shared = {}
        for i, site in enumerate(sites):
            folder = bundle / str(i)
            package = folder / "submission"
            if produce:
                folder.mkdir()
            try:
                with tempfile.TemporaryDirectory(dir=store) as scratch:
                    prover = Prover(worker, Path(scratch))
                    source, policy = prepare(compiler, prover, model, profile, package, text, site, produce, shared)
                    if produce:
                        record(folder, text, executable, source)
                    pin = sequence_id("claim", [target, policy.sha, site.predicate])
                    packet = request(package, linked=(path, site.symbol), profile=(profile, pin))
                    expected = dict(Accepted=True, Claim=pin, Target=target, Policy=policy.sha,
                                    Predicate=site.predicate, Image=digest(site.image), Bytes=len(site.image),
                                    Evidence=packet["Evidence"], Symbol=site.symbol,
                                    Linked=site.placement["sha256"], Platform=site.placement["platform"])
                    receipt, reuse = receive(readers, packet, expected)
                    results.append(dict(accepted=True, receipt=receipt, interface=digest(text), python=python,
                                        program=site.placement, policy_source=digest(source), reused=reuse))
            except (OSError, ValueError, Rejected) as error:
                raise Rejected(f"site {i}: {error}") from error
    return results
