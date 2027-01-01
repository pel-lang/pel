import argparse
import gc
import hashlib
import importlib.util
import json
import os
from itertools import islice
from pathlib import Path
import re
import stat
import sys
import threading
from types import SimpleNamespace
from typing import NamedTuple


FORMAT = "pel-arm64-1"


def sequence_id(role, hashes):
    data = "\n".join([FORMAT + " " + role, *hashes, ""])
    return hashlib.sha256(data.encode("ascii")).hexdigest()


def package_count(directory):
    with os.scandir(directory) as files:
        count = sum(1 for _ in islice(files, 66)) - 1
    if not 1 <= count <= 64:
        raise ValueError("expected an image and one to 64 proof files")
    return count


def regular(path, limit):
    info = path.lstat()
    if not stat.S_ISREG(info.st_mode) or not 0 < info.st_size <= limit:
        raise ValueError(f"invalid file {path}")


def sha(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        while block := stream.read(1 << 20):
            h.update(block)
    return h.hexdigest()


def request(directory, linked=None, profile=None):
    count = package_count(directory)
    sums = []
    for i in range(count):
        path = directory / f"{i:03}.holproof"
        regular(path, 1 << 30)
        sums.append(sha(path))
    body = directory / "body.bin"
    regular(body, (1 << 20) - 1)
    item = dict(
        Package=str(directory.absolute()),
        Image=sha(body),
        Evidence=sequence_id("evidence", sums),
    )
    if linked:
        binary, symbol = linked
        path = Path(binary).absolute()
        item.update(Executable=str(path), Symbol=symbol, Linked=sha(path))
    if profile:
        directory, pin = profile
        item.update(Profile=str(Path(directory).absolute()), Claim=pin)
    return item


class ProofFile(NamedTuple):
    digest: str
    steps: int
    offset: int
    types: tuple
    delta: SimpleNamespace


class Replay:
    def __init__(self, k, prior):
        self.k = k
        self.prior = prior
        self.parts = []
        self.files = []
        self.saved = 0
        self.hits = 0

    def restore(self, file):
        types = self.k.types
        self.k.need(len(types.items) == file.offset, "inconsistent type context")
        for i, item in enumerate(file.types, file.offset):
            self.k.need(types.add(item) == i, "inconsistent type order")
        self.files.append(file)
        self.parts.append(file.delta)
        self.hits += 1
        self.saved += file.steps

    def read(self, path, *, final=False):
        k = self.k
        regular(path, 1 << 30)
        i = len(self.files)
        if not final and self.hits == i and i < len(self.prior):
            old = self.prior[i]
            if old.digest == sha(path):
                self.restore(old)
                return []
        start = len(k.types.items)
        k.enter(self.parts)
        k.Stream.cur = k.Delta()
        proved, info = [], {}
        count, _ = k.read(path, proved, set(), info)
        k.Stream.cur.named.update(info["fresh"])
        k.clear_terms()
        k.check_logic()
        delta = SimpleNamespace(**vars(k.Stream.cur))
        k.Stream.cur = None
        self.files.append(
            ProofFile(info["digest"], count, start, tuple(k.types.items[start:]), delta)
        )
        self.parts.append(delta)
        return proved


def profile(k, replay, directory, predicate=None):
    if predicate is None:
        for name in ("base", "arm", "machine", "policy"):
            k.need(
                not replay.read(directory / (name + ".holproof")),
                "unexpected theorem export in claim",
            )
        name = directory / "predicate"
        regular(name, 256)
        raw = name.read_bytes()
        k.need(
            re.fullmatch(rb"[A-Za-z_][A-Za-z_0-9]{0,254}\n", raw),
            "invalid predicate name",
        )
        predicate = raw[:-1].decode("ascii")
    else:
        for file in replay.prior[:4]:
            replay.restore(file)
    k.enter(replay.parts)
    seq = k.ta("bytes")
    k.need(
        predicate in replay.parts[3].defs and k.consts[predicate] == k.fun(seq, k.BOOL),
        "expected a local predicate on byte strings",
    )
    hashes = [file.digest for file in replay.files]
    target = sequence_id("target", hashes[:3])
    return dict(
        Format=FORMAT,
        Target=target,
        Policy=hashes[3],
        Predicate=predicate,
        Claim=sequence_id("claim", [target, hashes[3], predicate]),
        Files=4,
        Steps=sum(file.steps for file in replay.files),
        Accepted=False,
    )


def beside(name):
    path = Path(__file__).resolve().with_name(name + ".py")
    spec = importlib.util.spec_from_file_location(name, path)
    made = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(made)
    return made


def interval_selection(fields):
    path, first, second, raw = fields
    if first == second or not all(
        re.fullmatch(r"[a-zA-Z_][a-zA-Z_0-9]{0,254}", name)
        for name in (first, second)
    ):
        raise ValueError("expected distinct valid symbols")
    if not re.fullmatch(r"[1-9][0-9]{0,6}", raw) or int(raw) >= 1 << 20 or int(raw) % 4:
        raise ValueError("expected a positive aligned split in canonical decimal")
    return path, first, second, int(raw)


class Regions(NamedTuple):
    program: str
    names: list


def linked_image(result, selection, image, requested, still):
    file = Path(selection[0]).read_bytes()
    linked_hash = hashlib.sha256(file).hexdigest()
    if requested is not None and requested != linked_hash:
        raise ValueError("wrong requested executable")
    linked = beside("linked")
    if isinstance(selection, Regions):
        objection = beside("still").objection if still else None
        platform, records = linked.check_regions(file, selection.names, image, objection)
        result.update(Regions=records)
    elif len(selection) == 4:
        _, first, second, split = selection
        platform = linked.check_interval(file, first, second, split, image)
        result.update(FirstSymbol=first, SecondSymbol=second, Split=split)
    else:
        _, symbol = selection
        platform = linked.check(file, symbol, image)
        result.update(Symbol=symbol)
    result.update(Linked=linked_hash, Platform=platform)


def verify(k, replay, result, directory, expected, linked, item, still):
    count = package_count(directory)
    body = directory / "body.bin"
    regular(body, (1 << 20) - 1)
    image = body.read_bytes()
    k.need(0 < len(image) < 1 << 20 and len(image) % 4 == 0, "invalid executable image")
    if still and not isinstance(linked, Regions):
        found = beside("still").objection(image)
        k.need(not found, found)
    actual = hashlib.sha256(image).hexdigest()
    if expected:
        k.need(image == expected.read_bytes(), "wrong requested image")
    if item:
        k.need(item["Image"] == actual, "wrong requested image")
    for i in range(count):
        last = replay.read(directory / f"{i:03}.holproof", final=i == count - 1)
    evidence = sequence_id("evidence", [part.digest for part in replay.files[4:]])
    if item:
        k.need(evidence == item["Evidence"], "wrong requested evidence")
    seq = k.ta("bytes")
    predicate = result["Predicate"]
    k.need(len(last) == 1, "expected a single final theorem")
    (statement,) = k.thaw(last[0][1])
    head, terms = k.strip_app(statement)
    k.need(
        head == k.const(predicate, k.fun(seq, k.BOOL)) and len(terms) == 1,
        "wrong final predicate",
    )
    kind, witness, ty = k.terms.items[terms[0]]
    k.need(kind == "c" and ty == seq, "expected an image constant")
    k.need(
        any(witness in part.defs for part in replay.parts[4:]),
        "the proof must define its image",
    )
    k.need(
        k.byte_list(witness) == image,
        "the submitted image differs from the proved image",
    )
    if linked:
        linked_image(result, linked, image, item.get("Linked"), still)
    result.update(
        Image=actual,
        Evidence=evidence,
        Bytes=len(image),
        Files=len(replay.files),
        Steps=sum(file.steps for file in replay.files),
        Accepted=True,
    )


def kernel():
    path = Path(__file__).resolve().parents[2] / "hol/check.py"
    spec = importlib.util.spec_from_file_location("kernel", path)
    k = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(k)
    return k


class Recipient:
    def __init__(self, still=False):
        self.still = still
        self.prior = ()
        self.selected = None
        self.prior_claim = None

    def check(
        self,
        directory,
        pin=None,
        package=None,
        *,
        expected=None,
        linked=None,
        show=False,
        request=None,
    ):
        k = kernel()
        replay = Replay(k, self.prior)
        try:
            predicate = self.selected["Predicate"] if self.selected else None
            result = profile(k, replay, directory, predicate)
            if pin is not None:
                k.need(
                    pin == result["Claim"],
                    "the target or policy differs from the selected claim",
                )
            if package is not None:
                k.need(pin is not None, "expected a pinned claim")
                if pin != self.prior_claim:
                    replay.prior = ()
                verify(k, replay, result, package, expected, linked, request or {}, self.still)
                self.prior = tuple(replay.files[:-1])
                self.prior_claim = pin
            elif pin is not None:
                self.prior = tuple(replay.files)
                self.selected = result.copy()
            elif show:
                result["Definitions"] = {
                    n: k.show(k.thaw(value)[0])
                    for n, value in replay.parts[-1].defs.items()
                }
            return dict(
                Result=result,
                ReusedFiles=replay.hits,
                ReusedSteps=replay.saved,
                Error="",
            )
        except k.Bad as exc:
            raise ValueError(str(exc)) from exc

    def reply(self, raw):
        try:
            item = parse_request(raw, self.selected is None)
            directory = None if self.selected else Path(item["Profile"])
            pin = self.selected["Claim"] if self.selected else item["Claim"]
            linked = (item["Executable"], item["Symbol"]) if "Linked" in item else None
            return self.check(
                directory, pin, Path(item["Package"]), linked=linked, request=item
            )
        except (OSError, ValueError, RecursionError) as error:
            result = self.selected or dict(
                Format=FORMAT,
                Target="",
                Policy="",
                Predicate="",
                Claim="",
                Files=0,
                Steps=0,
                Accepted=False,
            )
            return dict(
                Result=result,
                ReusedFiles=0,
                ReusedSteps=0,
                Error=str(error) or "invalid request",
            )


def requests(stream):
    limit = 1 << 16
    while line := stream.readline(limit):
        if len(line) == limit and not line.endswith(b"\n"):
            while len(line) == limit and not line.endswith(b"\n"):
                line = stream.readline(limit)
            line = b""
        yield line


def parse_request(raw, batch):
    def fields(pairs):
        result = dict(pairs)
        if len(result) != len(pairs):
            raise ValueError("duplicate request field")
        return result

    item = json.loads(raw.decode("utf-8"), object_pairs_hook=fields)
    required = {"Package", "Image", "Evidence"}
    hashes = {"Image", "Evidence"}
    if batch:
        required.update(("Profile", "Claim"))
        hashes.add("Claim")
    if not isinstance(item, dict):
        raise ValueError("expected a request object")
    if "Linked" in item:
        required.update(("Executable", "Symbol", "Linked"))
        hashes.add("Linked")
    if item.keys() != required or any(
        not isinstance(v, str) or not v for v in item.values()
    ):
        raise ValueError("invalid request fields")
    if not all(re.fullmatch("[a-f0-9]{64}", item[k]) for k in hashes):
        raise ValueError("invalid digest")
    return item


def main():
    parser = argparse.ArgumentParser(allow_abbrev=False)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--identify", type=Path)
    mode.add_argument("--verify", type=Path)
    mode.add_argument("--request", type=Path)
    mode.add_argument("--serve", type=Path)
    mode.add_argument("--batch", action="store_true")
    parser.add_argument("--profile", nargs=2, metavar=("CLAIM", "PIN"))
    parser.add_argument("pin", nargs="?")
    parser.add_argument("package", nargs="?", type=Path)
    image = parser.add_mutually_exclusive_group()
    image.add_argument("--image", type=Path)
    image.add_argument("--linked", nargs=2, metavar=("EXECUTABLE", "SYMBOL"))
    image.add_argument(
        "--interval", action="append", nargs=4,
        metavar=("PROGRAM", "FIRST", "SECOND", "SPLIT"),
    )
    image.add_argument(
        "--regions", action="append", nargs=2, metavar=("PROGRAM", "NAME1,NAME2,...")
    )
    parser.add_argument("--show", action="store_true")
    parser.add_argument("--still", action="store_true", help="refuse code that moves the stack pointer or names x18")
    args = parser.parse_args()
    if args.regions:
        if not args.verify or len(args.regions) != 1:
            parser.error("--regions belongs to one --verify request")
        path, selection = args.regions[0]
        args.linked = Regions(path, selection.split(","))
    if args.interval:
        if not args.verify or len(args.interval) != 1:
            parser.error("--interval belongs to one --verify request")
        try:
            args.linked = interval_selection(args.interval[0])
        except ValueError as e:
            parser.error(str(e))
    if args.still and (args.identify or args.request):
        parser.error("--still belongs to --verify, --serve and --batch")
    if args.profile and not args.request:
        parser.error("--profile requires --request")
    if args.verify and (not args.pin or not args.package or args.show):
        parser.error(
            "expected --verify CLAIM ID PACKAGE [--image FILE | --linked EXECUTABLE SYMBOL | --interval PROGRAM FIRST SECOND SPLIT | --regions PROGRAM NAME1,NAME2,...]"
        )
    if args.identify and (args.pin or args.package or args.image or args.linked):
        parser.error("expected --identify CLAIM [--show]")
    if args.request:
        if args.pin or args.package or args.image or args.show:
            parser.error(
                "expected --request PACKAGE [--profile CLAIM ID] [--linked EXECUTABLE SYMBOL]"
            )
        try:
            print(
                json.dumps(
                    request(args.request, args.linked, args.profile), sort_keys=True
                )
            )
        except (OSError, ValueError) as e:
            sys.exit(str(e))
        return 0
    if args.serve or args.batch:
        if (
            args.package
            or args.image
            or args.linked
            or args.show
            or bool(args.pin) != bool(args.serve)
        ):
            parser.error("expected --serve CLAIM ID or --batch")

    def send(obj):
        print(json.dumps(obj, sort_keys=True), flush=True)

    def check():
        session = Recipient(args.still)
        try:
            if not args.batch:
                initial = session.check(
                    args.identify or args.verify or args.serve,
                    args.pin,
                    args.package,
                    expected=args.image,
                    linked=args.linked,
                    show=args.show,
                )
                send(initial["Result"])
            if args.serve or args.batch:
                for line in requests(sys.stdin.buffer):
                    send(session.reply(line))
                    gc.collect()
            complete.append(True)
        except (OSError, ValueError, RecursionError) as e:
            print(f"rejected: {e}", file=sys.stderr)

    complete = []
    sys.setrecursionlimit(1_000_000)
    threading.stack_size(512 << 20)
    worker = threading.Thread(target=check)
    worker.start()
    worker.join()
    return 0 if complete else 1


if __name__ == "__main__":
    sys.exit(main())
