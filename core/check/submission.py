import argparse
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


def request(directory):
    def sha(path):
        info = path.lstat()
        if not stat.S_ISREG(info.st_mode) or not 0 < info.st_size <= 1 << 30:
            raise ValueError(f"invalid file {path}")
        with path.open("rb") as stream:
            return hashlib.file_digest(stream, "sha256").hexdigest()

    count = package_count(directory)
    sums = [sha(directory / f"{i:03}.holproof") for i in range(count)]
    return dict(
        Package=str(directory.absolute()),
        Image=sha(directory / "body.bin"),
        Evidence=sequence_id("evidence", sums),
    )


def examine(k, args):
    profile = args.identify or args.verify
    parts = []
    hashes = []
    steps = 0

    def regular(path, limit):
        info = path.lstat()
        k.need(
            stat.S_ISREG(info.st_mode) and 0 < info.st_size <= limit,
            f"invalid file {path}",
        )

    def replay(path):
        nonlocal steps
        regular(path, 1 << 30)
        k.enter(parts)
        k.Stream.cur = k.Delta()
        proved, info = [], {}
        count, _ = k.read(path, proved, set(), info)
        k.need(info["closed"], f"incomplete proof {path}")
        k.Stream.cur.named.update(info["fresh"])
        k.clear_terms()
        k.check_logic()
        steps += count
        hashes.append(info["digest"])
        parts.append(k.Stream.cur)
        k.Stream.cur = None
        return proved

    for name in ("base", "arm", "machine", "policy"):
        k.need(
            not replay(profile / (name + ".holproof")),
            "unexpected theorem export in claim",
        )
    seq = k.ta("bytes")
    name = profile / "predicate"
    regular(name, 256)
    raw = name.read_bytes()
    k.need(
        re.fullmatch(rb"[A-Za-z_][A-Za-z_0-9]{0,254}\n", raw), "invalid predicate name"
    )
    predicate = raw[:-1].decode("ascii")
    k.need(
        predicate in parts[3].defs and k.consts[predicate] == k.fun(seq, k.BOOL),
        "expected a local predicate on byte strings",
    )
    target = sequence_id("target", hashes[:3])
    pin = sequence_id("claim", [target, hashes[3], predicate])
    result = dict(
        Format=FORMAT,
        Target=target,
        Policy=hashes[3],
        Predicate=predicate,
        Claim=pin,
        Accepted=False,
    )
    if args.identify:
        if args.show:
            result["Definitions"] = {
                n: k.show(k.thaw(value)[0]) for n, value in parts[-1].defs.items()
            }
    else:
        k.need(args.pin == pin, "the target or policy differs from the selected claim")
        directory = args.package
        count = package_count(directory)
        body = directory / "body.bin"
        regular(body, (1 << 20) - 1)
        image = body.read_bytes()
        k.need(
            0 < len(image) < 1 << 20 and len(image) % 4 == 0, "invalid executable image"
        )
        if args.image:
            k.need(image == args.image.read_bytes(), "wrong requested image")
        for i in range(count):
            last = replay(directory / f"{i:03}.holproof")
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
            any(witness in part.defs for part in parts[4:]),
            "the proof must define its image",
        )
        k.need(
            k.byte_list(witness) == image,
            "the submitted image differs from the proved image",
        )
        if args.linked:
            path, symbol = args.linked
            file = Path(path).read_bytes()
            spec = importlib.util.spec_from_file_location(
                "linked", Path(__file__).resolve().with_name("linked.py")
            )
            linked = importlib.util.module_from_spec(spec)
            spec.loader.exec_module(linked)
            result.update(
                Linked=hashlib.sha256(file).hexdigest(),
                Symbol=symbol,
                Platform=linked.check(file, symbol, image),
            )
        result.update(
            Image=hashlib.sha256(image).hexdigest(),
            Evidence=sequence_id("evidence", hashes[4:]),
            Bytes=len(image),
            Accepted=True,
        )
    result.update(Files=len(parts), Steps=steps)
    return result


def main():
    parser = argparse.ArgumentParser(allow_abbrev=False)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--identify", type=Path)
    mode.add_argument("--verify", type=Path)
    mode.add_argument("--request", type=Path)
    parser.add_argument("pin", nargs="?")
    parser.add_argument("package", nargs="?", type=Path)
    image = parser.add_mutually_exclusive_group()
    image.add_argument("--image", type=Path)
    image.add_argument("--linked", nargs=2, metavar=("EXECUTABLE", "SYMBOL"))
    parser.add_argument("--show", action="store_true")
    args = parser.parse_args()
    if args.verify and (not args.pin or not args.package or args.show):
        parser.error(
            "expected --verify CLAIM ID PACKAGE [--image FILE | --linked EXECUTABLE SYMBOL]"
        )
    if args.identify and (args.pin or args.package or args.image or args.linked):
        parser.error("expected --identify CLAIM [--show]")
    if args.request:
        if args.pin or args.package or args.image or args.linked or args.show:
            parser.error("expected --request PACKAGE")
        try:
            print(json.dumps(request(args.request), sort_keys=True))
        except (OSError, ValueError) as e:
            sys.exit(str(e))
        return 0
    path = Path(__file__).resolve().parents[2] / "hol/check.py"
    spec = importlib.util.spec_from_file_location("kernel", path)
    k = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(k)
    output = []

    def check():
        try:
            output.append(examine(k, args))
        except (k.Bad, OSError, ValueError, RecursionError) as e:
            print(f"rejected: {e}", file=sys.stderr)

    sys.setrecursionlimit(1_000_000)
    threading.stack_size(512 << 20)
    worker = threading.Thread(target=check)
    worker.start()
    worker.join()
    if not output:
        return 1
    print(json.dumps(output[0], sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
