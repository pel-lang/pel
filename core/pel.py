import sys

if sys.version_info < (3, 10):
    sys.exit("pel needs Python 3.10 or later")

import argparse
import contextlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
import program
import switches
import unneeded as needless
from contract import functions
from verify import ROOT, SYSTEM, Rejected, Session, declare, digest, imports, shared_cache, used_files

BIN = ROOT / "target/release"
TOOLS = ("pel-core", "pel-prover", "pel-receive")
ABOUT = """Pel compiles programs to ARM64 machine code and proves what the code does.

  pel build FILE            make the program
  pel run FILE              build it and start it
  pel check FILE            prove its functions
  pel verify BUNDLE FILE    check a proof that somebody else made

'pel COMMAND --help' shows the options and an example.
To call Pel functions from another language: pel build --library FILE"""


class Told(Exception):
    pass


def version():
    command = ["git", "-C", ROOT, "rev-parse", "--short", "HEAD"]
    try:
        found = subprocess.run(command, capture_output=True, text=True).stdout.strip()
    except OSError:
        found = ""
    built = "" if all((BIN / name).exists() for name in TOOLS) else ", its tools are not built yet"
    return f"pel, development version{found and ', commit ' + found}{built}"


def ready():
    switches.check(BIN)
    missing = [name for name in TOOLS if not (BIN / name).exists()]
    if missing:
        raise Told(f"the tools are not built, run: sh {ROOT / 'core/build.sh'}")


def read(path):
    if path.is_dir():
        raise Told(f"{path} is a folder, give a .pel file")
    try:
        return path.read_bytes()
    except FileNotFoundError:
        raise Told(f"there is no file {path}") from None


def text_of(path):
    return read(path).decode("utf-8", "replace")


def told_by(path):
    return functions(text_of(path), *(file.read_text() for file in used_files(path)))


def public(path):
    return told_by(path) if "\npub fn " in "\n" + text_of(path) else {}


def programs(path):
    able, reason = [], None
    for name, contract in public(path).items():
        if contract.acts and contract.result == "usize":
            try:
                program.parameters(text_of(path), name)
                able.append(name)
            except ValueError as e:
                reason = f"{name}: {e}"
    if able:
        return able
    raise Told(reason or f"{path} has no program, that is a 'pub fn' with '-> usize with io'. For other languages: pel build --library {path}")


def one(path, name, names, kind):
    if name:
        if name not in told_by(path):
            raise Told(f"{path} has no 'pub fn {name}'")
        return name
    if len(names) == 1:
        return names[0]
    if "main" in names:
        return "main"
    if not names:
        raise Told(f"{path} has no {kind}")
    raise Told(f"choose one: pel {{command}} {path} {' | '.join(names)}")


def shorten(error, everything):
    return (error.whole if everything else str(error)).rstrip()


def holder(path, text, name):
    found = re.match(r"line (\d+): ", text)
    if not found:
        return ""
    above = "\n".join(text_of(path).split("\n")[: int(found[1])])
    inside = re.findall(r"^(pub )?(inline )?(?:(spec )?fn|lemma) (\w+)", above, re.M)
    public, inline, spec, own = inside[-1] if inside else ("", "", "", name)
    private = own in functions(text_of(path), private=True)
    if own == name or public or inline or spec or not private:
        return ""
    return f"\nthis line is in '{own}', to work on it alone: pel check {path} {own}"


def indent(text):
    return "\n".join("  " + line for line in text.split("\n"))


def size(n):
    return f"{n} bytes" if n < 10000 else f"{n / 1000:.0f} kB"


def unneeded(args):
    if args.function or args.out or args.contract or args.python or args.lemmas:
        raise Told("--unneeded looks at the whole file, it goes with --seconds, --jobs and --json only")
    text = text_of(args.file)
    claims = list(needless.Source(text).claims())
    if not args.json:
        for item, held in claims:
            print(f"kept as the claim: {item.name}, {', '.join(f'{n} {word}' for word, n in held.items() if n)}")
        if not claims:
            print("nothing to keep as the claim: no public function and none that nobody calls has a contract")
        sys.stdout.flush()
    made, failed, done = needless.search(text, imports(args.file), BIN, ROOT / "prover/theories", args.seconds, args.jobs)
    source = made.source
    print(switches.line(BIN, "allowed" if shared_cache() else "off"), file=sys.stderr)
    if failed:
        why = made.why.get(failed)
        reason = f"'{failed}' is not proved. First: pel check {args.file}" if why else f"no proof within {args.seconds} s, give it more with --seconds"
        raise Told(reason)
    gone = {p.key for p in made.gone}
    alone = [] if done else [p for p in made.alone if p.key not in gone]
    idle = source.idle()
    if args.json:

        def rows(pieces):
            return [{"line": source.line(p.start), "kind": p.kind, "function": p.item.name, "text": source.told(p)} for p in pieces]

        kept = [{"line": source.line(i.start), "function": i.name, **held} for i, held in claims]
        answer = {"claims": kept, "pieces": len(source.pieces), "tried": len(made.tried), "finished": done}
        print(json.dumps(answer | {"unneeded": rows(made.gone), "alone": rows(alone), "unused_lemmas": idle}, indent=2))
        return 0

    def show(pieces):
        for p in sorted(pieces, key=lambda p: p.start):
            words = source.told(p)
            words = words if p.kind in ("assert", "snapshot", "induction", "lemma") else f"{p.kind} {words}"
            print(f"  line {source.line(p.start)}, {p.item.name}: {words if len(words) < 100 else words[:97] + '...'}")

    print(f"{args.file}: {len(source.pieces)} pieces of help, {len(made.tried)} tried")
    if made.gone:
        print(f"{len(made.gone)} are not needed. Without all of them together, the claims of the file are proved as before, for the same machine code:")
        show(made.gone)
    if not done:
        if alone:
            print(f"{len(alone)} more may not be needed. Each one alone can go, not shown together:")
            show(alone)
        print(f"stopped after {args.seconds} s, --seconds gives it more")
    elif not made.gone:
        print("all of them are needed")
    if idle:
        print(f"no function uses these lemmas: {', '.join(idle)}")
    print("the file is not changed")
    return 0


VALID = "A slice is valid if the caller gives a pointer and the number of elements behind it that may be read, for &mut also written. It has less than 2^63 bytes."


def discovered(rows):
    for line, name, text in rows:
        print(f"  line {line}, {name}: found invariant {text}", flush=True)


def check(args):
    ready()
    if args.find is not None:
        if args.find < 0:
            raise Told("--find takes a number from 0 on")
        os.environ["PEL_FIND"] = str(args.find)
    if args.unneeded:
        return unneeded(args)
    if args.watch and (args.out or args.json):
        raise Told("--watch goes on until Ctrl-C, use --out and --json without it")
    checker = ROOT / "hol/check.py" if args.python else None
    if args.watch:
        with contextlib.suppress(KeyboardInterrupt), Session(BIN, ROOT / "prover/theories", checker) as session:
            watch(args, session)
        return 0
    asked = wanted(args)
    with Session(BIN, ROOT / "prover/theories", checker) as session:
        failed = proofs(args, session, *asked)
    if args.out and not failed and not args.json:
        print(f"wrote {args.out}, check it with: pel verify {args.out} {args.contract or args.file}")
    return 1 if failed else 0


def contents(args):
    files = [args.file, *([args.contract] if args.contract else [])]
    try:
        return [Path(f).read_bytes() for f in [*files, *used_files(args.file, SYSTEM)]]
    except (OSError, UnicodeDecodeError):
        return None


def watch(args, session):
    seen = before = None
    if contents(args) is None:
        wanted(args)
    while True:
        now = contents(args)
        if now is None or now == seen or now != before:
            before = now
            time.sleep(0.05)
            continue
        if seen is not None:
            print(f"\n{time.strftime('%H:%M:%S')} changed", flush=True)
        seen = now
        try:
            proofs(args, session, *wanted(args))
        except Told as e:
            print(e, flush=True)
        except Rejected as e:
            print(shorten(e, args.verbose), flush=True)
        print("waiting for a change, Ctrl-C ends", file=sys.stderr, flush=True)


def wanted(args):
    source = read(args.file)
    known = functions(text_of(args.file), private=True)
    used = imports(args.file)
    alone = [None] if len(known) < 2 and not used else list(known)
    names = args.function or list(public(args.file)) or alone
    if not names:
        raise Told(f"{args.file} has no function that can be proved alone")
    for name in args.function:
        if name not in known:
            raise Told(f"{args.file} has no function '{name}'")
        if not known[name].public and (args.out or args.contract):
            raise Told(f"'{name}' is private, so no claim can name it: write 'pub fn' to hand its proof on")
    if args.out and len(names) != 1:
        raise Told(f"--out takes one function, choose: {', '.join(names)}")
    if args.contract and len(names) != 1:
        raise Told(f"--contract takes one function, choose: {', '.join(names)}")
    contract = declare([], read(args.contract)) if args.contract else None
    return source, known, used, names, contract


def proofs(args, session, source, known, used, names, contract):
    reports, failed = [], 0
    contracts = told_by(args.file)
    session.weakened, session.chosen, session.stored = [], False, [0, 0]
    watched = sys.stderr.isatty() and not args.json

    def show(text=""):
        if watched:
            print(f"\r\x1b[K{text}", end="", file=sys.stderr, flush=True)

    session.heard = lambda seconds: show(f"the prover has a proof ({seconds:.1f} s), the checker reads it ...")
    extra, idle = session.lemmas(source, used)
    for name in names:
        label = name or next(iter(contracts), args.file.stem)
        show(f"{label} ...")
        try:
            chosen = session.choose(source, name, used) if name else source
            receipt = session.check(chosen, None, args.out, interface=contract, compact=bool(contract))
            show()
        except Rejected as e:
            show()
            failed += 1
            reports.append({"function": label, "proved": False, "reason": str(e)})
            if not args.json:
                print(f"{label}: not proved", flush=True)
                text = shorten(e, args.verbose)
                print(indent(text if e.internal else text + holder(args.file, text, name)), flush=True)
            continue
        rows = session.found if args.found else []
        more = {"found": [dict(zip(("line", "function", "invariant"), row)) for row in rows]} if args.found else {}
        if name and not known[name].public:
            reports.append({"function": name, "proved": True, "private": True} | more)
            if not args.json:
                print(f"{name}: proved ({receipt['TotalMs'] / 1000:.1f} s)", flush=True)
                discovered(rows)
            continue
        reports.append({"function": label, "proved": True, "receipt": receipt} | more)
        if not args.json:
            seconds = receipt["TotalMs"] / 1000
            print(f"{label}: proved, {size(receipt['Bytes'])} of machine code ({seconds:.1f} s)", flush=True)
            discovered(rows)
            if args.python:
                print("  both checkers accepted the proof, the one in Go and the one in Python", flush=True)
            if label in contracts:
                print(indent(contracts[label].told(args.verbose)), flush=True)
    if not args.json and any("private" in r for r in reports):
        print("A private function keeps its contract, but no claim names it: write 'pub fn' to hand its proof on.")
    if not args.json and any("receipt" in r and contracts[r["function"]].slices for r in reports if r["function"] in contracts):
        print(VALID)
    if idle and args.lemmas:
        try:
            session.check(extra)
            print(f"lemmas: proved ({', '.join(idle)})", file=sys.stderr)
        except Rejected as e:
            failed += 1
            print(f"lemmas: not proved\n{indent(shorten(e, args.verbose))}", file=sys.stderr)
    elif idle:
        print(f"note: no function uses these lemmas, so they are not proved: {', '.join(idle)}. Use --lemmas", file=sys.stderr)
    for note in session.weakened:
        print(f"note: {note}; this is a gap in the prover", file=sys.stderr)
    if session.chosen:
        print("note: the claim holds only for starts with ghosts that meet 'requires'", file=sys.stderr)
    print(session.line(), file=sys.stderr)
    if args.json:
        print(json.dumps(reports, indent=2))
    return failed


def rooms(pairs):
    made = {}
    for pair in pairs:
        name, _, number = pair.partition("=")
        if not number.isdecimal():
            raise Told("write a room as NAME=BYTES, such as --room text=1048576")
        made[name] = int(number)
    return made


def build_object(path, name, system, out, checks):
    with tempfile.TemporaryDirectory() as folder:
        folder = Path(folder)
        chosen = path
        if public(path):
            command = [BIN / "pel-core", "select", path, name, folder, *used_files(path, system)]
            subprocess.run(command, check=True, capture_output=True)
            chosen = folder / "chosen.pel"
        mode = f"compile-{checks}" if checks else "compile"
        subprocess.run([BIN / "pel-core", mode, chosen, folder], check=True, capture_output=True)
        with (folder / "body.bin").open("rb") as body:
            command = [BIN / "pel-receive", "--object", system, name]
            out.write_bytes(subprocess.run(command, stdin=body, check=True, capture_output=True).stdout)


def make(args, name, out):
    try:
        found = program.build(args.file, name, args.system, out, rooms(args.room), args.checks, True)
    except program.Unfit as e:
        refused, missing = e.args
        lines = [f"found no sizes for the buffers of {name}", f"  {refused}"]
        if missing:
            lines.append(f"  not given: {', '.join(missing)}, tried 16 MiB to 16 GiB for each")
            lines.append("  give them in bytes, for example: " + " ".join(f"--room {room}=1073741824" for room in missing))
        raise Told("\n".join(lines)) from None
    except ValueError as e:
        raise Told(str(e)) from None
    if found:
        program.told(found)


def picked(args, names, command):
    try:
        return one(args.file, args.function, names, "public function, write 'pub fn'")
    except Told as e:
        raise Told(str(e).replace("{command}", command)) from None


def library(args):
    if args.room:
        raise Told("--room is for programs, a library gets its buffers from the caller")
    contracts = told_by(args.file)
    name = picked(args, list(contracts), "build --library")
    out = args.out or Path(name + ".o")
    head = out.with_suffix(".h")
    if head == out:
        raise Told("the header gets the ending .h, choose another name with --out")
    build_object(args.file, name, args.system, out, args.checks)
    print(f"wrote the object file {out}")
    try:
        head.write_text(contracts[name].header())
        print(f"wrote the C header {head}")
    except KeyError as e:
        print(f"wrote no C header: the type {e.args[0]} has no form in C")
    if args.checks:
        print(f"link it with {ROOT / 'core/checks.c'}")
    return name


def build(args):
    ready()
    if args.library:
        name = library(args)
    else:
        able = programs(args.file)
        name = picked(args, able, "build")
        if name not in able:
            raise Told(f"{name} is not a program: it has no '-> usize with io'")
        out = args.out or Path(args.function or args.file.stem)
        if out.is_dir():
            raise Told(f"{out} is a folder, choose another name with --out")
        if out.exists() and out.samefile(args.file):
            raise Told(f"{out} is the source, choose another name with --out")
        make(args, name, out)
        print(f"wrote the program {out}")
    print(f"this proves nothing, for a proof: pel check {args.file} {name}")
    return 0


def run(args):
    ready()
    able = programs(args.file)
    name = picked(args, able, "run")
    if name not in able:
        raise Told(f"{name} is not a program: it has no '-> usize with io'")
    args.system = SYSTEM
    with tempfile.TemporaryDirectory() as folder:
        out = Path(folder) / name
        make(args, name, out)
        try:
            code = subprocess.run([out, *args.args]).returncode
        except KeyboardInterrupt:
            return 130
    if code < 0:
        print(f"pel: {name} was stopped by signal {-code}", file=sys.stderr)
        return 128 - code
    return code


def placed(path, sha, bundle, image):
    code = read(image or bundle / "body.bin")
    if digest(code) != sha:
        raise Told(f"{image or bundle} changed while it was read")
    whole = read(path)
    found = whole.count(code)
    if found != 1:
        raise Told(f"{path} {'does not contain the proved code' if not found else 'contains the proved code more than once'}")
    return {"path": str(path), "at": whole.index(code)}


def verify(args):
    ready()
    if not (args.bundle / "body.bin").is_file():
        raise Told(f"{args.bundle} is not a bundle, 'pel check FILE FUNCTION --out BUNDLE' makes one")
    text = read(args.file)
    contract = args.file.suffix == ".peli"
    source = None if contract else text
    interface = declare([], text) if contract else None
    image = read(args.image) if args.image else None
    name = None
    with Session(BIN, ROOT / "prover/theories", ROOT / "hol/check.py" if args.python else None) as session:
        if source is not None and public(args.file):
            names = list(public(args.file))
            name = picked(args, names, "verify BUNDLE")
            source = session.choose(source, name, imports(args.file))
        try:
            receipt = session.receive(source, args.bundle, image=image, interface=interface)
        except Rejected as e:
            if not args.json:
                print(f"refused: {args.bundle} does not prove {args.file}")
                print(indent(shorten(e, args.verbose)))
                return 1
            print(json.dumps({"accepted": False, "reason": str(e)}, indent=2))
            return 1
        built = placed(args.program, receipt["Image"], args.bundle, args.image) if args.program else None
    if args.json:
        print(json.dumps({"accepted": True, "receipt": receipt} | ({"program": built} if built else {}), indent=2))
        return 0
    code = args.image or args.bundle / "body.bin"
    print(f"accepted: {code}, {size(receipt['Bytes'])}, SHA-256 {receipt['Image']}")
    if args.python:
        print("  both checkers accepted the proof, the one in Go and the one in Python")
    chosen = told_by(args.file).get(name) if name else next(iter(told_by(args.file).values()), None)
    if chosen:
        print(indent(chosen.told(args.verbose)))
        if chosen.slices:
            print(VALID)
    if built:
        print(f"{args.program} contains exactly this code, once, at byte {built['at']}")
        print("  the rest of the file, with the code that starts the program, is not proved")
    return 0


def parser():
    top = argparse.ArgumentParser(prog="pel", description=ABOUT, formatter_class=argparse.RawDescriptionHelpFormatter, usage=argparse.SUPPRESS, add_help=False)
    top.add_argument("-h", "--help", action="help", help=argparse.SUPPRESS)
    commands = top.add_subparsers(dest="command", metavar="", title=argparse.SUPPRESS, help=argparse.SUPPRESS)

    def command(name, work, about, example):
        made = commands.add_parser(name, prog="pel " + name, description=about, epilog="example:\n" + "\n".join("  " + e for e in example), formatter_class=argparse.RawDescriptionHelpFormatter)
        made.set_defaults(work=work)
        return made

    p = command("build", build, "Make a program: one executable file, named after FILE. This does not prove anything.", ["pel build core/examples/lz4_tool.pel --out lz4"])
    p.add_argument("file", type=Path)
    p.add_argument("function", nargs="?")
    p.add_argument("-o", "--out", type=Path, help="the name of the executable")
    p.add_argument("--library", action="store_true", help="make an object file and a C header from one public function instead, for callers in other languages")
    p.add_argument("--system", choices=("linux", "macos"), default=SYSTEM)
    p.add_argument("--room", action="append", default=[], metavar="NAME=BYTES", help="the size of a buffer that the program gets, 16 MiB or what its conditions ask for if not given")
    p.add_argument("--checks", action="store_const", const="checked", help="stop at a wrong index, an overflow or a broken condition and name the line")
    p.add_argument("--checks-needed", dest="checks", action="store_const", const="needed", help="the same, without the tests that the compiler's search shows to hold")

    p = command("run", run, "Build a program and start it. This does not prove anything.", ["pel run core/examples/notes.pel -- notes.log"])
    p.add_argument("file", type=Path)
    p.add_argument("function", nargs="?")
    p.add_argument("--room", action="append", default=[], metavar="NAME=BYTES")
    p.add_argument("--checks", action="store_const", const="checked", help="stop at a wrong index, an overflow or a broken condition and name the line")
    p.add_argument("--checks-needed", dest="checks", action="store_const", const="needed", help="the same, without the tests that the compiler's search shows to hold")
    p.set_defaults(args=[])

    p = command("check", check, "Compile the public functions of a file and prove that the machine code keeps their contracts.", ["pel check core/examples/find_from.pel"])
    p.add_argument("file", type=Path)
    p.add_argument("function", nargs="*", help="only these functions")
    p.add_argument("--out", type=Path, metavar="BUNDLE", help="write the code and its proof to a new folder, for 'pel verify'")
    p.add_argument("--contract", type=Path, metavar="FILE.peli", help="prove this contract too, so that a recipient needs no source")
    p.add_argument("--python", action="store_true", help="also check the proof with the second checker, written in Python")
    p.add_argument("--lemmas", action="store_true", help="also prove the lemmas that no function uses")
    p.add_argument("--watch", action="store_true", help="stay open and check again each time the file is saved, which is faster than a new start")
    p.add_argument("--unneeded", action="store_true", help="find the help that the proofs do not need: asserts, invariants, lemma calls, clauses of lemmas and of functions that others call")
    p.add_argument("--found", action="store_true", help="show the invariants that the compiler found by itself")
    p.add_argument("--find", type=int, metavar="N", help="look N times as long for invariants, 0 does not look for any")
    p.add_argument("--seconds", type=int, default=60, help="the time for --unneeded, 60 if not given")
    p.add_argument("--jobs", type=int, help="how many proofs --unneeded tries at the same time")
    p.add_argument("--verbose", action="store_true", help="show the step of the proof that failed")
    p.add_argument("--json", action="store_true")

    p = command("verify", verify, "Check a proof that somebody else made. FILE is your own copy of what you expect: a contract (.peli) or the source (.pel).", ["pel check core/examples/copy_bytes.pel --contract core/examples/copy_bytes/interface.peli --out copy", "pel verify copy core/examples/copy_bytes/interface.peli", "pel verify bundle tool.pel --program ./tool"])
    p.add_argument("bundle", type=Path)
    p.add_argument("file", type=Path)
    p.add_argument("function", nargs="?", help="the function, if the source has several")
    p.add_argument("--program", type=Path, metavar="FILE", help="also check that this executable contains the proved code")
    p.add_argument("--image", type=Path, help="check these bytes of machine code instead of the ones in the bundle")
    p.add_argument("--python", action="store_true", help="also check the proof with the second checker, written in Python")
    p.add_argument("--verbose", action="store_true")
    p.add_argument("--json", action="store_true")
    return top


def main():
    given, rest = sys.argv[1:], []
    if given[:1] == ["run"] and "--" in given:
        at = given.index("--")
        given, rest = given[:at], given[at + 1 :]
    if not given:
        print(ABOUT)
        return 0
    if given == ["--version"]:
        print(version())
        return 0
    top = parser()
    args = top.parse_args(given)
    if args.command == "run":
        args.args = rest
    return args.work(args)


if __name__ == "__main__":
    try:
        try:
            code = main()
        finally:
            sys.stdout.flush()
        sys.exit(code)
    except (Told, switches.Unknown) as e:
        sys.exit(f"pel: {e}")
    except Rejected as e:
        sys.exit("pel: " + shorten(e, False))
    except subprocess.CalledProcessError as e:
        if e.stderr is None and e.returncode > 0:
            sys.exit(1)
        text = (e.stderr or b"")
        text = text.decode("utf-8", "replace") if isinstance(text, bytes) else text
        sys.exit("pel: " + (text.strip() or f"{Path(e.cmd[0]).name} stopped with {e.returncode}"))
    except OSError as e:
        try:
            sys.stdout.flush()
        except BrokenPipeError:
            os.dup2(os.open(os.devnull, os.O_WRONLY), 1)
            sys.exit(141)
        sys.exit(f"pel: {e}")
    except KeyboardInterrupt:
        sys.exit(130)
