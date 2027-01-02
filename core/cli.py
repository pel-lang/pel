import sys

if sys.version_info < (3, 10):
    sys.exit("pel needs Python 3.10 or later")

import argparse
import os
from pathlib import Path
import signal
import subprocess
import tempfile

import application
import switches
from workplace import workplace

ABOUT = """Pel builds ARM64 programs and checks proofs about machine code.

  pel build FILE            build a native executable
  pel run FILE -- ARGS      build and run a program
  pel define FILE [NAME]    show a proposed contract or standalone definition
  pel goals FILE NAME       list open obligations or search a standalone function
  pel sites PATH [NAME]     find possible inlined instructions or loops in an executable
  pel check --types FILE    check types and ownership for a program with fn main()
  pel check FILE            check machine obligations and report open claims
  pel check FILE NAME...    prove functions in the linked executable
  pel compose CALLER.pel    prove a call using a separate implementation
  pel verify BUNDLE FILE... check proofs against your own declarations or source

FILE can be a directory containing main.pel.
Run 'pel COMMAND --help' for options and examples."""

WITHOUT = (
    "skip optimizations using readable, writable, order, range, released or vectors, "
    "which may change the machine code. Use haste to allow longer proof search "
    "with the same code. Separate names with commas"
)


class Told(Exception):
    """Nothing could be checked: the command ends with 2."""


class Refused(Told):
    """It was checked and does not hold, or nobody knows: the command ends with 1."""


def read(path):
    if path.is_dir():
        raise Told(f"{path} is a folder, give a .pel file")
    try:
        return path.read_bytes()
    except FileNotFoundError:
        raise Told(f"there is no file {path}") from None


class Late(KeyboardInterrupt):
    pass


def ended(sent, frame):
    raise Late if sent == signal.SIGALRM else KeyboardInterrupt


def call_option(p):
    p.add_argument("--keep-call", type=application.canonical_name, action="append", default=[], metavar="NAME",
                   help="keep a direct call to a public name, module.name or module.name[types], repeat for more functions")


class Expectation(argparse.Action):
    def __call__(self, parser, args, values, option_string=None):
        name, path = values
        try:
            name = application.canonical_name(name)
        except argparse.ArgumentTypeError as error:
            parser.error(str(error))
        if not application.function_name(name) or name == "main" or Path(path).suffix != ".peli":
            parser.error("--expect needs a function name and a .peli declaration")
        if name in args.expect:
            parser.error(f"choose one declaration for '{name}'")
        args.expect = {**args.expect, name: Path(path)}


class SiteList(argparse.Action):
    def __call__(self, parser, args, value, option_string=None):
        if args.site_list is not None:
            parser.error("use a single --site-list file")
        args.site_list = value


def command_parser(argv=()):
    top = argparse.ArgumentParser(prog="pel", description=ABOUT, formatter_class=argparse.RawDescriptionHelpFormatter, usage=argparse.SUPPRESS, add_help=False)
    top.add_argument("-h", "--help", action="help", help=argparse.SUPPRESS)
    commands = top.add_subparsers(dest="command", metavar="", title=argparse.SUPPRESS, help=argparse.SUPPRESS)

    def command(name, work, about, example):
        intro = ("Relative paths start in your current directory.\n"
                 "The examples below assume you are in the Pel root.")
        if any("--watch" in line for line in example):
            intro += "\nPress Ctrl-C to stop each watcher."
        if any(" -o " in line or " --out " in line for line in example):
            intro += "\nChoose new output paths outside the installation."
        made = commands.add_parser(name, prog="pel " + name, description=about,
                                   epilog=intro + "\n\n" + "\n".join("  " + e for e in example),
                                   formatter_class=argparse.RawDescriptionHelpFormatter)
        if name == "check":
            made.add_argument("--from-proofs", nargs="+", type=Path, metavar="DIR", help="reuse one component proof directory per linked call in order with --chain")
            made.add_argument("--guide", type=Path, metavar="FILE.pel", help="supply loop invariants and control flow to the prover for --site or --site-list")
        if name in ("check", "verify"):
            made.add_argument("--from-entry", action="store_true",
                              help="prove the caller's frame setup and inputs for a linked decision or a chain of calls")
            ranges = made.add_mutually_exclusive_group()
            ranges.add_argument("--chain", nargs="+", metavar="NAME",
                                help="supply CALLER and one or two linked helpers. With Pel source and --contract, name the source functions instead. One linked call needs --from-entry")
            ranges.add_argument("--symbol", type=application.canonical_name, metavar="NAME",
                                help="check a table-based byte classifier from entry to return. Use its source name with a Pel program or its linked name with a .peli declaration")
            ranges.add_argument("--site", action="append", type=Path, metavar="FILE.json", help="check an instruction range and register mapping in --program, repeat for more ranges against the same declaration")
            ranges.add_argument("--site-list", action=SiteList, type=Path, metavar="FILE.json", help="check a JSON array of sites in order against the same declaration and --program")
            made.add_argument("--infer-stack", action="store_true", help="with --execution, compute a missing stack bound from your local source and keep a declared bound")
            made.add_argument("--stack-bytes", type=int, metavar="N", help="with --infer-stack, require exactly N stack bytes for each selected function")
        if name in ("build", "run", "check"):
            call_option(made)
            made.add_argument("--link", nargs=2, type=Path, action="append", default=[], metavar=("FILE.peli", "FILE.o"),
                              help="use the specified component for a module imported by fn main()")
            made.add_argument("--host", type=Path, action="append", default=[], metavar="FILE.c",
                              help="compile a C adapter for extern functions in a program with fn main()")
            made.add_argument("--without-search", action="store_true",
                              help="skip optional code search when compiling a program with fn main(), keeping range analysis")
        made.set_defaults(work=work)
        return made

    return top, command


def program_options(command):
    p = command("build", standalone, "Build a program without requiring a proof.", ["pel build examples/cat -o cat", "pel build examples/packet -o packet --objects parts"])
    p.add_argument("file", type=Path)
    p.add_argument("function", type=application.canonical_name, nargs="?")
    p.add_argument("-o", "--out", type=Path, help="the name of the executable")
    p.add_argument("--fixed-start", action="store_true", help="use the Linux stack argument decoder and up to three fixed byte rooms with --process")
    p.add_argument("--watch", action="store_true", help="rebuild after each edit, keeping the last successful executable")
    p.add_argument("--prove", action="store_true", help="during --watch check labeled pure helpers, or the definitions selected with --isolate")
    p.add_argument("--json", action="store_true", help="emit build and proof events with --watch --prove")
    p.add_argument("--locate-all", action="append_const", dest="locate", default=[], const="*", help="label eligible retained helpers and their forward calls")
    p.add_argument("--locate", action="append", default=[], metavar="NAME[+]", help="label a retained helper with its internal calling convention, adding + to include its callees")
    p.add_argument("--isolate", action="append", default=[], metavar="NAME", help="keep a callee under its own name in an executable or inside a library function, repeat for each helper")
    p.add_argument("--objects", type=Path, metavar="DIR", help="save program, platform and component objects in a new directory")
    p.add_argument("--obligations", type=Path, metavar="FILE", help="write open obligations as JSON, using new paths for FILE and the executable")
    p.add_argument("--contract", type=Path, metavar="FILE.peli", help="with --library, compile an impl body under this declaration")
    p.add_argument("--assume-inputs", action="store_true", help="with --contract, require the caller to establish the entry conditions")
    p.add_argument("--fastest", type=Path, metavar="INPUTS.json", help="with --library: measure several codes on these inputs and write the fastest one that has a proof")
    p.add_argument("--variant", type=Path, action="append", default=[], metavar="FILE", help="with --fastest: another file with a function of this name that keeps the same contract")
    p.add_argument("--library", action="store_true", help="build an object and C header for one function, including a private one if named")
    p.add_argument("--infer-stack", action="store_true", help="with --library, infer a missing stack bound and write a standalone .stack.pel file beside the new object")
    target = p.add_mutually_exclusive_group()
    target.add_argument("--system", choices=("linux", "macos"), default=application.SYSTEM)
    target.add_argument("--static-linux", type=Path, metavar="MODEL.pel", help="build a fixed-buffer Linux executable from main and write its event model")
    p.add_argument("--room", action="append", default=[], metavar="NAME=BYTES", help="the size of a buffer that the program gets, 16 MiB or what its conditions ask for if not given")
    p.add_argument("--checks", action="store_const", const="checked", help="stop at a wrong index, an overflow or a broken condition and name the line")
    p.add_argument("--checks-needed", dest="checks", action="store_const", const="needed", help="the same, without the tests that the compiler's search shows to hold")

    p.add_argument("--facts", action="store_true", help="show what made the code faster and with which facts, or why a loop goes one by one")
    p.add_argument("--without", default="", metavar="FACT", help=WITHOUT)

    p = command("run", standalone, "Build a program and run it with optional arguments after --.", ["pel run examples/cat -- README.md"])
    p.add_argument("file", type=Path)
    p.add_argument("function", type=application.canonical_name, nargs="?")
    p.add_argument("--room", action="append", default=[], metavar="NAME=BYTES")
    p.add_argument("--checks", action="store_const", const="checked", help="stop at a wrong index, an overflow or a broken condition and name the line")
    p.add_argument("--checks-needed", dest="checks", action="store_const", const="needed", help="the same, without the tests that the compiler's search shows to hold")
    p.set_defaults(args=[])


def standalone(args):
    import pel

    return pel.execute(args)


def program(args, check_component=None):
    if getattr(args, "fixed_start", False) and (
        args.system != "linux" or args.library or args.contract or args.checks or args.watch
        or args.isolate or args.obligations or args.objects or args.file.is_dir()
    ):
        raise Told("--fixed-start needs a standalone --system linux build of a command with &[u8]")
    if args.file.is_dir() and (args.file / "main.pel").is_file():
        args.file = args.file / "main.pel"
        if application.checked_symbols(args):
            return check_component(args)
    if args.command == "build" and args.static_linux is not None:
        return application.static_linux(args, read(args.file))
    if args.command == "check" and args.component is not None:
        return check_component(args)
    if args.command == "build":
        if args.infer_stack and args.isolate:
            raise Told("--infer-stack does not yet support --isolate")
        if args.infer_stack and (not args.library or args.checks or args.watch or args.contract or args.fastest):
            raise Told("--infer-stack needs an ordinary --library build without runtime checks")
        if args.prove and not args.watch:
            raise Told("--prove needs --watch")
        if args.prove and not (args.isolate or args.locate):
            args.locate.append("*")
        if args.prove and args.without:
            raise Told("--prove needs the ordinary compiler settings")
        if args.json and (not args.prove or args.facts):
            raise Told("--json on builds needs --watch --prove without --facts")
        if any(name.startswith("@") for name in args.isolate):
            raise Told("--isolate expects function names")
        if "*" in args.locate and (args.isolate or args.locate != ["*"]):
            raise Told("--locate-all selects all eligible retained functions and cannot be combined with other selections")
        if args.library and args.locate:
            raise Told("--locate needs an ordinary executable build without --library")
        args.isolate.extend("@" + name for name in args.locate)
        del args.locate
    if args.command == "build" and args.isolate:
        if args.library and (args.watch or args.without):
            raise Told("--isolate with --library needs a single build without --watch or --without")
        if args.checks or args.contract or args.fastest:
            raise Told("--isolate or --locate needs an ordinary executable or library build without runtime checks")
        if args.file.suffix != ".pel" or application.main_source(read(args.file)):
            raise Told("--isolate or --locate needs a Pel program with a public entry taking arguments")
    if args.command == "build" and args.watch:
        if args.file.suffix != ".pel":
            raise Told("build --watch needs a .pel program or a directory with main.pel")
        if application.main_source(read(args.file)):
            return application.watch_build(args)
        if args.without_search or args.keep_call:
            flag = "--keep-call" if args.keep_call else "--without-search"
            raise Told(f"{flag} needs a program with fn main()")
        return args.work(args)
    if args.file.suffix == ".pel" and not (args.command == "build" and args.contract):
        if args.command == "check" and args.types and args.watch:
            return application.watch(args)
        source = read(args.file)
        if application.main_source(source):
            if args.command == "build" and args.fixed_start:
                raise Told("--fixed-start needs a public entry function taking &[u8]")
            if args.command == "build" and args.infer_stack:
                raise Told("--infer-stack needs a Pel function with a result type")
            if application.checked_symbols(args):
                return check_component(args)
            return application.application(args, source)
    if args.without_search or args.keep_call:
        flag = "--keep-call" if args.keep_call else "--without-search"
        raise Told(f"{flag} needs a program with fn main()")
    if args.link or any(getattr(args, key, None) for key in ("types", "host", "objects")):
        raise Told("--link, --host, --objects and --types require a program with fn main()")
    return args.work(args)


def main():
    given, rest = sys.argv[1:], []
    if given[:1] == ["run"] and "--" in given:
        at = given.index("--")
        given, rest = given[:at], given[at + 1 :]
    if not given:
        print(ABOUT)
        return 0
    if given == ["--version"]:
        print(switches.version(switches.ROOT / "target/release"))
        return 0
    if given[0] in ("build", "run"):
        top, command = command_parser()
        program_options(command)
    else:
        import pel
        top = pel.parser(given)
    args = top.parse_args(given)
    if args.command == "run":
        args.args = rest
    with workplace() as folder:
        tempfile.tempdir = str(folder)
        if args.command in ("build", "run"):
            return program(args)
        return pel.execute(args)


def command_line():
    signal.signal(signal.SIGTERM, ended)
    if signal.getsignal(signal.SIGHUP) != signal.SIG_IGN:
        signal.signal(signal.SIGHUP, ended)
    try:
        try:
            code = main()
        finally:
            sys.stdout.flush()
        sys.exit(code)
    except Refused as e:
        sys.exit(f"pel: {e}")
    except (Told, switches.Unknown, application.Usage) as e:
        print(f"pel: {e}", file=sys.stderr)
        sys.exit(2)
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
        print(f"pel: {e}", file=sys.stderr)
        sys.exit(2)
    except KeyboardInterrupt:
        sys.exit(130)
