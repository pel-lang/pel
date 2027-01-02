import contextlib
import io
import itertools
import json
import math
import os
from pathlib import Path
import re
import shlex
import shutil
import signal
import stat
import struct
import subprocess
import sys
import tempfile
import threading
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
import cli
from cli import Late, Refused, Told, command_line, ended, read
from cli import main as main

if __name__ == "__main__":
    command_line()

import application
import component
import fastest
import goals
import lines
import objects
import obligations
import program
import switches
from contract import CHANGES, NUMBERS, STACK, Unsaid, declaration_rows, declarations, functions
from check import linked as locations, still
from verify import DAMAGED, ROOT, SYSTEM, InstalledCompiler, Rejected, Session, compiled, declare, digest, filter_issue, imports, module_names, proved_native, shared_cache, sources, used_files
from activity import Activity
from verify import public as public_names

BIN = ROOT / "target/release"
TOOLS = ("pel-core", "pel-prover", "pel-receive")
BESIDE = "beside.json"
SITE_LIMIT = 32
BREAKS = "a signal or the system can break such code"


def ready():
    switches.check(BIN)
    missing = [name for name in TOOLS if not (BIN / name).exists()]
    if missing:
        raise Told(f"the tools are not built, run: sh {ROOT / 'core/build.sh'}")


def text_of(path):
    return read(path).decode("utf-8", "replace")


def told_by(path):
    return contracts_of(sources(path, read=read))


def public(path):
    return told_by(path) if "\npub fn " in "\n" + text_of(path) else {}


def programs(path, system=SYSTEM):
    return list(program_entries(path, system))


def program_entries(path, system):
    able, reason = {}, None
    for name, contract in public(path).items():
        if contract.acts and contract.result == "usize":
            try:
                _, able[name] = program.entry(text_of(path), name, system)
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


def holder(path, source, text, name, declared):
    found = re.match(r"line (\d+): ", text)
    if not found:
        return ""
    above = "\n".join(source.split("\n")[: int(found[1])])
    inside = re.findall(r"^(pub )?(inline )?(?:(spec )?fn|lemma) (\w+)", above, re.M)
    public, inline, spec, own = inside[-1] if inside else ("", "", "", name)
    private = own in declared.lemmas or any(row["name"] == own and not row["inline"] for row in declared.functions)
    if own == name or public or inline or spec or not private:
        return ""
    return f"\nthis line is in '{own}', to work on it alone: pel check {path} {own}"


def indent(text):
    return "\n".join("  " + line for line in text.split("\n"))


def size(n):
    return f"{n} bytes" if n < 10000 else f"{n / 1000:.0f} kB"


def unneeded(args):
    import unneeded as needless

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
        raise Refused(reason)
    gone = {p.key for p in made.gone}
    alone = {p.key: p for p in made.alone if p.key not in gone}.values()
    alone = sorted(alone, key=lambda p: p.start)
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
    if alone:
        together = "but not together with the others" if done else "not shown together"
        print(f"{len(alone)} more may not be needed. Each one alone can go, {together}:")
        show(alone)
    if not done:
        print(f"stopped after {args.seconds} s, --seconds gives it more")
    elif not made.gone and not alone:
        print("all of them are needed")
    if idle:
        print(f"no function uses these lemmas: {', '.join(idle)}")
    print("the file is not changed")
    return 0


def sort_of(text):
    first = text.split(" ", 1)[0]
    return first if first in ("lemma", "induction") else "invariant"


def discovered(rows):
    for line, name, text in rows:
        kind = "invariant " if sort_of(text) == "invariant" else ""
        print(f"  line {line}, {name}: found {kind}{text}", flush=True)


def show_goals(args):
    if args.file.suffix != ".pel":
        raise Told("goals needs a .pel file and a function name")
    if args.seconds is None:
        args.seconds = 10
    if not math.isfinite(args.seconds) or args.seconds < 0:
        raise Told("--seconds takes a number from 0 on")
    with contextlib.suppress(KeyboardInterrupt) if args.watch else contextlib.nullcontext():
        return goals.run(args, BIN / "pel-core")
    return 0


def inspect_source(args):
    if args.specialize:
        if args.through is not None:
            raise Told("--specialize cannot be combined with --through")
        args.exact_result = True
    if args.through is not None:
        check_helper_name(args.through)
        args.exact_result = True
    directory = args.file.is_dir()
    path = args.file / "main.pel" if directory else args.file
    names = args.function if args.command == "define" else [args.function]
    if path.suffix == ".pel" and path.is_file() and application.main_source(read(path)):
        if len(names) != 1 or names[0] == "main" or not application.function_name(names[0]):
            raise Told(f"choose one function with pel {args.command} PROJECT NAME")
        if args.command == "define" and (
            args.executable or args.example is not None or args.sample is not None or args.suggest_requires or args.equations
        ):
            raise Told("examples, equations, executable models and suggested bounds need a standalone Pel source")
        if args.command == "goals" and args.seconds is not None:
            raise Told("--seconds limits standalone proof searches, project inspection lists open obligations")
        project = args.file
        args.file = path
        with contextlib.suppress(KeyboardInterrupt) if args.watch else contextlib.nullcontext():
            return goals.project(args, project, names[0])
        return 0
    if args.specialize:
        raise Told("--specialize needs a program with fn main()")
    if args.through is not None:
        raise Told("--through needs a program with fn main()")
    if directory:
        raise Told(f"expected a program with fn main() in {path}")
    entry = path.with_name("main.pel")
    if entry != path and entry.is_file() and len(names) == 1:
        with contextlib.suppress(OSError):
            local = names[0] if "." in names[0] else f"{path.stem}.{names[0]}"
            if application.function_name(local) and application.main_source(entry.read_bytes()):
                command = shlex.join(["pel", args.command, str(path.parent), local])
                args.project_hint = (
                    "An unqualified name selects a public function from the whole program.\n"
                    f"For a local function, run {command}"
                )
    if args.exact_result or args.without_search or args.keep_call:
        options = shlex.join((["--exact-result"] if args.exact_result else []) + application.build_options(args))
        message = f"Use {options} with a public function or module.name in a program with fn main()"
        if hasattr(args, "project_hint"):
            message += f"\n{args.project_hint} {options}"
        raise Told(message)
    try:
        return args.work(args)
    except FileNotFoundError as error:
        message = f"there is no file {error.filename}"
        if hasattr(args, "project_hint"):
            message += f"\n{args.project_hint}"
        raise Told(message) from None
    except (Rejected, Unsaid) as error:
        if hasattr(args, "project_hint"):
            raise Rejected(f"{error}\n{args.project_hint}") from None
        raise


def check(args):
    ready()
    if args.object:
        if args.code:
            raise Told("choose --object or --code")
        args.code = args.object
    if args.find is not None:
        if args.find < 0:
            raise Told("--find takes a number from 0 on")
        os.environ["PEL_FIND"] = str(args.find)
    if args.seconds is None:
        args.seconds = 60 if args.unneeded else 3600
    if args.seconds < 0:
        raise Told("--seconds takes a number from 0 on")
    if args.focus and (not args.watch or len(args.function) != 1 or args.unneeded or args.lemmas or args.write_contract or args.code):
        raise Told("--focus needs one name and --watch, without --code, --write-contract, --unneeded or --lemmas")
    if args.unneeded:
        return unneeded(args)
    if args.watch and (args.out or args.json):
        raise Told("--watch goes on until Ctrl-C, use --out and --json without it")
    checker = ROOT / "hol/check.py" if args.python else None
    if args.watch:
        if args.focus:
            print("checking only the selected definition and its dependencies", file=sys.stderr)
        with contextlib.suppress(KeyboardInterrupt), Session(BIN, ROOT / "prover/theories", checker) as session:
            watch(args, session)
        return 0
    asked = wanted(args)
    with limited(args.seconds, args.file) as word, Session(BIN, ROOT / "prover/theories", checker) as session:
        failed = proofs(args, session, word, *asked)
    if args.out and not failed and not args.json:
        contract = args.contract or args.write_contract
        words = ["pel", "verify", str(args.out), str(contract or args.file)]
        if args.object:
            words.extend(("--object", str(args.object)))
        elif not contract and sum(c.public for c in asked[1].values()) > 1:
            words.append(asked[3][0])
        print(f"wrote {args.out}, check it with: {shlex.join(words)}")
        if args.object:
            print("add --program FILE to check the same function in a linked executable")
    return 1 if failed else 0


def check_component(args):
    application.validate_options(args)
    symbols = application.checked_symbols(args)
    names = symbols or (args.component,)
    if args.file.suffix != ".pel" or not all(application.function_name(name) and (symbols or "." not in name) for name in names):
        if symbols:
            raise Told("choose program functions by public name or module.name")
        raise Told("--component needs a program and a module name without the .peli suffix")
    if args.seconds is not None and args.seconds < 0:
        raise Told("--seconds takes a number from 0 on")
    if args.out and (args.out.exists() or args.out.is_symlink()):
        raise Told(f"choose a new directory for the proof: {args.out}")
    if args.watch:
        with contextlib.suppress(KeyboardInterrupt):
            component_results(args, names, bool(symbols))
        return 0
    with limited(3600 if args.seconds is None else args.seconds, args.file):
        return component_results(args, names, bool(symbols))


def call_result(args, report):
    check = args.command == "check"
    result = report["component"] if check else report
    if args.json:
        print(json.dumps(report, indent=2))
    else:
        if check and "declaration" in report:
            print(report["declaration"], end="")
        if result["accepted"]:
            r = result["receipt"]
            total = sum(region["Bytes"] for region in r["Regions"]) if "Regions" in r else r["Bytes"]
            print(f"verified {result['caller']} through {result['helper']} in the executable ({size(total)})")
            print(f"caller at byte {result['entry']}, helper at byte {result['callee']} of the interval")
            print(f"claim {r['Claim']}")
            print(f"program {r['Linked']}")
            if check and args.out:
                print(f"wrote {args.out} with the program, contract, policy and proof")
            print("other entry points, inlined copies and the rest of the program remain open")
        else:
            print(f"call not proved\n{result['reason']}", file=sys.stderr)
    return 0 if result["accepted"] else 1


def coverage_results(args, state, names, directory, expected, progress):
    from author import coverage

    with contextlib.ExitStack() as stack:
        session = None

        def direct(proof, name, text, data, symbol):
            nonlocal session
            if session is None:
                checker = ROOT / "hol/check.py" if args.python else None
                session = stack.enter_context(Session(BIN, ROOT / "prover/theories", checker, group=args.python))
            finish = prepare_component(session, proof, name, text, data, symbol, state.proposal)
            return finish(state.executable, state.program())

        check = coverage.Coverage(BIN, state, args.python, SITE_LIMIT, direct)
        return check.collect(names, directory, expected, progress, args.verbose)


def coverage_check(args):
    linked_options(args, "--coverage", {"coverage", "function", "keep_call", "without_search", "link", "host", "expect"})
    args.function = [*args.function, *(name for name in args.expect if name not in args.function)]
    args.exact_result = True
    names = application.checked_symbols(args)
    if args.file.is_dir():
        args.file = args.file / "main.pel"
    if not names or not all(map(application.function_name, names)):
        raise Told("--coverage needs named functions in a program with fn main()")
    if args.file.suffix != ".pel" or not application.main_source(read(args.file)):
        raise Told("--coverage needs a program with fn main()")
    if args.out and (args.out.exists() or args.out.is_symlink()):
        raise Told(f"choose a new directory for the proof: {args.out}")
    ready()
    try:
        with linked_directory(args) as (word, directory):
            expected = {name: read(path) for name, path in args.expect.items()}
            program = read(args.program) if args.program else None
            with contextlib.closing(application.generations(args)) as builds:
                state = next(builds)
                if isinstance(state, str):
                    raise Rejected(state)
                if program is not None and program != state.executable:
                    raise Rejected("different executable in --program. Use the same source and build options")
                result = coverage_results(args, state, names, directory, expected, word.start_of)
                if not state.current():
                    raise Rejected("inputs changed during the coverage check")
            if any(read(path) != expected[name] for name, path in args.expect.items()):
                raise Rejected("a selected declaration changed during the coverage check")
            if program is not None and read(args.program) != program:
                raise Rejected("program changed during the coverage check")
    except (Rejected, Unsaid) as error:
        result = dict(scope="application-coverage", accepted=False, program_status="open", reason=str(error))
    if args.json:
        print(json.dumps(result, indent=2))
    elif "reason" in result:
        print(result["reason"], file=sys.stderr)
    else:
        for index, row in enumerate(result["functions"]):
            name = row["function"]
            if row["function_status"] == "proved":
                through = f" through {row['helper']}" if "helper" in row else ""
                print(f"{name} checked from entry to return{through} under the {row['contract']} contract")
            else:
                print(f"{name} open, {row['reason']}")
            if part := row.get("observation"):
                for mapping in part["sites"] if "sites" in part else [part["site"]]:
                    for at in mapping.get("offsets", [mapping.get("offset")]):
                        print(f"  {mapping['symbol']} bytes [{at}, {at + mapping['bytes']})")
                    if part["entry_status"] == "proved":
                        print(f"  checked from caller entry given {entry_conditions(mapping['entry'])}")
                    else:
                        print("  assumes entry at the indicated instructions")
            if "path" in row:
                if args.out:
                    print(f"  review {args.out / row['path'] / 'contract.peli'} against expected-{index}.peli")
                else:
                    print(row["declaration"].rstrip())
        if args.out and any("path" in row for row in result["functions"]):
            print("Review each mapping and supply your expected declaration before replay.")
            print(shlex.join(["cd", str(args.out)]))
            for command in result["replay"]:
                print(shlex.join(command))
        print("The program remains open.")
    return 0 if result["accepted"] else 1


def check_call(args, report):
    from author import retained
    import offer

    application.validate_options(args)
    if args.watch or args.requests or len(args.function) != 1 or args.function == ["main"]:
        raise Told("--through needs a single function in a program without --watch or --requests")
    caller, = args.function
    if not application.function_name(caller) or args.file.suffix != ".pel":
        raise Told("--through needs a caller in a program")
    if not application.main_source(read(args.file)):
        raise Told("--through needs a program with fn main()")
    if args.contract and (args.contract.suffix != ".peli" or args.exact_result):
        raise Told("choose either --contract FILE.peli or --exact-result with --through")
    if args.seconds is not None and args.seconds < 0:
        raise Told("--seconds takes a number from 0 on")
    if args.out and (args.out.exists() or args.out.is_symlink()):
        raise Told(f"choose a new directory for the proof: {args.out}")
    args.exact_result = not args.contract
    report.update(symbol=caller, exact_result=args.exact_result)
    with limited(3600 if args.seconds is None else args.seconds, args.file), contextlib.closing(application.generations(args)) as builds:
        state = next(builds)
        if isinstance(state, str):
            raise Rejected(state)
        unit = state.selected(caller)
        report.update({key: unit[key] for key in ("direct_branches", "inlined") if key in unit})
        executable = state.executable
        interval = retained.source_call(state, caller, args.through)
        report.update(function=caller, symbol=unit.get("symbol", caller))
        if args.contract:
            text = read(args.contract)
        else:
            text = interval.propose(state.claim(0, True, caller)[0])
        report["declaration"] = text.decode("ascii")
        destination = offer.publish(args.out) if args.out else tempfile.TemporaryDirectory()
        with destination as directory:
            result = retained.check(BIN, Path(directory), text, interval, executable, args.python, produce=True)
            if not state.current() or (args.contract and read(args.contract) != text):
                raise Rejected("inputs changed while checking the call")
            return result


def verify_call(args):
    from author import retained

    if not args.program or args.file.suffix != ".peli":
        raise Told("--through requires a .peli declaration and --program FILE")
    allowed = {"work", "command", "bundle", "file", "program", "through", "python", "json", "verbose"}
    for name, value in vars(args).items():
        if name not in allowed and (value or name == "stack_bytes" and value is not None):
            raise Told(f"--through cannot be combined with --{name.replace('_', '-')}")
    text = read(args.file)
    executable = read(args.program)
    interval = retained.select(executable, component.declared(text).name, args.through, args.bundle)
    result = retained.check(BIN, args.bundle, text, interval, executable, args.python)
    if read(args.file) != text or read(args.program) != executable:
        raise Rejected("inputs changed while verifying the call")
    return result


def check_helper_name(name):
    if not application.function_name(name):
        raise Told("--through expects a function name or module.function")


def ordered_guide(path, name, executable):
    if path.is_dir():
        path = path / "main.pel"
    if path.suffix != ".pel" or not path.is_file():
        raise Told("give a Pel program directory or its main.pel file")
    if not application.function_name(name):
        raise Told("choose a public function or module.name")
    target = "linux" if executable.startswith(objects.ELF) else "macos"
    with tempfile.TemporaryDirectory() as work:
        out = Path(work) / "proposal"
        subprocess.run([application.compiler(), "ordered-guide", target, path, ROOT / "lib", name, out],
                       check=True, capture_output=True)
        return (read(out / "guide.peli"), read(out / "guide.pel"),
                read(out / "tail.peli"), read(out / "tail.pel"))


def distinct_ranges(found):
    selected = {}
    for i, site in enumerate(found):
        selected.setdefault((site["symbol"], site["offset"], site["bytes"]), i)
    return list(selected.values())


def write_site_list(path, found, program):
    from author.window import group

    selected = distinct_ranges(found)
    if not selected:
        raise Rejected("no matching instruction ranges for --site-list")
    if len(selected) > SITE_LIMIT:
        raise Told(f"more than {SITE_LIMIT} ranges, narrow the search with --within or select sites from --out")
    entries = group(program, (found[i] for i in selected))
    with path.open("x", encoding="ascii") as out:
        out.write(json.dumps(entries, indent=2) + "\n")
    return selected


def site_selection(args):
    if args.site:
        return [read(path) for path in args.site]
    limit = SITE_LIMIT * 4096
    with args.site_list.open("rb") as file:
        data = file.read(limit + 1)
    if len(data) > limit:
        raise Rejected(f"--site-list takes at most {limit} bytes")
    return data


def site_mappings(data):
    from author.window import unique
    try:
        items = json.loads(data.decode("ascii"), object_pairs_hook=unique)
        if (not isinstance(items, list) or not 1 <= len(items) <= SITE_LIMIT or
                any(not isinstance(item, dict) for item in items)):
            raise ValueError
        return [(json.dumps(item) + "\n").encode("ascii") for item in items]
    except (ValueError, RecursionError):
        raise Rejected(f"--site-list needs a JSON array of 1 to {SITE_LIMIT} site objects with distinct fields") from None


def handoff_summary(site):
    row = site["handoff"]
    branch = site["offset"] + site["bytes"]
    target = row["offset"]
    end = target + 4
    move = f"branch at byte {branch} to byte {target}, result in x{row['register']}"
    if "stack" in row:
        end += 4
        move += (f" and in the eight-byte slot at sp + {row['stack']}"
                 " (16-byte aligned sp, writable slot separate from input slices)")
    return f"{move}, resume at byte {end}"


def sites(args):
    from author import discover, expression_sites, loop_sites, window
    import offer

    ready()
    executable = read(args.program)
    if args.handoff:
        if not (args.loops or args.name):
            raise Told("pel sites --handoff needs --loops or an ordered scan name")
        if args.site_list:
            raise Told("select one loop handoff at a time with --out")
    if args.from_entry and not args.expressions:
        raise Told("pel sites --from-entry needs --expressions")
    if args.name is not None:
        if args.expressions:
            raise Told("--expressions takes a .peli declaration without a function name")
        text, guide, tail_text, tail_guide = ordered_guide(args.file, args.name, executable)
    else:
        if args.file.suffix != ".peli":
            raise Told("give a .peli declaration or a program and function name")
        text, guide = read(args.file), None
    page = component.declared(text)
    results = len(page.row["results"])
    after_probe = []
    if args.expressions:
        found = expression_sites.proposals(executable, page, args.within)
        if args.from_entry:
            from author.entered import Entered

            candidates = []
            for row in found:
                site = window.Site.select(executable, page, json.dumps(row).encode("ascii"))
                try:
                    entered = Entered.trace(site, page)
                except Rejected as reason:
                    refused = reason
                    continue
                candidates.append(dict(row, entry=entered.mapping))
            if found and not candidates:
                raise refused
            if args.site_list and len(candidates) > 1:
                raise Told("select one decision from --out for a proof from entry")
            found = candidates
    elif guide is not None or args.loops:
        found, extra = loop_sites.candidates(executable, page, args.within, handoff=args.handoff)
        after_probe = list(range(len(found), len(found) + len(extra)))
        found.extend(extra)
    else:
        found = discover.proposals(executable, page.name, window.parameters(page), args.within, results=results)
    if read(args.program) != executable or guide is None and read(args.file) != text:
        raise Rejected("inputs changed while finding instruction ranges")
    if args.site_list:
        if after_probe:
            raise Told("these loops need a separate entry condition after the first probe, use --out")
        selected = write_site_list(args.site_list, found, executable)
    if args.out and found:
        if args.out.is_symlink():
            raise Told(f"choose a new directory for the sites: {args.out}")
        with offer.publish(args.out) as out:
            if guide is not None:
                (out / "guide.peli").write_bytes(text)
                (out / "guide.pel").write_bytes(guide)
                if after_probe:
                    (out / "tail.peli").write_bytes(tail_text)
                    (out / "tail.pel").write_bytes(tail_guide)
            for i, site in enumerate(found):
                (out / f"{i}.json").write_text(json.dumps(site, indent=2) + "\n")
    if args.json:
        report = dict(reference=page.name, proposals=found)
        if args.site_list:
            report["selected"] = selected
        if after_probe:
            report["after_probe"] = dict(indices=after_probe)
        if guide is not None:
            report.update(declaration=text.decode(), guide=guide.decode())
            if after_probe:
                report["after_probe"].update(declaration=tail_text.decode(), guide=tail_guide.decode())
        print(json.dumps(report, indent=2))
    elif found:
        print("Possible instruction ranges. Each needs a proof.")
        shown = [found[i] for i in selected] if args.site_list else found
        for i, site in enumerate(shown):
            offset = site["offset"]
            registers = ", ".join("length" if n is None else f"x{n}" for n in site["inputs"])
            if isinstance(site["output"], dict):
                returned = ", ".join(f"{name} at byte {site['output'][name]}" for name in ("false", "true"))
            else:
                outputs = site["output"] if results == 2 else [site["output"]]
                returned = ", ".join(f"x{n}" for n in outputs)
            path = args.out / f"{i}.json" if args.out else i
            print(f"{path}  {site['symbol']} [{offset}, {offset + site['bytes']})  {registers} -> {returned}")
            if "handoff" in site:
                print(f"  {handoff_summary(site)}")
            if "entry" in site:
                print(f"  {entry_conditions(site['entry'])}")
            if "lookup" in site:
                table = site["lookup"]
                print(f"  read-only table {table['symbol']} ({table['bytes']} bytes)")
            if None in site["inputs"]:
                print("  an unbound slice length is quantified at entry")
            if site.get("clobbers"):
                print("  additional clobbers " + ", ".join(f"x{n}" for n in site["clobbers"]))
            if i in after_probe:
                print("  the loop starts at index 1. Check that the first element exists and was skipped.")
        if args.site_list:
            print(f"review {args.site_list} before checking the first mapping for each range")
            if guide is not None:
                print("use --out DIR to write the proposed declaration and guide")
        elif not args.out:
            print("use --out DIR to write each proposal to a JSON file")
        elif guide is None and args.loops:
            print("review each mapping and supply a loop proof with --guide FILE.pel")
        else:
            for i in sorted({0, *after_probe[:1]}):
                stem = "tail" if i in after_probe else "guide"
                page_path = args.file if guide is None else args.out / f"{stem}.peli"
                words = ["pel", "check", str(page_path), "--program", str(args.program), "--site", str(args.out / f"{i}.json")]
                if guide is not None:
                    words.extend(("--guide", str(args.out / f"{stem}.pel")))
                print(f"review the declaration and mapping before checking with {shlex.join(words)}")
    else:
        print("no matching instruction ranges found")
    return 0


def linked_declaration(data, symbol):
    fn = component.declared(data)
    text = data.decode("ascii")
    [(begin, end)] = declared(text)
    header = page_tokens(text[begin:end])
    for part in header:
        if part[0] == "fn":
            item = next(header, None)
            if item and item[0] == fn.name:
                return (text[:begin + item.start()] + symbol + text[begin + item.end():]).encode("ascii")
            break
    raise Rejected("cannot identify the function name in the supplied contract")


def linked_options(args, flag, allowed):
    allowed.update(("work", "command", "file", "program", "python", "json", "verbose"))
    produce = args.command == "check"
    allowed.update(("out", "seconds") if produce else ("bundle",))
    for name, value in vars(args).items():
        if name not in allowed and (value or name in ("stack_bytes", "find", "jobs") and value is not None):
            raise Told(f"{flag} cannot be combined with --{name.replace('_', '-')}")
    if produce and args.seconds is not None and args.seconds < 0:
        raise Told("--seconds takes a number from 0 on")


@contextlib.contextmanager
def linked_directory(args):
    import offer

    if args.command == "verify":
        yield None, args.bundle
        return
    if args.out and args.out.is_symlink():
        raise Rejected(f"choose a new directory for the proof: {args.out}")
    target = offer.publish(args.out) if args.out else tempfile.TemporaryDirectory()
    with limited(3600 if args.seconds is None else args.seconds, args.file) as word, target as directory:
        yield word, Path(directory)


def linked_symbol(args):
    from author import linked
    from author.classifier import Classifier

    ready()
    produce = args.command == "check"
    source = produce and (args.file.is_dir() or args.file.suffix != ".peli")
    allowed = {"symbol"}
    if source:
        if args.file.is_dir():
            args.file = args.file / "main.pel"
        if args.file.suffix != ".pel" or not application.main_source(read(args.file)):
            raise Told("use --symbol with a program containing fn main()")
        if not application.function_name(args.symbol) or args.symbol == "main":
            raise Told("choose a helper by public name or module.name")
        if bool(args.contract) == args.exact_result or args.contract and args.contract.suffix != ".peli":
            raise Told("choose --contract FILE.peli or --exact-result for the selected function")
        allowed.update(("contract", "exact_result", "without_search", "keep_call", "link", "host"))
    elif args.file.suffix != ".peli" or not args.program:
        raise Told("use --symbol with a .peli declaration and --program FILE")
    linked_options(args, "--symbol", allowed)
    contract = args.contract if source else args.file
    report = dict(scope="linked-function", program_status="open", symbol=args.symbol)
    try:
        text = read(contract) if contract else None
        executable = read(args.program) if args.program else None
        with linked_directory(args) as (word, directory), contextlib.ExitStack() as stack:
            if produce:
                word.start_of(args.symbol)
            if source:
                args.function = [args.symbol]
                builds = stack.enter_context(contextlib.closing(application.generations(args)))
                state = next(builds)
                if isinstance(state, str):
                    raise Rejected(state)
                unit = state.selected(args.symbol)
                report.update(function=args.symbol, symbol=unit.get("symbol", args.symbol))
                report.update({k: unit[k] for k in ("direct_branches", "inlined") if k in unit})
                if contract is None:
                    text, _ = state.claim(0, True, args.symbol)
                    report.update(exact_result=True, declaration=text.decode("ascii"))
                if executable is not None and executable != state.executable:
                    raise Rejected("different executable in --program. Use the same source and build options")
                executable = state.executable
            try:
                selected = Classifier.select_function(executable, component.declared(text), report["symbol"])
            except component.MissingSymbol as error:
                if source:
                    raise Rejected(application.symbol_issue(error, args.symbol, unit, args)) from None
                raise
            report.update(table=selected.table.name, entry_mod_4096=(selected.residue - selected.offset) % 4096)
            result = linked.check(BIN, directory, text, selected, executable, args.python, produce)
            if (source and not state.current() or contract and read(contract) != text
                    or args.program and read(args.program) != executable):
                raise Rejected("inputs changed while checking the function")
    except (OSError, ValueError, Rejected, Unsaid) as error:
        reason = shorten(error, args.verbose) if isinstance(error, Rejected) else str(error)
        if not produce and isinstance(error, Rejected) and ".holproof: line " in reason:
            reason = (reason if args.verbose else DAMAGED) + declaration_hint(args.bundle, text)
        result = dict(accepted=False, reason=reason)
    report["entry_status"] = "proved" if result["accepted"] else "open"
    if produce:
        report["component"] = result
    else:
        report.update(result)
    if args.json:
        print(json.dumps(report, indent=2))
    else:
        if "declaration" in report:
            print("proposed contract")
            print(report["declaration"], end="")
        if result["accepted"]:
            claim = result["receipt"]
            print(f"verified {report['symbol']} from entry to return using {report['table']}")
            print("assumes a readable slice in x0 and x1 and x30 outside the function")
            print(f"requires the linked layout with protected code, entry at byte {report['entry_mod_4096']} "
                  f"of a 4096-byte page and a readable table at entry + {selected.table.offset}")
            print("the call site and the rest of the program remain open")
            print(f"claim {claim['Claim']}")
            print(f"program {claim['Linked']}")
            if produce and args.out:
                print(f"wrote {args.out} with the contract, policy, program and proof")
                expected = contract or "expected.peli"
                command = ["pel", "verify", str(args.out), str(expected), "--program",
                           str(args.program or args.out / "program"), "--symbol", report["symbol"], "--python"]
                print("review the declaration and select your own executable before replay")
                print(shlex.join(command))
        else:
            print(f"function not proved\n{result['reason']}", file=sys.stderr)
    return 0 if result["accepted"] else 1


def linked_chain(args):
    from author import linked, pipeline, single

    ready()
    produce = args.command == "check"
    source = produce and (args.file.is_dir() or args.file.suffix != ".peli")
    if source:
        if args.file.is_dir():
            args.file = args.file / "main.pel"
        if (not args.chain or len(args.chain) > 3 or not args.program or
                args.file.suffix != ".pel"):
            raise Told("use --chain [CALLER] FIRST SECOND or --chain HELPER --from-entry "
                       "with a Pel program and --program FILE")
        if args.contract and (args.contract.suffix != ".peli" or args.exact_result):
            raise Told("choose either --contract FILE.peli or --exact-result with --chain")
        caller = args.chain[0] if len(args.chain) == 3 else args.entry
        functions = args.chain[-2:]
        if not all(map(application.function_name, functions)) or len(set(functions)) != len(functions):
            raise Told("choose distinct program functions by public name or module.name")
        if not application.main_source(read(args.file)):
            raise Told("--chain needs a program with fn main()")
    else:
        if not args.chain or len(args.chain) not in (2, 3) or not args.program or args.file.suffix != ".peli":
            raise Told("use --chain CALLER FIRST SECOND or --chain CALLER HELPER --from-entry "
                       "with a .peli declaration and --program FILE")
        caller, *functions = args.chain
        if produce and len(args.from_proofs or ()) != len(functions):
            raise Told("--chain needs one directory per called function, in call order, with --from-proofs")
    if len(functions) == 1 and not args.from_entry:
        raise Told("--chain with a single helper needs --from-entry")
    route = single.Single if len(functions) == 1 else pipeline.Pipeline
    allowed = {"chain", "from_entry"}
    if source:
        allowed.update(("contract", "exact_result", "without_search", "keep_call", "link", "host"))
        if len(functions) == 1:
            allowed.add("entry")
    elif produce:
        allowed.add("from_proofs")
    linked_options(args, "--chain", allowed)
    contract = args.contract if source else args.file
    report = dict(scope="linked-chain", program_status="open", entry_status="assumed",
                  caller=caller, functions=functions)
    try:
        text = read(contract) if contract else None
        executable = read(args.program)
        with linked_directory(args) as (word, directory), contextlib.ExitStack() as stack:
            if source:
                from author import source_chain

                word.start_of(" then ".join(report["functions"]))
                generated = source_chain.generate(args, BIN, executable, text, linked_result, hollow, linked_declaration)
                selected, declarations, text = stack.enter_context(generated)
                if contract is None:
                    report.update(exact_result=True, declaration=text.decode("ascii"))
                report.update(caller=selected.caller.name, functions=[h.name for h in selected.helpers],
                              source_functions=functions, declarations=declarations)
                if len(selected.helpers) == 2:
                    report["exact_result"] = True
            elif produce:
                selected = route.candidate(executable, args.chain, from_entry=args.from_entry)
                selected = selected.using(args.from_proofs, hollow)
            else:
                selected = route.select(executable, args.chain, from_entry=args.from_entry)
            result = linked.check(BIN, Path(directory), text, selected, executable, args.python, produce)
            if (contract and read(contract) != text) or read(args.program) != executable:
                raise Rejected("inputs changed while checking the call sequence")
    except (OSError, ValueError, Rejected, Unsaid) as error:
        reason = shorten(error, args.verbose) if isinstance(error, Rejected) else str(error)
        if not produce and isinstance(error, Rejected) and ".holproof: line " in reason:
            detail = declaration_hint(args.bundle, text)
            reason = (reason if args.verbose else DAMAGED) + detail
        result = dict(accepted=False, reason=reason)
    if args.from_entry:
        report["entry_status"] = "proved" if result["accepted"] else "open"
    if produce:
        report["component"] = result
    else:
        report.update(result)
    if not args.json:
        if "declaration" in report:
            print("proposed contract")
            print(report["declaration"], end="")
        else:
            for declaration in report.get("declarations", ()):
                print(declaration, end="")
    if args.json:
        print(json.dumps(report, indent=2))
    elif result["accepted"]:
        claim = result["receipt"]
        at = result["program"]
        names = report["functions"]
        print(f"verified bytes [{at['begin']}, {at['end']}) in {at['name']} through {' and '.join(names)}")
        if args.from_entry:
            print(f"assumes the slice in x0 and x1 at caller entry, with a writable {at['frame_bytes']}-byte frame below SP")
            print("SP must be 16-byte aligned, the frame separate from the slice and the code protected")
            if len(names) == 2:
                print(f"setup preserves the slice and copies its arguments to x{at['base_register']} and x{at['length_register']} before the call at byte {at['first_call']}")
            else:
                print(f"setup passes the original slice to the call at byte {at['first_call']}")
        else:
            print(f"assumes entry at byte {at['begin']} with the slice in x0 and x1, also saved in x{at['base_register']} and x{at['length_register']}")
        print(f"the result is in x0 on return from {names[-1]}")
        print(f"claim {claim['Claim']}")
        print(f"program {claim['Linked']}")
        if produce and args.out:
            print(f"wrote {args.out} with the contract, policy, program and combined proof")
            if source:
                if contract is None:
                    print(f"review {args.out / 'contract.peli'} and save your approved copy as expected.peli")
                command = ["pel", "verify", str(args.out), str(contract or "expected.peli"), "--program", str(args.program),
                           "--chain", report["caller"], *names]
                if args.from_entry:
                    command.append("--from-entry")
                command.append("--python")
                print("review the declaration and symbols before replay")
                print(shlex.join(command))
        if args.from_entry:
            print("the path to caller entry, the caller's return and the rest of the program remain open")
        else:
            print("reachability and the rest of the program remain open")
    else:
        print(f"call sequence not proved\n{result['reason']}", file=sys.stderr)
    return 0 if result["accepted"] else 1


def expression_selection(args, state, report):
    from author import expression_sites, window

    if isinstance(state, str):
        raise Rejected(state)
    name, = args.function
    text, _ = state.claim(0, True, name)
    report.update(declaration=text.decode("ascii"))
    page = component.declared(text)
    unit = state.selected(name)
    if page.name != unit.get("symbol", name):
        raise Rejected("the proposed declaration names another function")
    executable = state.executable
    if args.program and read(args.program) != executable:
        raise Rejected("different executable in --program. Use the same source and build options")
    found = expression_sites.proposals(executable, page)
    indices = distinct_ranges(found)
    if not indices:
        reason = "no matching instruction ranges for the proposed declaration"
        if "loop" in unit:
            reason += ". " + application.loop_guidance(name, args, unit["loop"])
        raise Rejected(reason)
    entries = window.group(executable, (found[i] for i in indices))
    return text, page, executable, site_mappings(json.dumps(entries).encode("ascii"))


def entry_conditions(entry):
    def describe(n):
        if not isinstance(n, dict):
            return f"x{n}"
        from author.entered import ElementAt
        read = ElementAt.parse(n)
        base, length, index = read.regs
        scale = "" if read.width == 1 else f" * {read.width}"
        kind = n["read"] if read.width == 1 else f"little-endian {n['read']}"
        return (f"{kind} at x{base} + x{index}{scale} when x{index} < x{length} "
                f"(requires x{length}{scale} bytes of ordinary readable memory at x{base})")

    inputs = ", ".join(map(describe, entry["inputs"]))
    guards = "".join(f", {reg} = {value}" for reg, value in entry.get("equals", {}).items())
    frame = (f"{entry['frame']}-byte writable stack frame separate from the inputs"
             if entry["frame"] else "no stack allocation before the decision")
    return f"caller inputs {inputs}{guards}, {frame}"


def linked_site(args):
    from author import linked, window

    ready()
    produce = args.command == "check"
    source = produce and args.expressions
    if source:
        if args.file.is_dir():
            args.file = args.file / "main.pel"
        if args.file.suffix != ".pel" or not application.main_source(read(args.file)):
            raise Told("use --expressions with a program containing fn main()")
        names = application.checked_symbols(args)
        if len(names) != 1 or not application.function_name(names[0]):
            raise Told("--expressions needs one public function or module.name")
        linked_options(args, "--expressions", {"expressions", "specialize", "function", "without_search", "keep_call", "link", "host", "from_entry"})
        args.exact_result = True
    else:
        flag = "--site-list" if args.site_list else "--site"
        if not args.program or args.file.suffix != ".peli":
            raise Told(f"{flag} requires a .peli declaration and --program FILE")
        allowed = {"site", "site_list", "from_entry"}
        if produce:
            allowed.add("guide")
        linked_options(args, flag, allowed)
    if produce and args.out and (args.out.exists() or args.out.is_symlink()):
        raise Told(f"choose a new directory for the proof: {args.out}")
    multiple = source or args.site_list is not None or len(args.site) > 1
    report = {}
    try:
        with linked_directory(args) as (word, directory), contextlib.ExitStack() as stack:
            if source:
                word.start_of(names[0])
                report.update(function=names[0], exact_result=True, function_status="open")
                if args.specialize:
                    report["specialization"] = args.specialize
                builds = stack.enter_context(contextlib.closing(application.generations(args)))
                state = next(builds)
                text, page, executable, mappings = expression_selection(args, state, report)
                guide = None
            else:
                text = read(args.file)
                page = component.declared(text)
                executable = read(args.program)
                guide = read(args.guide) if produce and args.guide is not None else None
                selection = site_selection(args)
                mappings = site_mappings(selection) if args.site_list else selection
            multiple = len(mappings) > 1
            sites = [window.Site.select(executable, page, data, guide=guide) for data in mappings]
            if args.from_entry:
                from author.entered import Entered

                if multiple:
                    raise Rejected("select one decision for --from-entry")
                site = sites[0]
                if site.predicate != "entered":
                    if not produce:
                        raise Rejected("pin the caller inputs and frame in the entry field of the selected site")
                    site = Entered.trace(site, page)
                    sites = [site]
                    row = json.loads(mappings[0])
                    mappings = [(json.dumps(dict(row, entry=site.mapping)) + "\n").encode("ascii")]
            if multiple and any(s.predicate == "entered" for s in sites):
                raise Rejected("select one decision from entry at a time")
            if multiple and any(s.predicate == "delivered_site" for s in sites):
                raise Rejected("check one handoff at a time")
            if multiple and any(s.predicate != "sliced" for s in sites):
                raise Rejected("check one table lookup at a time")
            points = [(s.symbol, offset, s.size, s.inputs, s.outputs, s.decision) for s in sites for offset in s.offsets]
            if (source or args.site_list) and len(points) > SITE_LIMIT:
                raise Rejected(f"--site-list takes at most {SITE_LIMIT} instruction ranges")
            if len(set(points)) != len(points):
                raise Rejected("each site must select a distinct instruction range or register mapping")
            if multiple:
                report["sites"] = [json.loads(data) for data in mappings]
            else:
                report["site"] = json.loads(mappings[0])
            if multiple:
                ranges = linked.check_sites(BIN, directory, text, sites, executable, args.python, produce)
                result = dict(accepted=True, ranges=ranges)
            else:
                result = linked.check(BIN, directory, text, sites[0], executable, args.python, produce)
            if guide is not None and read(args.guide) != guide:
                raise Rejected("the proof guide changed during the instruction check")
            if source:
                if not state.current() or args.program and read(args.program) != executable:
                    raise Rejected("inputs changed during the instruction check")
            elif site_selection(args) != selection or read(args.file) != text or read(args.program) != executable:
                raise Rejected("inputs changed during the instruction check")
            if produce:
                for i, data in enumerate(mappings):
                    folder = directory / str(i) if multiple else directory
                    (folder / "site.json").write_bytes(data)
    except (OSError, ValueError, Rejected, Unsaid) as error:
        reason = shorten(error, args.verbose) if isinstance(error, Rejected) else str(error)
        if not produce and isinstance(error, Rejected) and ".holproof: line " in reason:
            if "site" in report:
                reason += declaration_hint(args.bundle, text)
            elif "sites" in report and (match := re.match(r"site ([0-9]{1,8}):", reason)):
                reason += declaration_hint(args.bundle, text, int(match[1]))
        result = dict(accepted=False, reason=reason)
    entered = result["accepted"] and not multiple and sites[0].predicate == "entered"
    entry_status = "proved" if entered else "assumed" if result["accepted"] else "open"
    report = dict(scope="linked-sites" if multiple else "linked-site", program_status="open", entry_status=entry_status, **report)
    if entered:
        report.update(function_status="open", caller_status="open")
    if produce:
        report["component"] = result
    else:
        report.update(result)
    if args.json:
        print(json.dumps(report, indent=2))
    elif result["accepted"]:
        if source:
            print(report["declaration"], end="")
            which = "specialized declaration" if args.specialize else "declaration"
            print(f"The {which} of {names[0]} matched. The function itself remains open.")
        entries = result["ranges"] if multiple else [result]
        for site, entry in zip(sites, entries, strict=True):
            r = entry["receipt"]
            before = ", ".join("length" if x is None else f"x{x}" for x in site.inputs)
            extent = len(site.code.data) if site.predicate == "classified" else r["Bytes"]
            for at in site.offsets:
                print(f"verified bytes [{at}, {at + site.size}) in {site.symbol} ({extent} bytes)")
            if site.decision:
                no, yes = site.decision
                after = f"false at byte {site.offset + no}, true at byte {site.offset + yes}"
            else:
                after = ", ".join(f"x{x}" for x in site.outputs)
            if entered:
                print(f"proved setup from {site.symbol} entry under these conditions")
                print(entry_conditions(site.mapping))
                print(f"decision inputs {before}, result {after}, memory unchanged after setup")
            elif site.predicate == "delivered_site":
                print(f"inputs {before}, result {after}, memory unchanged up to the branch")
                print(handoff_summary(report["site"]))
            else:
                print(f"inputs {before}, result {after}, memory unchanged")
            if site.predicate == "classified":
                print(f"read-only table {site.table.name[1:]} ({len(site.table.data)} bytes), entry pc mod 4096 = {site.residue}")
            if None in site.inputs:
                print("each unbound slice length is quantified at entry")
            if site.clobbers:
                print("additional clobbers " + ", ".join(f"x{n}" for n in site.clobbers))
            print(f"claim {r['Claim']}")
        print(f"program {entries[0]['receipt']['Linked']}")
        if produce and args.out:
            print(f"wrote {args.out} with {len(sites)} separate proofs" if multiple else
                  f"wrote {args.out} with the declaration, site, program, policy and proof")
        if entered:
            print("calls into the containing function and execution past the decision remain open")
        else:
            print("assumes entry at each selected offset with the declared inputs" if len(points) > 1 else
                  "assumes entry at the selected offset with the declared inputs")
            print("reachability and the rest of the program remain open")
    else:
        print(f"instruction range not proved\n{result['reason']}", file=sys.stderr)
    return 0 if result["accepted"] else 1


def direct_call(args):
    ready()
    check_helper_name(args.through)
    if args.command == "verify" and "." in args.through:
        raise Told("verify --through expects the linked helper symbol, as shown by pel check")
    if args.command == "check" and args.file.is_dir():
        args.file = args.file / "main.pel"
    report = dict(scope="linked-call", program_status="open", helper=args.through)
    try:
        result = check_call(args, report) if args.command == "check" else verify_call(args)
    except (OSError, ValueError, Rejected, Unsaid) as error:
        if isinstance(error, application.Usage):
            raise
        reason = shorten(error, getattr(args, "verbose", False)) if isinstance(error, Rejected) else str(error)
        result = dict(accepted=False, reason=reason)
    if args.command == "check":
        report["component"] = result
    else:
        report.update(result)
    return call_result(args, report)


def linked_result(session, state, proof, name, text, data, symbol):
    finish = prepare_component(session, proof, name, text, data, symbol)
    return finish(state.executable, state.folder / "program")


def prepare_component(session, proof, name, text, data, symbol, proposal=None):
    def produce(page, image, output):
        declaration = text.decode("ascii")
        def fallback():
            return session.choose(hollow(page, declaration), page.name)
        prove_object(session, page, name + ".peli", page, image, text, output, declaration, fallback, proposal)

    return proof.prepare(session, text, data, produce, symbol=symbol)


def request_ids():
    def ticket(pairs):
        if len(pairs) != 1 or pairs[0][0] != "id":
            raise ValueError
        return dict(pairs)

    for line in sys.stdin.buffer:
        try:
            item = json.loads(line, object_pairs_hook=ticket)
            if isinstance(item, dict) and (
                isinstance(item["id"], str) or type(item["id"]) is int
            ):
                yield item["id"]
                continue
        except (ValueError, RecursionError):
            pass
        print(json.dumps({"id": None, "error": "expected a JSON object with one string or integer id"}), flush=True)


def show_components(args, reports, accepted, request=None, *, saved=None):
    if args.json:
        answer = reports[0] if len(reports) == 1 else {
            "scope": "components", "program_status": "open", "components": reports,
        }
        if saved is not None:
            answer["accepted"] = accepted
            answer["bundle"] = {"path": str(args.out), "symbols": saved} if saved else None
        if request is not None:
            answer.update(request)
        print(json.dumps(answer, indent=None if args.watch else 2), flush=True)
        return
    for report in reports:
        if saved is not None and "function" in report:
            print(f"{report['function']} as {report['symbol']}")
        if "declaration" in report:
            print(report["declaration"], end="")
        result = report["component"]
        if result["accepted"]:
            receipt = result["receipt"]
            label = "rechecked" if result["proof_reused"] else "proved"
            if result.get("receipt_reused"):
                label = "unchanged"
            print(f"{label} {receipt['Symbol']} in the executable ({size(receipt['Bytes'])})")
            print(f"contract {receipt['Interface']}")
            print(f"program {receipt['Linked']}")
            component.show_padding(result["program"])
            if report.get("direct_branches") == 0:
                print("no direct branches to this symbol in the program object")
            if report.get("inlined"):
                print("the proof covers the named function only. Inlined copies remain unchecked")
        else:
            name = report.get("symbol") or report["module"]
            print(f"{name}: not proved\n{result['reason']}", flush=True)
    if saved:
        print(f"wrote {args.out} with component.o, program and proofs for {', '.join(saved)}")
    elif saved is not None:
        print("no proofs saved")
    elif accepted and args.out:
        print(f"wrote {args.out} with component.o and program")
    if any(report["component"]["accepted"] for report in reports):
        print("the rest of the program remains open", flush=True)


def component_results(args, names, symbols):
    key = "symbol" if symbols else "module"
    with contextlib.ExitStack() as stack:
        builds = stack.enter_context(contextlib.closing(application.generations(args)))
        folder = Path(stack.enter_context(tempfile.TemporaryDirectory()))
        proofs = [component.LinkedProof(folder / str(i), watch=args.watch and not args.python) for i in range(len(names))]
        session = None
        ticket = None
        requested = getattr(args, "requests", False)
        if requested:
            ids = request_ids()
            ticket = next(ids, None)
            if ticket is None:
                return 0
        for state in builds:
            details = None
            if requested:
                state, info = state
                details = {"id": ticket, **info}
            reports, exports, pending = [], [], []
            observed = False
            for index, (name, proof) in enumerate(zip(names, proofs)):
                report = {"scope": "component", key: name, "program_status": "open"}
                unit = None
                try:
                    if isinstance(state, str):
                        raise Rejected(state)
                    text, data = state.claim(index, symbols, name)
                    if symbols:
                        unit = state.selected(name)
                        if "symbol" in unit:
                            report["function"] = name
                            report["symbol"] = unit["symbol"]
                        for key_name in ("direct_branches", "inlined"):
                            if key_name in unit:
                                report[key_name] = unit[key_name]
                        if not text.isascii():
                            raise Rejected("the proposed declaration must be ASCII")
                        report["declaration"] = text.decode("ascii")
                        if args.exact_result:
                            report["exact_result"] = True
                    if session is None:
                        checker = ROOT / "hol/check.py" if args.python else None
                        session = stack.enter_context(
                            Session(
                                BIN,
                                ROOT / "prover/theories",
                                checker,
                                group=args.python,
                                revisions=args.watch and symbols and not args.python,
                            )
                        )
                    if args.watch and not observed:
                        session.observe()
                        observed = True
                    finish = prepare_component(session, proof, name, text, data, report.get("symbol"), state.proposal)
                    pending.append((report, finish, name, unit, proof, text))
                except (Rejected, Unsaid, Told) as error:
                    report["component"] = {"accepted": False, "reason": application.symbol_issue(error, name, unit, args)}
                reports.append(report)
            for report, finish, name, unit, proof, text in pending:
                try:
                    report["component"] = finish(state.executable, state.folder / "program")
                    if args.out and report["component"]["accepted"]:
                        exports.append((report.get("symbol", name), proof.bundle, text if symbols else None))
                except (Rejected, Unsaid, Told) as error:
                    report["component"] = {"accepted": False, "reason": application.symbol_issue(error, name, unit, args)}
            if not isinstance(state, str) and not state.current():
                if args.watch:
                    continue
                raise Refused("inputs changed while checking the component")
            accepted = all(report["component"]["accepted"] for report in reports)
            if exports and (accepted or args.keep_proved):
                component.export(args.out, exports, state.object if symbols else data, state.executable)
            saved = [name for name, _, _ in exports] if args.keep_proved else None
            show_components(args, reports, accepted, details, saved=saved)
            if requested:
                ticket = next(ids, None)
                if ticket is None:
                    return 0
            if not args.watch:
                return 0 if accepted else 1


def contents(args):
    if not args.watch:
        return sources(args.file, read=read), sources(args.contract, read=read) if args.contract else None
    previous = getattr(args, "module_names", {})
    current = {}

    def names(text):
        value = previous.get(text)
        if value is None:
            value = module_names(text)
        current[text] = value
        return value

    program = sources(args.file, read=read, names=names)
    contract = sources(args.contract, read=read, names=names) if args.contract else None
    args.module_names = current
    return program, contract


def contracts_of(files, *, private=False, declared=None):
    return functions(files.source.decode(), *(text.decode() for _, text in files.modules), private=private, declared=declared)


class Word(threading.Thread):
    """Says on stderr what a long check does, after 10, 30 and 60 seconds and then each minute."""

    def __init__(self, limit, file):
        super().__init__(daemon=True)
        self.over = threading.Event()
        self.limit = limit
        self.label, self.doing = file.name, "reading"

    def start_of(self, label):
        self.label, self.doing = label, "searching for a proof"

    def run(self):
        start = time.monotonic()
        for at in itertools.chain((10, 30), itertools.count(60, 60)):
            if self.over.wait(start + at - time.monotonic()):
                return
            limit = f", the limit is {self.limit} s" if self.limit else ""
            text = f"{self.label}: {self.doing}, {at} s so far{limit}"
            if sys.stderr.isatty():
                print(f"\r\x1b[K{text[: shutil.get_terminal_size().columns - 1]}", end="", file=sys.stderr, flush=True)
            else:
                print(text, file=sys.stderr, flush=True)


@contextlib.contextmanager
def limited(seconds, file, *, progress=True):
    word = Word(seconds, file)
    signal.signal(signal.SIGALRM, ended)
    signal.setitimer(signal.ITIMER_REAL, seconds)
    if progress:
        word.start()
    try:
        yield word
    except Late:
        text = f"{word.label}: not decided within {seconds} s, --seconds N gives it more"
        raise Refused(text) from None
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
        word.over.set()


def watch(args, session):
    def current():
        try:
            return contents(args)
        except (OSError, Told, UnicodeDecodeError) as error:
            return str(error)

    seen = before = None
    while True:
        now = current()
        if isinstance(now, str):
            if seen is None:
                raise Told(now)
            if seen != now:
                print(f"cannot read the current inputs: {now}", file=sys.stderr, flush=True)
            seen = now
        if now == seen or now != before:
            before = now
            time.sleep(0.05 if now == seen else 0.008)
            continue
        report = io.StringIO()
        pending = []
        with contextlib.redirect_stdout(report):
            try:
                with limited(0, args.file) as word:
                    proofs(args, session, word, *wanted(args, now, session=session), save=pending.append)
            except (Told, Unsaid) as e:
                print(e)
            except Rejected as e:
                print(shorten(e, args.verbose))
        if current() != now:
            print("inputs changed during the check, checking again", file=sys.stderr, flush=True)
            seen = object()
            before = None
            continue
        if seen is not None:
            print(f"\n{time.strftime('%H:%M:%S')} changed", flush=True)
        seen = now
        try:
            for page in pending:
                save_contract(args.write_contract, page)
        except Told as error:
            print(error, flush=True)
        else:
            print(report.getvalue(), end="", flush=True)
        print("waiting for a change, Ctrl-C ends", file=sys.stderr, flush=True)


def images(args, names):
    """The code of each function. If only one is asked for, a file without it is a wrong call."""
    data = read(args.code)
    if args.object:
        return {args.selection.name: component.selected(data, args.selection)[1]}
    found = {}
    for name in names:
        try:
            found[name] = objects.code(args.code, name)
        except objects.Unread as e:
            found[name] = Told(f"{args.code}: {e}")
    if all(isinstance(each, Told) for each in found.values()) or args.function and any(isinstance(each, Told) for each in found.values()):
        raise next(each for each in found.values() if isinstance(each, Told))
    return found


def span(text, name, clause=False):
    first = at = re.search(rf"\bfn\s+{re.escape(name)}\s*\(", text).end()
    depth = 1
    while depth:
        depth += {"(": 1, ")": -1}.get(text[at], 0)
        at += 1
    words = rf"requires|ensures|{CHANGES}|example|decreases|releases"
    if not clause:
        words = "macos|same|" + words
    end = at + re.search(rf"\b(?:{words})\b|[{{;]", text[at:]).start()
    return first, end, end + re.search(r"[{;]", text[end:]).start()


def roomy(source, name):
    text = source.decode()
    head = text[: span(text, name)[1]].rstrip()
    return f"{head} stack {STACK}{text[len(head):]}".encode()


def whole(source, name, row, extended):
    small = [(own, kind) for own, kind in row.parameters if kind in ("u8", "u16", "u32", "bool")]
    text = source.decode()
    first, end, close = span(text, name)
    head = text[first:end]
    rest = text[end:close]
    if row.macos:
        clause = r"\s*,\s*".join(re.escape(each) for each in row.macos)
        rest = re.sub(rf"macos\s+{clause}", "", rest, count=1)
    given, duties = [], []
    for own, kind in small:
        each = f"({own}_word as u8 == 1)" if kind == "bool" else f"({own}_word as {kind})"
        head = re.sub(rf"\b{own}\s*:\s*{kind}\b", f"{own}_word: usize", head, count=1)
        rest = re.sub(rf"(?<![\w.]){own}\b(?!\s*:)", each, rest)
        given.append(f"let {own} = {each[1:-1]};")
        if kind == "bool":
            duties.append(f"{own}_word as u8 <= 1")
        if own in extended:
            size = 1 << (16 if kind == "u16" else 8)
            sign = f" || {own}_word % {1 << 32} >= {(1 << 32) - size // 2}"
            alone = extended[own] == "bool" or extended[own].startswith("unsigned")
            duties.append(f"{own}_word % {1 << 32} < {size}{'' if alone else sign}")
    if duties:
        first_of = re.search(r"\brequires\b", rest)
        after = re.search(rf"\b(?:example|ensures|{CHANGES}|releases)\b|$", rest).start()
        at = first_of.end() if first_of else after
        rest = f"{rest[:at]}{'' if first_of else 'requires'} {', '.join(duties)}{',' if first_of else ' '}{rest[at:]}"
    return f"{text[:first]}{head}{rest}{{ {' '.join(given)}{text[close + 1:]}".encode()


def everywhere(row):
    return functions(row.page({}))[row.name] if row.macos else row


def fitting(page, path):
    """Refuses what C passes in another way than Pel: structs of several numbers, and the upper half of small signed ones."""
    for what, kinds in page.foreign():
        if "vector" in kinds:
            raise Refused(f"C passes a vector in v0 to v7, and a contract cannot name them yet: {what} of {page.name} in {path}")
        raise Refused(f"C passes {what} of {page.name} in {path} in another way: write its registers as u64, or a slice for a struct of more than 16 bytes")
    for own, kind in page.filled.items():
        raise Refused(f"{own} is an {kind} in {path}, and that claim asks the caller for all 64 bits. A caller in C fills 32 at most: write '{own}: u32' and '({own} as {kind})' in the contract. If the C function takes an int64_t, write '{own}: i64' and give its range with requires")


def beside(source, name, found):
    """The source with the clause for the constants of the given code, and those that it does not define."""
    page, held = found
    text = source.decode()
    more = [f"const {own}: [u{8 * unit}; {len(value) // unit}] = [{', '.join(str(int.from_bytes(value[k : k + unit], 'little')) for k in range(0, len(value), unit))}];" for _, own, unit, value in held if unit]
    head = text[: span(text, name, True)[1]].rstrip()
    def parts(value):
        return "".join(' b"' + "".join(f"\\x{b:02x}" for b in value[k : k + 32]) + '"' for k in range(0, max(len(value), 1), 32))
    said = "".join(f" at {far} {own}{parts(value)}" for far, own, _, value in held)
    first = f"beside{f' page {page}' if page is not None else ''}{said}"
    return f"{' '.join(more)} {head} {first} {text[len(head):]}".encode()


def surrounded(found):
    each = [f"{own} ({size(len(value))})" for _, own, _, value in found[1]]
    return f"The code uses constants outside of itself: {', '.join(each)}. The claim holds only where they keep their place beside the code and nothing writes them"


def bare(found):
    return found[0], [(far, own, None, value) for far, own, _, value in found[1]]


def constants(source, name):
    names = dict.fromkeys(re.findall(r"\bconst\s+(\w+)\s*:\s*\[", source.decode()))
    if not names:
        return {}
    with tempfile.TemporaryDirectory() as folder:
        text = Path(folder) / "text.pel"
        text.write_bytes(beside(source, name, (None, [(0, own, None, b"") for own in names])))
        done = subprocess.run([BIN / "pel-core", "constants", text, "beside"], capture_output=True, text=True)
    return {own: bytes.fromhex(held) for own, held in (line.split() for line in done.stdout.splitlines())}


def from_object(args, session, source, name, row, image, client):
    return prove_object(session, args.selection, args.contract or args.file, row, image,
                        client.source, args.out, args.pages.get(name), lambda: source)


def prove_object(session, page, path, row, image, interface, out, declaration, fallback, proposal=None):
    name = page.name
    fitting(page, path)
    extended = {key.strip(): kind.strip() for key, kind in (field.split(":") for field in page.macos)}

    def prove(chosen):
        if lowers(image) and not row.stack:
            chosen = roomy(chosen, name)
        made = whole(chosen, name, row, extended)
        receipt = session.check(made, image, out, interface=interface, compact=bool(out))
        if receipt.get("Image") != digest(image) or receipt.get("Interface") != digest(interface):
            raise Rejected("the proof does not match the requested object and declaration")
        return receipt, interface, page

    if declaration:
        guide = witness(row, declaration, proposal)
        if guide:
            try:
                return prove(session.choose(guide, name))
            except Rejected as failed:
                if failed.internal:
                    raise
                try:
                    return prove(fallback())
                except Rejected as other:
                    if other.internal:
                        raise
                    raise failed from None
    return prove(fallback())


def adopted(args, session, source, name, row, image, client=None):
    if args.contract and client is None:
        client = sources(args.contract, read=read)
    page = next(iter(contracts_of(client).values())) if client else row
    fitting(page, args.contract or args.file)
    try:
        found = objects.beside(args.code, name, image, constants(source, name))
    except objects.Unread as e:
        raise Told(f"{args.code}: {e}") from None
    if (lowers(image) or found[1]) and not row.stack:
        source = roomy(source, name)

    def prove(extended, out):
        text = page.page(extended) if page.macos or extended else client.source.decode() if client else page.page()
        made = whole(source, name, row, extended)
        if found[1]:
            made, held = beside(made, name, found), beside(text.encode(), page.name, bare(found))
            receipt = session.check(made, image, out, interface=held, compact=bool(out))
            args.beside = found
            if out:
                (Path(out) / BESIDE).write_text(json.dumps({"page": found[0], "constants": [[far, own, value.hex()] for far, own, _, value in found[1]]}))
            return receipt, text.encode(), functions(text)[page.name]
        receipt = session.check(made, image, out, interface=text.encode(), compact=bool(out))
        return receipt, text.encode(), functions(text)[page.name]

    try:
        return prove({}, args.out)
    except Rejected as e:
        guesses = page.guesses if objects.macos(args.code, name) and page.extended else []
        if not guesses:
            raise
        told = (args.contract or args.pages) and not page.macos
        for extended in guesses:
            try:
                made = prove(extended, None if told else args.out)
                break
            except Rejected as other:
                failed = other
        else:
            raise (failed if page.macos else e) from None
        if told:
            said = ", ".join(f"{own}: {kind}" for own, kind in extended.items())
            raise Refused(f"{args.code} needs an argument that the caller has extended to 32 bits, as compilers for macOS do. Write 'macos {said}' after the result in {args.contract or args.file}") from None
        return made


def lowers(image):
    return int.from_bytes(image[:4], "little") & 0xFFC003FF == 0xD10003FF


def differing(path, name, text, page=False):
    """What stops the proof of foreign code, with the line of the C source in front as compilers write it."""
    found = re.match(r"line \d+: (?:the image differs from the compiled control graph: |the image )(.*)", text, re.S)
    if found:
        text = f"{path} cannot be followed along the source: {found[1]}"
    else:
        text = re.sub(r"^line \d+: the given machine code ", f"{path} ", text)
    if page:
        text = text.replace("the code repeats itself", "the code has a loop whose number of turns is not fixed, and that still needs the function written in Pel, in a .pel file")
        first, *rest = text.split("\n", 1)
        text = "\n".join([first.replace("along the source", "from the contract alone").replace("the source", "the contract"), *rest])
    byte = re.search(r"\bat byte (\d+)", text)
    place = lines.place(lines.lines(path, name), int(byte[1])) if byte else None
    if not place:
        return text, {}
    file, line = place
    with contextlib.suppress(ValueError):
        file = str(Path(file).relative_to(Path.cwd()))
    return f"{file}:{line}: error: {text}", {"file": file, "line": line, "byte": int(byte[1])}


def page_tokens(text):
    for found in re.finditer(r"""//[^\n]*|b"(?:\\.|[^"\\])*"|b'(?:\\.|[^'\\])*'|\w+|\S""", text):
        if not found[0].startswith("//"):
            yield found


def saved_declaration(bundle, site, limit):
    flags = os.O_RDONLY | os.O_NONBLOCK | os.O_NOFOLLOW
    with contextlib.ExitStack() as stack:
        folder = os.open(bundle, flags | os.O_DIRECTORY)
        stack.callback(os.close, folder)
        if site is not None:
            folder = os.open(str(site), flags | os.O_DIRECTORY, dir_fd=folder)
            stack.callback(os.close, folder)
        info = os.stat("contract.peli", dir_fd=folder, follow_symlinks=False)
        if not stat.S_ISREG(info.st_mode) or info.st_nlink != 1 or not 0 < info.st_size <= limit:
            return None
        file = os.open("contract.peli", flags, dir_fd=folder)
        stack.callback(os.close, file)
        if os.path.samestat(info, os.fstat(file)):
            data = os.read(file, limit + 1)
            if len(data) == info.st_size and re.fullmatch(rb"[\t\n\r -~]+", data):
                return data


def declaration_hint(bundle, text, site=None):
    limit = 16384
    if len(text) > limit or not text.isascii():
        return ""
    try:
        saved = saved_declaration(bundle, site, limit)
    except OSError:
        return ""
    if not saved or saved == text:
        return ""
    source = text.decode("ascii")
    local = list(page_tokens(source))
    other = list(page_tokens(saved.decode("ascii")))
    if not local or not other or other[0][0] not in ("fn", "pub") or other[-1][0] != ";":
        return ""
    start = 0
    while start < min(len(local), len(other)) and local[start][0] == other[start][0]:
        start += 1
    if start == len(local) == len(other):
        return ""
    at = local[start].start() if start < len(local) else len(source.rstrip())
    while min(len(local), len(other)) > start and local[-1][0] == other[-1][0]:
        local.pop()
        other.pop()
    line = source.count("\n", 0, at) + 1
    last = source.count("\n", 0, local[-1].start()) + 1 if len(local) > start else line
    column = at - source.rfind("\n", 0, at)
    where = f"on lines {line} to {last}" if last > line else f"near line {line}, column {column}"
    section = next((t[0] for t in reversed(local[:start]) if t[0] in ("requires", "ensures")), None)
    part = f" ({section})" if section else ""
    return f"\nYour declaration differs in text from the untrusted contract.peli {where}{part}."


def declared(text):
    spots, depth, begin, first = [], 0, 0, ""
    for found in page_tokens(text):
        token = found[0]
        if not first:
            begin, first = found.start(), token
        elif first == "pub":
            first = token
        depth += {"(": 1, "[": 1, "{": 1, ")": -1, "]": -1, "}": -1}.get(token, 0)
        if depth == 0 and token in (";", "}"):
            if first == "fn":
                spots.append((begin, found.end()))
            first = ""
    return spots


def pages(path, files):
    text, more = files.source.decode(), [part.decode() for _, part in files.modules]
    rows, sources, spots = {}, {}, declared(text)
    for own in spots:
        alone = text
        for begin, end in reversed(spots):
            if (begin, end) != own:
                alone = alone[:begin] + "\n" * alone.count("\n", begin, end) + alone[end:]
        name, row = next(iter(functions(alone, *more).items()))
        if name in rows:
            raise Told(f"{path} has two contracts for '{name}'")
        rows[name], sources[name] = row, alone
    return rows or functions(text, *more), sources


def witness(row, text, proposal=None):
    source = proposal(text) if proposal is not None else component.witness(BIN / "pel-compiler", text)
    if source is None:
        return None
    lines = source.decode()
    if row.stack == "0":
        lines = without_zero_stack_clause(row, lines)
    return lines.encode()


def without_zero_stack_clause(row, text):
    clauses = [(a.start(), b.end()) for a, b in itertools.pairwise(page_tokens(text)) if (a[0], b[0]) == ("stack", "0")]
    if len(clauses) != 1:
        raise Rejected(f"cannot locate 'stack 0' in the contract of '{row.name}'")
    [(first, last)] = clauses
    return text[:first] + "\n" * text.count("\n", first, last) + text[last:]


def hollow(row, text):
    values = []
    for kind in row.row["results"]:
        plain = {"bool": "false"}.get(kind, "0" if kind in NUMBERS else None)
        value = f"{kind}::{row.enums[kind][0]}" if kind in row.enums else plain
        if value is None:
            raise Rejected(f"'{row.name}' returns {kind}: its code cannot be proved from the contract alone, only with a Pel source")
        values.append(value)
    body = values[0] if len(values) == 1 else f"({', '.join(values)})"
    [(begin, end)] = declared(text)
    head = text[begin:end].rstrip().removesuffix(";")
    if row.stack == "0":
        head = without_zero_stack_clause(row, head)
    head = head if head.startswith("pub") else f"pub {head}"
    return f"{text[:begin]}{head} {{ return {body}; }}{text[end:]}".encode()


def listed(args, source, used, session):
    if session is not None and args.focus:
        try:
            return declaration_rows(session.focused_names(source, args.function[0], used))
        except Rejected as e:
            raise Unsaid(str(e)) from e
    return declarations(source.decode())


def wanted(args, inputs=None, *, session=None):
    files, client = inputs if inputs is not None else contents(args)
    source = files.source
    used = files.imports()
    args.pages = {}
    page = args.file.suffix == ".peli"
    if page and not args.code:
        raise Told(f"{args.file} is a contract without code: name the code with --code, or prove a .pel file")
    if page and (args.contract or args.write_contract):
        raise Told(f"{args.file} is the contract already, leave out --contract and --write-contract")
    if page:
        known, args.pages = pages(args.file, files)
        if not args.pages:
            args.declared = declarations(source.decode())
    else:
        args.declared = listed(args, source, used, session)
        known = contracts_of(files, private=True, declared=args.declared)
    if b"beside" in source and re.search(rb"\bbeside\b", source):
        for contract in known.values():
            contract.sure()
    if not args.code and any(each.may_alias and not each.problem and each.twins for each in known.values()):
        raise Told("'same or apart' is for code of another compiler, given with --code: the slices of Pel's own code never overlap")
    if not args.code and b"address" in source and re.search(rb"\baddress\s*\(", source) and any(not each.problem and "address(" in " ".join(each.ensures) for each in known.values()):
        raise Told("'address(..)' is for code of another compiler, given with --code: Pel's own code never hands out a place")
    alone = [None] if len(known) < 2 and not used else list(known)
    exposed = list(args.pages) if page else [name for name, row in known.items() if row.public]
    names = args.function or exposed or alone
    if not names:
        raise Told(f"{args.file} has no function that can be proved alone")
    for name in args.function:
        lemma = not page and name in args.declared.lemmas
        if name not in known and not lemma:
            raise Told(f"{args.file} has no function or lemma '{name}'")
        if lemma and (args.out or args.contract or args.write_contract):
            raise Told(f"'{name}' is a lemma: it has no code, so there is no claim to hand on")
        if not lemma and not page and not known[name].public and (args.out or args.contract):
            raise Told(f"'{name}' is private, so no claim can name it: write 'pub fn' to hand its proof on")
    if args.out and page and len(known) > 1:
        raise Told(f"--out takes a contract file with one function, and {args.file} has {', '.join(known)}")
    if args.out and len(names) != 1:
        raise Told(f"--out takes one function, choose: {', '.join(names)}")
    if args.write_contract:
        if args.contract:
            raise Told("choose --contract or --write-contract")
        if len(names) != 1:
            raise Told(f"--write-contract takes one function, choose: {', '.join(names)}")
        if args.write_contract.suffix != ".peli":
            raise Told("the name of a contract file ends in .peli")
    if args.contract and len(names) != 1:
        raise Told(f"--contract takes one function, choose: {', '.join(names)}")
    if args.object:
        if page:
            client = files
        if not client or client.modules or args.write_contract or len(names) != 1:
            raise Told("--object needs one self-contained .peli declaration")
        selected = args.selection = component.declared(client.source)
        if names != [selected.name]:
            raise Told(f"--object needs the selected name '{selected.name}'")
    if args.code:
        if args.watch or args.unneeded or args.lemmas:
            raise Told("--code goes without --watch, --unneeded and --lemmas")
        args.images = images(args, [name or next(iter(known)) for name in names])
    if args.code and args.out and not page and not (client and client.source) and not args.write_contract:
        raise Told("--code with --out takes --contract or --write-contract: the claim for a recipient is a page")
    return source, known, used, names, client


def together(helpers, whole):
    few = helpers if whole else helpers[:8]
    more = f" and {len(helpers) - len(few)} more (--verbose names them)" if len(few) < len(helpers) else ""
    if helpers:
        print(f"  checked with it: {', '.join(few)}{more}", flush=True)


def within(declared, own):
    made = {row["name"] for row in declared.functions if not row["inline"] or row["said"] > 1}
    return [name for name in own if name in made]


def save_contract(path, page):
    try:
        with path.open("xb") as out:
            out.write(page)
    except FileExistsError:
        if path.read_text() != page.decode():
            raise Told(f"{path} exists and says something else: prove it with --contract, or remove it to write a new one") from None


def written(args, source, name):
    text = functions(source.decode(), private=True)[name].page()
    path = args.write_contract
    if path.exists() and path.read_text() != text:
        raise Told(f"{path} exists and says something else: prove it with --contract, or remove it to write a new one")
    return declare([], text.encode())


def proofs(args, session, word, source, known, used, names, client, *, save=None):
    reports, failed = [], 0
    own = [] if args.pages else [row["name"] for row in args.declared.functions]
    reached = set()
    contracts = known
    contract = client.source if client else None
    law = next(iter(contracts_of(client).values()), None) if client and not args.code else None
    session.weakened, session.chosen, session.stored = [], False, [0, 0]
    watched = sys.stderr.isatty() and not args.json

    def show(text=""):
        if watched:
            print(f"\r\x1b[K{text}", end="", file=sys.stderr, flush=True)

    def suspected(line, reason, text):
        word.doing = f"no proof yet for line {line}, {text}; still searching"
        width = shutil.get_terminal_size().columns - 1
        show(f"no proof yet for line {line}: {text}; still searching ..."[:width])

    def heard(seconds):
        word.doing = f"the prover has a proof ({seconds:.1f} s), the checker reads it"
        show(f"{word.doing} ...")

    session.compiler.early = suspected
    session.heard = heard
    session.without = args.without
    extra, idle = (b"", []) if args.pages or args.focus else session.lemmas(source, used)
    alone = set() if args.pages else set(args.declared.lemmas)
    only = bool(idle) and names == [None] and not own
    for name in [] if only else names:
        label = name or next(iter(contracts), args.file.stem)
        word.start_of(label)
        show(f"{label} ...")
        try:
            if args.pages:
                chosen = session.choose(hollow(known[label], args.pages[label]), label, used)
            elif name:
                chosen = session.choose(source, name, used, focus=args.focus)
            else:
                chosen = source
            declared = args.declared if not args.pages and chosen == source else listed(args, chosen, used, session)
            helpers = within(declared, own)
            reached.update(helpers)
            if name in alone:
                helpers = declared.lemmas
            helpers = [each for each in helpers if each != label]
            image = args.images.get(label)
            if isinstance(image, Told):
                raise Rejected(str(image))
            if args.write_contract:
                contract = written(args, chosen, label)
            args.beside = None
            if args.object:
                receipt, contract, given = from_object(args, session, chosen, label, known[label], image, client)
            elif args.code:
                receipt, contract, given = adopted(args, session, chosen, label, known[label], image, client)
            else:
                if contract and law and law.macos:
                    contract = law.page({}).encode()
                receipt = session.check(chosen, image, args.out, interface=contract, compact=bool(contract and args.out))
            if args.write_contract:
                if save is None:
                    save_contract(args.write_contract, contract)
                else:
                    save(contract)
            show()
        except Rejected as e:
            show()
            failed += 1
            text, where = shorten(e, args.verbose), {}
            reason = str(e)
            if args.object and args.pages and (issue := filter_issue(e, args.selection)):
                text = reason = shorten(Rejected(issue, e.inner), args.verbose)
            if args.code:
                text, where = differing(args.code, label, text, bool(args.pages))
            reports.append({"function": label, "proved": False, "reason": reason} | where)
            if not args.json:
                print(f"{label}: not proved", flush=True)
                print(indent(text if e.internal or args.pages else text + holder(args.file, source.decode(), text, name, args.declared)), flush=True)
            continue
        rows = session.found if args.found else []
        kinds = (sort_of(text) for _, _, text in rows)
        more = {"found": [{"line": row[0], "function": row[1], kind: row[2]} for kind, row in zip(kinds, rows)]} if args.found else {}
        if name in alone or name and not args.pages and not known[name].public:
            kind = {"lemma": True} if name in alone else {"private": True}
            reports.append({"function": name, "proved": True} | kind | {"with": helpers} | more)
            if not args.json:
                print(f"{name}: proved ({receipt['TotalMs'] / 1000:.1f} s)", flush=True)
                together(helpers, args.verbose)
                discovered(rows)
            continue
        reports.append({"function": label, "proved": True, "with": helpers, "receipt": receipt} | more)
        if not args.json:
            seconds = receipt["TotalMs"] / 1000
            whose = f" from {args.code}" if args.code else ""
            print(f"{label}: proved, {size(receipt['Bytes'])} of machine code{whose} ({seconds:.1f} s)", flush=True)
            print(f"  image {receipt['Image']}", flush=True)
            if selection := receipt.get("Selection"):
                same = selection["InitialImage"] == selection["Image"]
                change = "kept the same machine code" if same else "selected different machine code"
                if reason := selection.get("Reason"):
                    place = reason if args.verbose else reason.partition(":")[0]
                    print(f"  The initial search stopped at {place}.")
                print(f"  The proof retry {change}. Reproduce with --without {selection['Without']}.")
            together(helpers, args.verbose)
            discovered(rows)
            if args.python:
                print("  both checkers accepted the proof, the one in Go and the one in Python", flush=True)
            page = args.contract or args.write_contract
            told = given if args.code else law if client else contracts.get(label)
            if args.write_contract and not args.code:
                told = next(iter(functions(contract.decode()).values()), None)
            if told and not args.code:
                told = everywhere(told)
            if told:
                print(indent(told.told(args.verbose, STACK if page or args.code else None, beside=args.code and args.beside)), flush=True)
            if args.code and args.beside:
                print(indent(surrounded(args.beside)), flush=True)
    if not args.json and any("private" in r for r in reports):
        print("A private function keeps its contract, but no claim names it: write 'pub fn' to hand its proof on.")
    if not args.json:
        told = [contracts[r["function"]] for r in reports if "receipt" in r and r["function"] in contracts]
        for text in dict.fromkeys(each.valid for each in told if each.slices):
            print(text)
    if idle and (args.lemmas or only):
        try:
            session.check(extra)
            print(f"lemmas: proved ({', '.join(idle)})", file=sys.stderr)
        except Rejected as e:
            failed += 1
            print(f"lemmas: not proved\n{indent(shorten(e, args.verbose))}", file=sys.stderr)
    elif idle and not alone & set(names):
        print(f"note: no function uses these lemmas, so they are not proved: {', '.join(idle)}. Use --lemmas", file=sys.stderr)
    missed = [name for name in own if name not in reached]
    if missed and not args.function:
        print(f"note: not checked, because no public function calls them: {', '.join(missed)}", file=sys.stderr)
    for name in args.pages:
        for h, g in contracts[name].near if name in names and not failed else ():
            print(f"note: the contract of '{name}' asks that {h} and {g} do not overlap. C allows more unless its documents forbid it: write 'same or apart {h}, {g}' if the caller may pass the same memory", file=sys.stderr)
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


def build_object(files, name, system, out, checks, without="", facts=False, isolate=()):
    with tempfile.TemporaryDirectory() as folder:
        folder = Path(folder)
        chosen = folder / "chosen.pel"
        chosen.write_bytes(files.entry(InstalledCompiler(BIN / "pel-core", folder), name))
        if isolate:
            command = [BIN / "pel-core", "compile-library", chosen, folder, system, *isolate]
            subprocess.run(command, check=True, capture_output=True)
            print(f"image {digest((folder / 'body.bin').read_bytes())}, no proof checked")
            if facts:
                program.shown(folder / "facts.txt")
        elif checks:
            command = [BIN / "pel-core", f"compile-{checks}", chosen, folder]
            subprocess.run(command, check=True, capture_output=True)
        else:
            print(compiled(BIN / "pel-core", chosen, folder, without))
            if facts:
                program.shown(folder / "facts.txt")
        with (folder / "body.bin").open("rb") as body:
            command = [BIN / "pel-receive", "--object", system, name]
            out.write_bytes(subprocess.run(command, stdin=body, check=True, capture_output=True).stdout)
        return (folder / "checks.txt").read_text() if checks else ""


def make(args, name, out, say=None, report=None):
    try:
        found = program.build(
            args.file, name, args.system, out, rooms(args.room), args.checks, True, say,
            getattr(args, "without", ""), getattr(args, "facts", False), report=report,
            isolate=getattr(args, "isolate", ()), fixed_start=getattr(args, "fixed_start", False),
        )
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


def library_entry(args, files=None):
    if files is not None and args.function:
        contracts = contracts_of(files, private=True)
        name = args.function
        if name not in contracts:
            raise Told(f"{args.file} has no function '{name}' with a separate body")
    else:
        contracts = told_by(args.file) if files is None else contracts_of(files)
        name = picked(args, list(contracts), "build --library")
    if contracts[name].threaded:
        raise Told("a function taking '&mut Threads' needs the thread launcher, build a program without --library")
    return contracts, name


def library(args):
    if args.room:
        raise Told("--room is for programs, a library gets its buffers from the caller")
    files = sources(args.file, args.system, read=read)
    contracts, name = library_entry(args, files)
    if args.isolate and contracts[name].acts:
        raise Told("--isolate with io needs an ordinary executable build without --library")
    out = args.out or Path(name + ".o")
    head = out.with_suffix(".h")
    if head == out:
        raise Told("the header gets the ending .h, choose another name with --out")
    plan = None
    if args.infer_stack:
        import stack_plan
        plan = stack_plan.infer(BIN / "pel-core", files, name, args.without)
    try:
        header = everywhere(plan.contract if plan else contracts[name]).header()
    except KeyError as error:
        if head.exists() or head.is_symlink():
            raise Told(f"cannot generate an ABI-compatible declaration for {name} beside the existing C header {head}, choose a new output path") from None
        header, missing = None, error.args[0]
    if plan:
        stack_plan.library(BIN, args, files, name, out, plan, header)
        if args.facts:
            program.show_facts(plan.facts.decode())
    else:
        found = build_object(files, name, args.system, out, args.checks, args.without, args.facts, args.isolate)
        if found:
            program.told(found)
    print(f"wrote the object file {out}")
    if header is None:
        print(f"wrote no C header: the type {missing} has no form in C")
    else:
        if not plan:
            head.write_text(header)
        print(f"wrote the C header {head}")
    if args.checks:
        print(f"link it with {ROOT / 'core/checks.c'}")
    return name


def body(source, how, folder):
    chosen = folder / "variant.pel"
    chosen.write_bytes(source)
    done = subprocess.run([BIN / "pel-core", how, chosen, folder], capture_output=True, text=True, env=switches.environment(BIN))
    if done.returncode:
        raise Told(done.stderr.strip())
    return (folder / "body.bin").read_bytes()


def quickest(args):
    if args.checks or args.room or args.system != SYSTEM:
        raise Told("--fastest measures the code on this machine, without --checks, --room and --system")
    contracts, name = library_entry(args)
    out = args.out or Path(name + ".o")
    if out.suffix != ".o":
        raise Told("with --fastest the name of the object file ends in .o")
    page, bundle, note = out.with_suffix(".peli"), out.with_suffix(".proof"), out.with_suffix(".chosen")
    if bundle.exists():
        raise Told(f"{bundle} exists, remove it or choose another name with --out")
    files = [args.file, *args.variant]
    texts = [read(path) for file in files for path in (file, *used_files(file, SYSTEM))]
    inputs = fastest.packed(args.fastest, contracts[name].parameters)
    key = fastest.key(texts, inputs, SYSTEM)
    with Session(BIN, ROOT / "prover/theories") as session, tempfile.TemporaryDirectory() as folder:
        folder = Path(folder)
        sources = {Path(file).name: session.choose(read(file), name, imports(file)) for file in files}
        if len(sources) != len(files):
            raise Told("the files need different names")
        usual = sources[args.file.name]
        contract = functions(usual.decode(), private=True)[name].page().encode()
        before = json.loads(note.read_text()) if note.exists() else {}
        if before.get("key") == key:
            tried = [before]
            print(f"{note} names the code for these sources and inputs: {before['name']}")
        else:
            made = {}
            for variant in fastest.variants(files, switches.names(BIN)):
                with fastest.setting(variant["off"]):
                    made.setdefault(body(sources[variant["file"]], "compile", folder), variant)
            images = list(made)
            frame = fastest.Frame(folder, BIN / "pel-receive", SYSTEM, inputs)
            times = fastest.measure(frame, images, body(usual, "compile-checked", folder))
            first, shares = fastest.order(times)
            tried = [made[images[k]] | {"image": digest(images[k]), "times": times[k], "usual": times[0]} for k in first]
            print(f"{name}: measured {len(times)} codes")
            for k in sorted(shares, key=shares.get):
                print(f"  {shares[k]:.2f} of the usual time, {size(len(images[k]))}: {made[images[k]]['name']}")
        for variant in tried:
            with fastest.setting(variant["off"]):
                try:
                    receipt = session.check(sources[variant["file"]], None, bundle, interface=declare([], contract), compact=True)
                except Rejected as e:
                    print(f"  no proof: {variant['name']}: {shorten(e, False).splitlines()[0]}")
                    continue
            if receipt["Image"] == variant["image"]:
                break
            shutil.rmtree(bundle)
            print(f"  the proved code is not the measured one: {variant['name']}")
        else:
            raise Refused(f"none of these codes of {name} has a proof" + (f", remove {note} to measure again" if tried == [before] else ""))
        page.write_bytes(contract)
        note.write_text(json.dumps(variant | {"key": key}, indent=2) + "\n")
        command = [BIN / "pel-receive", "--object", SYSTEM, name]
        out.write_bytes(subprocess.run(command, input=(bundle / "body.bin").read_bytes(), check=True, capture_output=True).stdout)
        out.with_suffix(".h").write_text(everywhere(contracts[name]).header())
    print(f"chosen and proved: {variant['name']}")
    print(f"wrote {out}, {out.with_suffix('.h')}, {page} and {bundle}, check them with: pel verify {bundle} {page}")
    return 0


def implement(args):
    if not args.library or args.contract.suffix != ".peli":
        raise Told("use --contract FILE.peli with --library and an implementation")
    if args.function or args.variant or args.fastest or args.obligations or args.without or args.room or args.facts or args.checks:
        raise Told("use a single selected contract, optionally with --out, --system and --assume-inputs")
    return application.library(args, read(args.file), read(args.contract))


def watch_program(args):
    ready()
    allowed = {"command", "work", "file", "function", "system", "out", "room", "isolate", "watch", "without", "facts", "prove", "json"}
    for key, value in vars(args).items():
        if key not in allowed and value:
            raise Told(f"use --{key.replace('_', '-')} without --watch on this program")
    name = args.function or picked(args, programs(args.file, args.system), "build")
    out = args.out or Path(args.function or args.file.stem)
    reserved = [BIN / tool for tool in TOOLS]

    known = {}

    def current():
        nonlocal known
        previous, seen = known, {}

        def imports(text):
            result = previous.get(text)
            if result is None:
                result = module_names(text)
            seen[text] = result
            return result

        try:
            result = sources(args.file, args.system, names=imports)
        except (OSError, UnicodeDecodeError) as error:
            return str(error)
        known = seen
        return result

    proofs = contextlib.nullcontext()
    if args.prove:
        import edits
        names = [n for n in args.isolate if not n.startswith("@")]
        if len(set(names)) != len(names) or any(not n.isascii() or not n.isidentifier() for n in names):
            raise Told("choose distinct function names for --isolate")
        worker = edits.Checks if names else edits.RetainedChecks
        proofs = worker(BIN, name, names, out, current, args.json)

    def update(inputs, offer):
        if isinstance(inputs, str):
            raise Rejected(inputs)
        paths = [args.file, *(path for path, _ in inputs.modules)]
        application.protect([out], [*paths, *reserved], args.file, paths)
        with tempfile.TemporaryDirectory() as folder:
            folder = Path(folder)
            (folder / "bin").mkdir()
            staged = folder / "bin" / out.name
            facts, reused, total = builder.build(inputs, folder, staged, out.parent == Path("."), offer)
            if inputs != current():
                return None
            application.protect([out], [*paths, *reserved], args.file, paths)
            application.install(staged, out)
            if args.facts:
                program.show_facts(facts.decode())
            line = f"wrote {out}, reused {reused} of {total} functions, machine obligations open"
            return line, staged.read_bytes() if args.prove else None, reused, total

    try:
        session = program.Builder(name, args.system, rooms(args.room), args.without, args.isolate)
        with session as builder, contextlib.closing(Activity()) as changes, proofs as checks:
            last = None
            while True:
                inputs = current()
                if inputs == last:
                    changes.pause()
                    continue
                paths = [args.file]
                if not isinstance(inputs, str):
                    paths.extend(p for p, _ in inputs.modules)
                changes.follow(b"\0".join(os.fsencode(path.resolve()) for path in paths))
                offer = checks.begin(inputs) if checks else None
                try:
                    status = update(inputs, offer)
                except (application.Usage, BrokenPipeError):
                    raise
                except (Rejected, ValueError, OSError, subprocess.CalledProcessError) as error:
                    status = (f"could not build {name}: {error}",)
                if status is None or inputs != current():
                    if checks:
                        checks.finish(None)
                    last = None
                    continue
                if checks:
                    checks.finish(*status)
                else:
                    print(status[0], flush=True)
                last = inputs
                print("waiting for a change, Ctrl-C ends", file=sys.stderr, flush=True)
    except (RuntimeError, BrokenPipeError) as error:
        raise Told(f"the compiler stopped, restart this build ({error})") from None
    except KeyboardInterrupt:
        return 0


def build(args):
    ready()
    if args.contract:
        return implement(args)
    if args.assume_inputs:
        raise Told("--assume-inputs requires --contract")
    if args.obligations and (args.library or args.fastest):
        raise Told("--obligations is for executable builds, without --library or --fastest")
    if args.variant and not args.fastest:
        raise Told("--variant belongs to --fastest")
    if args.fastest:
        if not args.library:
            raise Told("--fastest takes a function for other languages: add --library")
        return quickest(args)
    if args.library:
        name = library(args)
    else:
        able = program_entries(args.file, args.system)
        name = picked(args, list(able), "build")
        if name not in able:
            raise Told(f"{name} is not a program: it has no '-> usize with io'")
        out = args.out or Path(args.function or args.file.stem)
        if out.is_dir():
            raise Told(f"{out} is a folder, choose another name with --out")
        if out.exists() and out.samefile(args.file):
            raise Told(f"{out} is the source, choose another name with --out")
        if args.obligations:
            try:
                with obligations.stage(program.TOOL, args.file, name, args.system, out, args.obligations) as (report, binary):
                    make(args, name, binary, report=report)
            except ValueError as e:
                raise Told(str(e)) from None
            count = len(report.functions)
            print(f"image {digest(report.body)}")
            print(f"wrote open obligations for {count} function{'s' if count != 1 else ''} to {args.obligations}")
        else:
            make(args, name, out, print)
        print(f"wrote the program {out}")
        if args.isolate == ["@*"]:
            words = ["pel", "check", str(args.file), "--retained", name, "--program", str(out)]
            print(f"check the labeled helpers with {shlex.join(words)}")
            if not args.fixed_start:
                return 0
            print("the helper checks leave program entry open")
        if args.fixed_start or (able[name] and not args.isolate):
            words = ["pel", "check", str(args.file), name, "--process", "--program", str(out)]
            print(f"check the Linux entry and exit request with {shlex.join(words)}")
            print("for a stream, add --prefixes to check each request without requiring termination")
            return 0
    if args.library and args.isolate:
        helpers = " ".join(f"--isolate {n}" for n in args.isolate)
        print(f"check this object with pel check {args.file} {name} --definition {helpers} --object {args.out or name + '.o'}")
    else:
        request = (args.out or Path(name + ".o")).with_suffix(".stack.pel") if args.infer_stack else args.file
        print(f"this proves nothing, for a proof: pel check {request} {name}")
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


def linked(args, whole, code):
    """The constants that a claim names, compared with those of the program."""
    file = args.bundle / BESIDE
    for contract in told_by(args.file).values():
        contract.sure()
    if not file.is_file():
        return None
    try:
        said = json.loads(read(file))
        page, held = said["page"], [(int(far), str(own), None, bytes.fromhex(value)) for far, own, value in said["constants"]]
        good = (page is None or type(page) is int and 0 <= page < 4096) and held and all(0 <= far < 1 << 64 and own.isidentifier() and value for far, own, _, value in held)
    except (ValueError, KeyError, TypeError):
        good = False
    if not good:
        raise Told(f"{file} is damaged")
    if not args.program:
        raise Told(f"the proved code uses constants outside of itself ({', '.join(own for _, own, _, _ in held)}), so the claim holds only in a file that has them: give it with --program")
    try:
        data = objects.native(whole)
    except objects.Unread as e:
        raise Rejected(f"{args.program}: {e}") from None
    if data.count(code) != 1:
        raise Rejected(f"{args.program} {'contains the proved code more than once' if code in data else 'does not contain the proved code'}")
    try:
        if not objects.linked(data):
            raise Told(f"{args.program} is not linked yet, so the constants of the proved code have no place: give the library or the program")
        at = objects.address(data, data.index(code))
        if page is not None and at % 4096 != page:
            raise Rejected(f"in {args.program} the proved code lies at another place of its page than in the claim ({at % 4096} for {page}): prove the code of this file with --code {args.program}")
        for far, own, _, value in held:
            if objects.held(data, (at + far) % (1 << 64), len(value)) != value:
                raise Rejected(f"in {args.program} the constant '{own}' of the proved code has another place or other bytes than in the claim: prove the code of this file with --code {args.program}")
    except objects.Unread as e:
        raise Rejected(f"{args.program}: {e}") from None
    except (struct.error, IndexError):
        raise Rejected(f"{args.program}: the file is damaged") from None
    return page, held


def located(path, data, name, image):
    try:
        return component.match(data, name, image, prefix=True)
    except Rejected as error:
        if data.startswith(objects.MACHO) and len(data) >= 32 and struct.unpack_from("<I", data, 12)[0] in (1, 6, 8):
            return None
        try:
            at, actual = component.extract(data, name, True, mirrors=data.startswith(objects.ELF))
        except Rejected:
            pass
        else:
            if not data.startswith(image, at):
                raise Rejected(f"a function '{name}' in {path} is other code than the proved one") from None
            if len(actual) < len(image):
                raise
        try:
            locations.check(data, name, image)
        except (ValueError, struct.error) as e:
            if str(e) == "missing or ambiguous linked symbol" and isinstance(error, component.MissingSymbol):
                return False
            if str(e) in ("expected one ELF symbol table", "expected an unstripped Mach-O executable"):
                return None
        raise


@contextlib.contextmanager
def placement(path, whole, name, image, macos):
    if path is None:
        yield None, None
        return
    at = whole.find(image)
    if at < 0:
        raise Rejected(f"{path} does not contain the proved code")
    if whole.find(image, at + 1) >= 0:
        raise Rejected(f"{path} contains the proved code more than once")
    try:
        native = objects.native(whole)
    except objects.Unread as e:
        raise Rejected(f"{path}: {e}") from None
    if macos and not native.startswith(objects.MACHO):
        raise Rejected(f"the claim holds for macOS only, and {path} is no program for macOS")
    universal = whole.startswith(objects.FAT)
    if universal and image not in native:
        raise Rejected(f"the ARM64 part of {path} does not contain the proved code")
    site = located(path, native, name, image) if name else None
    if not site:
        site = dict(name=None, at=at, bytes=len(image), sha256=digest(whole), coverage="occurrence",
                    symbols="unavailable" if site is None else "missing")
    elif universal:
        site.update(slice_at=site["at"], container=digest(whole), at=at)
    site["path"] = str(path)
    if not site["name"] or site.get("placement") == "local":
        yield site, None
    elif not universal:
        yield site, path
    else:
        with tempfile.TemporaryDirectory() as folder:
            part = Path(folder) / path.name
            part.write_bytes(native)
            yield site, part
    if read(path) != whole:
        raise Told(f"{path} changed while it was read")


def submitted(args, name=None, program=None):
    if args.file.suffix != ".peli" or args.image or args.records:
        raise Told(f"{args.bundle} was not made by 'pel check': it takes a contract file (.peli) and neither --image nor --records")
    if any(contract.stack != "0" for contract in told_by(args.file).values()):
        raise Told(f"write 'stack 0' in {args.file}: a proof from other tools is only taken for code that leaves the stack alone")
    accept = BIN / "pel-accept"
    with tempfile.TemporaryDirectory() as folder:
        claim = Path(folder) / "claim"
        made = subprocess.run([sys.executable, "-IB", ROOT / "core/offer.py", "claim", args.file, claim, "--bin", BIN], capture_output=True, text=True)
        if made.returncode:
            raise Told((made.stderr.strip().splitlines() or ["cannot read the contract"])[-1])
        pin = json.loads(subprocess.run([accept, "--identify", claim], capture_output=True, check=True).stdout)["Claim"]
        tools = [[accept]] + [[sys.executable, "-IB", ROOT / "core/check/submission.py"]] * args.python
        for tool in tools:
            linked = ["--linked", program, name] if name else []
            done = subprocess.run([*tool, "--still", "--verify", claim, pin, args.bundle, *linked], capture_output=True, text=True)
            said = json.loads(done.stdout) if done.returncode == 0 else {}
            if not said.get("Accepted"):
                told = (done.stderr or done.stdout).strip()
                found = re.search(r"the word at byte \d+ .*", told)
                reason = f"{found[0]}: {BREAKS}" if found else "the proof does not prove this contract, or it is damaged"
                raise Rejected(reason, told)
    return said


def either(session, given, chosen, found):
    texts = [chosen.page({}), *map(chosen.page, chosen.guesses)]
    for text in texts:
        try:
            given["interface"] = beside(text.encode(), chosen.name, found) if found else text.encode()
            return session.receive(**given), functions(text)[chosen.name]
        except Rejected:
            if text == texts[-1]:
                raise


def verify_group(args):
    files = [args.file, *map(Path, args.more)]
    if not args.object or not args.program or args.image or any(f.suffix != ".peli" for f in files):
        raise Told("multiple declarations need .peli files, --object and --program, without --image")
    data, program = read(args.object), read(args.program)
    checker = ROOT / "hol/check.py" if args.python else None
    native = proved_native(BIN) if args.records else None
    with Session(BIN, ROOT / "prover/theories", checker, native, group=True) as session:
        try:
            reports = component.receive_group(session, args.bundle, files, data, program)
        except Rejected as error:
            raise Told(str(error)) from None
    accepted = all(row["component"]["accepted"] for row in reports)
    if args.json:
        print(json.dumps({"scope": "components", "program_status": "open",
                          "accepted": accepted, "components": reports}, indent=2))
    else:
        for report in reports:
            result = report["component"]
            if result["accepted"]:
                verified_component(args, result, report["file"])
            else:
                print(f"refused {report['file']}: {result['reason']}")
        print("the rest of the program remains open")
    return 0 if accepted else 1


def verified_component(args, result, file):
    body = result["object"]
    print(f"verified {body['name']} in {args.object}, all {body['bytes']} bytes, against {file}")
    if args.program:
        site = result["program"]
        print(f"the same instructions occupy byte offset {site['at']} in {args.program}")
        component.show_padding(site)


def verify_component(args):
    if args.function or args.file.suffix != ".peli" or args.image:
        raise Told("--object needs one .peli file without --image or a separate function name")
    with Session(BIN, ROOT / "prover/theories", ROOT / "hol/check.py" if args.python else None, proved_native(BIN) if args.records else None) as session:
        try:
            text = read(args.file)
            result = component.receive(session, args.bundle, text, read(args.object), read(args.program) if args.program else None)
        except (Rejected, Unsaid) as error:
            reason = shorten(error, args.verbose) if isinstance(error, Rejected) else str(error)
            if str(error) == DAMAGED:
                reason += declaration_hint(args.bundle, text)
                command = shlex.join(["pel", "check", str(args.file), "--object", str(args.object), "--out", "NEW-PROOF"])
                reason += (
                    "\nA proof step can also fail if the proof uses a different machine model."
                    "\nCheck your declaration and object. To regenerate the proof with the intended toolchain, run"
                    f"\n  {command}"
                )
            if args.json:
                print(json.dumps({"accepted": False, "reason": reason}, indent=2))
            else:
                print(f"refused: {reason}")
            return 1
    if args.json:
        if args.program:
            result.update(scope="component", program_status="open")
        print(json.dumps(result, indent=2))
    else:
        verified_component(args, result, args.file)
        if args.program:
            print("the claim covers this function only")
    return 0


def watched_executable(args):
    if (not args.program or args.file.suffix != ".pel" or len(args.more) != 1
            or args.object or args.records or args.image or (args.bundle / "000.holproof").exists()):
        raise Told("--watch needs verify BUNDLE FILE.pel FUNCTION --program EXECUTABLE")
    name = args.more[0]

    def current():
        try:
            return sources(args.file), args.program.read_bytes()
        except (OSError, UnicodeDecodeError) as error:
            return str(error)

    checker = ROOT / "hol/check.py" if args.python else None
    with Session(BIN, ROOT / "prover/theories", checker) as session, contextlib.closing(Activity()) as changes:
        with session.pinned_source(args.bundle) as (image, place):
            last = previous = None
            while True:
                inputs = current()
                if inputs == last:
                    changes.pause()
                    continue
                report = {"scope": "component", "symbol": name, "program_status": "open", "pinned_image": digest(image)}
                paths = [args.file, args.program]
                try:
                    if isinstance(inputs, str):
                        raise Rejected(inputs)
                    files, program_data = inputs
                    paths.extend(path for path, _ in files.modules)
                    report["inputs"] = {str(args.file): digest(files.source), str(args.program): digest(program_data),
                                        **{str(path): digest(data) for path, data in files.modules}}
                    session.observe()
                    if files != previous:
                        if name not in public_names(files.source):
                            raise Rejected(f"expected a public function '{name}' in {args.file}")
                        selected = session.choose(files.source, name, files.imports())
                        previous = files
                    built = component.match(program_data, name, image)
                    receipt = place(selected, program_data, name)
                    component.confirm(receipt, built)
                    if not receipt["OK"] or receipt.get("Input") != digest(selected) or receipt.get("Image") != digest(image):
                        raise Rejected("the receipt does not match the selected source and image")
                    report.update(accepted=True, receipt=receipt, program=built)
                except (Rejected, Unsaid) as error:
                    report.update(accepted=False, reason=str(error))
                changes.follow(b"\0".join(os.fsencode(path.resolve()) for path in paths))
                if inputs != current():
                    last = None
                    continue
                if args.json:
                    print(json.dumps(report), flush=True)
                elif report["accepted"]:
                    print(f"accepted '{name}' at byte {built['at']} of {args.program}, "
                          f"{receipt['Replayed']} steps replayed, program proof open", flush=True)
                    component.show_padding(built)
                else:
                    print(f"refused '{name}': {report['reason']}", flush=True)
                last = inputs
                print("waiting for a change, Ctrl-C ends", file=sys.stderr, flush=True)


def definition(args):
    import definitions
    ready()
    if args.command == "define":
        return definitions.inspect(BIN, args)

    def run():
        if args.calls:
            import call_plan
            return call_plan.run(BIN, args)
        return definitions.run(BIN, args, save_contract)

    if args.command == "check":
        if args.watch:
            with contextlib.suppress(KeyboardInterrupt):
                return run()
            return 0
        seconds = 3600 if args.seconds is None else args.seconds
        if seconds < 0:
            raise Told("--seconds takes a number from 0 on")
        with limited(seconds, args.file, progress=not args.json) as word:
            if args.calls:
                word.doing = "checking calls"
            return run()
    return run()


def composed(args):
    import composition
    ready()
    return composition.run(BIN, args)


def verify(args):
    if args.convention:
        return composed(args)
    ready()
    if args.watch:
        with contextlib.suppress(KeyboardInterrupt):
            watched_executable(args)
        return 0
    if args.file.suffix == ".peli" and args.more:
        return verify_group(args)
    if len(args.more) > 1:
        raise Told("choose one function when checking a source file")
    args.function = args.more[0] if args.more else None
    if args.object:
        return verify_component(args)
    if not (args.bundle / "body.bin").is_file():
        if (args.bundle / "submission" / "body.bin").is_file():
            raise Told("to verify a linked call, supply a .peli declaration, --through HELPER and --program FILE")
        raise Told(f"{args.bundle} is not a bundle, 'pel check FILE FUNCTION --out BUNDLE' makes one")
    text = read(args.file)
    contract = args.file.suffix == ".peli"
    source = None if contract else text
    interface = declare([], text) if contract else None
    image = read(args.image) if args.image else None
    name = None
    with Session(BIN, ROOT / "prover/theories", ROOT / "hol/check.py" if args.python else None, proved_native(BIN) if args.records else None) as session:
        if source is not None and public(args.file):
            names = list(public(args.file))
            name = picked(args, names, "verify BUNDLE")
            source = session.choose(source, name, imports(args.file))
        known = told_by(args.file)
        own = name or next(iter(known), None)
        chosen = known.get(own)
        if chosen and not args.json:
            chosen.sure()
        code = args.image or args.bundle / "body.bin"
        data = read(code) if image is None else image
        moved = still.moved(data)
        package = (args.bundle / "000.holproof").is_file()
        whole = read(args.program) if args.program else None
        try:
            outside = linked(args, whole, data) if contract else None
            interface = beside(interface, own, outside) if outside else interface
            given = {"source": source, "bundle": args.bundle, "image": image, "interface": interface}
            if contract and chosen and chosen.stack == "0" and moved:
                raise Rejected(f"{moved}: {BREAKS}")
            with placement(args.program, whole, own, data, chosen and chosen.macos) as (built, program):
                if program:
                    given["linked"] = (program, own)
                if package:
                    receipt = submitted(args, own if program else None, program)
                elif contract and chosen and chosen.macos:
                    receipt, chosen = either(session, given, chosen, outside)
                else:
                    receipt = session.receive(**given)
                if program:
                    component.confirm(receipt, built)
        except Rejected as e:
            if not args.json:
                print(f"refused: {args.bundle} does not prove {args.file}")
                print(indent(shorten(e, args.verbose)))
                return 1
            print(json.dumps({"accepted": False, "reason": str(e)}, indent=2))
            return 1
        if digest(data) != receipt["Image"]:
            raise Told(f"{code} changed while it was read")
    if args.json:
        more = {"constants": [{"name": own, "distance": far, "bytes": value.hex()} for far, own, _, value in outside[1]]} | ({"page": outside[0]} if outside[0] is not None else {}) if outside else {}
        result = {"accepted": True, **more, "receipt": receipt}
        if chosen and chosen.macos:
            result["macos"] = chosen.macos
        if built:
            result.update(scope="component", program_status="open", program=built)
        print(json.dumps(result, indent=2))
        return 0
    print(f"accepted: {code}, {size(receipt['Bytes'])}, SHA-256 {receipt['Image']}")
    if args.python:
        print("  both checkers accepted the proof, the one in Go and the one in Python")
    if args.records:
        print("  the checker written in Pel accepted it too")
    if chosen:
        print(indent(chosen.told(args.verbose, STACK if contract else None, moved, outside)))
        print("".join(f"  For a caller in C: {text}\n" for text in chosen.places()), end="")
        if chosen.slices:
            print(chosen.valid)
    if outside:
        print(indent(surrounded(outside)))
    if built:
        if "behind" in built:
            print(f"the function '{own}' in {args.program} begins with this code, at byte {built['at']}")
            print(f"  until it returns, a call of '{own}' that keeps the conditions of the claim runs only this code; the {size(built['behind'])} behind it are not proved")
            if built["placement"] == "local":
                print("  Pel checked the ELF symbol locally. The receipt covers the proved bytes alone.")
            component.show_padding(built)
        elif built.get("padding"):
            print(f"the proved code of '{own}' in {args.program} starts at byte {built['at']}")
            component.show_padding(built)
        elif built["name"]:
            print(f"the function '{own}' in {args.program} is exactly this code, at byte {built['at']}")
        else:
            print(f"{args.program} contains exactly this code, once, at byte {built['at']}")
            reason = "names are only looked up in executables with a symbol table" if built["symbols"] == "unavailable" else f"no function there has the name '{own}'"
            print(f"  {reason}, so it is not said which function this is")
        if "slice_at" in built:
            print(f"  the linked receipt covers the ARM64 part, with the code at byte {built['slice_at']} of that part")
        print("  the rest of the file, with the code that starts the program, is not proved")
    return 0


def specialization_option(p):
    p.add_argument("--specialize", action="append", default=[], metavar="NAME=NUMBER",
                   help="fix an unsigned predicate input or field for an instruction range, repeat for more inputs")


def inspection_options(p):
    specialization_option(p)
    cli.call_option(p)
    p.add_argument("--through", type=application.canonical_name, metavar="HELPER", help="use the linked caller and its helper when proposing a result")
    p.set_defaults(link=(), host=())
    p.add_argument("--exact-result", action="store_true", help="include the result derived from a function in a program with fn main()")
    p.add_argument("--without-search", action="store_true", help="inspect the program object built without optimization search")


def parser(argv=()):
    top, command = cli.command_parser(argv)
    p = command("define", definition, "Show a proposed project contract or a standalone definition.", [
        "pel define examples/records delimiter --exact-result",
        "pel define examples/phnum phnum --through count_offset",
        "pel define core/examples/advance.pel advance",
        "pel define core/examples/advance.pel advance --executable",
        "pel define core/examples/advance.pel advance --example sent=7 total=20 written=3",
        "pel define core/examples/advance.pel advance --sample 32",
        "pel define core/examples/advance.pel advance --suggest-requires",
        "pel define examples/location/reference/steps.pel --equations",
    ])
    p.add_argument("file", type=Path)
    p.add_argument("function", type=application.canonical_name, nargs="*", metavar="NAME")
    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--executable", action="store_true", help="print an executable Pel model of the result and its definedness")
    mode.add_argument("--example", nargs="*", metavar="NAME=VALUE",
                      help="try supplied inputs or the source example on the guarded definition")
    mode.add_argument("--sample", metavar="N", help="try up to N deterministic examples (1 to 256)")
    mode.add_argument("--equations", action="store_true", help="propose input bounds and result equations for a read-only calculation")
    mode.add_argument("--suggest-requires", action="store_true", help="suggest additional input bounds for review without editing the source")
    p.add_argument("--json", action="store_true", help="show a project proposal or suggested edits as JSON")
    p.set_defaults(watch=False)
    inspection_options(p)

    p = command("compose", composed, "Prove callers and a replaceable implementation as a single ARM64 function.", [
        "pel compose core/examples/read_value/main.pel --callee core/examples/copy_bytes/interface.peli core/examples/copy_bytes.pel -o read",
        "pel verify read/package core/examples/read_value/interface.peli --caller --object read/component.o",
    ])
    p.add_argument("callers", nargs="+", type=Path, metavar="CALLER.pel", help="one to eight callers, from the innermost to the public entry")
    p.add_argument("--callee", type=Path, nargs=2, required=True, metavar=("FILE.peli", "SOURCE_OR_PACKAGE"), help="helper declaration and a Pel source or submission directory")
    p.add_argument("--reuse", type=Path, metavar="BUILD", help="reuse caller proofs from a previous composition with the same callers and helper declaration")
    p.add_argument("-o", "--out", type=Path, required=True, metavar="DIR", help="write a new build including the proof package and linkable object")
    p.add_argument("--system", choices=["linux", "macos"], default=SYSTEM, help="object format for the target")
    p.add_argument("--python", action="store_true", help="also replay the final submission with the Python checker")
    p.add_argument("--json", action="store_true")

    cli.program_options(command)

    p = command("goals", show_goals, "List open obligations for a project symbol or search one standalone function. " + goals.SCOPE, [
        "pel goals examples/size_diff difference",
        "pel goals core/examples/find_from.pel find_from --json",
        "pel goals core/examples/copy_bytes.pel copy_bytes --watch",
    ])
    p.add_argument("file", type=Path)
    p.add_argument("function", type=application.canonical_name)
    p.add_argument("--watch", action="store_true", help="repeat after edits to the source or an import")
    p.add_argument("--seconds", type=float, metavar="N", help="stop each standalone search after N seconds, 10 by default, 0 for no deadline")
    inspection_options(p)
    p.add_argument("--json", action="store_true", help="report open obligations or gaps and input hashes as JSON")

    p = command("sites", sites, "Find possible instruction ranges for a leaf, a result expression or a loop. Review each mapping before proving it.", [
        "pel build examples/size_diff -o report",
        "pel sites examples/size_diff/difference.peli --program report --out matches",
        "pel check examples/size_diff/difference.peli --program report --site matches/0.json --out proof",
        "pel build examples/location -o locations",
        "pel sites examples/location after --program locations --out searches",
        "pel sites examples/location/reference/count.peli --expressions --program locations --out ranges",
        "pel build examples/records -o records",
        "pel sites examples/records/pop.peli --expressions --program records --out counts",
    ])
    p.add_argument("file", type=Path, metavar="PATH")
    p.add_argument("name", nargs="?", metavar="NAME", help="propose a loop proof for an ordered scan by public name or module.name")
    kind = p.add_mutually_exclusive_group()
    kind.add_argument("--loops", action="store_true", help="look for loops using the input types in a .peli declaration")
    kind.add_argument("--expressions", action="store_true", help="find arithmetic, decisions, indexed selections or byte counts from a .peli result equation")
    p.add_argument("--handoff", action="store_true", help="include a loop's branch back to a result move and optional stack spill")
    p.add_argument("--from-entry", action="store_true", help="include caller inputs, guard and frame for an inlined decision")
    p.add_argument("--program", type=Path, required=True, metavar="FILE", help="search this linked executable")
    p.add_argument("--within", metavar="SYMBOL", help="restrict the search to one containing symbol")
    output = p.add_mutually_exclusive_group()
    output.add_argument("--out", type=Path, metavar="DIR", help="write proposals to a new directory if any are found")
    output.add_argument("--site-list", action=cli.SiteList, type=Path, metavar="FILE.json", help="write one mapping per range, grouping identical copies in a new JSON array")
    p.add_argument("--json", action="store_true")

    p = command("check", check, "Check machine-code claims or inspect the open obligations of a program with fn main().", [
        "pel check --types examples/cat",
        "pel check examples/packet --component load16",
        "pel check examples/waveidx --symbol roles.role --keep-call roles.role --exact-result --out proof",
        "pel check examples/phnum phnum --through count_offset",
        "pel check examples/digits --contract examples/digits/output.peli --program render --chain digits ascii --out pair",
        "pel check core/examples/find_from.pel",
        "pel check --types --watch examples/packet",
        "pel check examples/tail_bytes advance contiguous --watch",
    ])
    p.add_argument("file", type=Path)
    p.add_argument("function", type=application.canonical_name, nargs="*", help="function names, including module.name or module.name[types] in a program")
    p.add_argument("--through", type=application.canonical_name, metavar="HELPER", help="prove an application function through one direct call to a helper")
    p.add_argument("--pages", type=application.canonical_name, metavar="HELPER", help="check allocation and release sites in a helper built with --locate")
    p.add_argument("--program", type=Path, metavar="FILE", help="select an executable for a linked claim or --process")
    p.add_argument("--out", type=Path, metavar="BUNDLE", help="write the code and its proof to a new folder, for 'pel verify'")
    p.add_argument("--expect", nargs=2, metavar=("NAME", "FILE.peli"), action=cli.Expectation, default={},
                   help="with --coverage, check a function against this declaration, repeat for several functions")
    p.add_argument("--keep-proved", action="store_true", help="with --out and multiple program functions, save the proved subset even when the check fails")
    p.add_argument("--types", action="store_true", help="check a program with fn main() for type and ownership errors only")
    p.add_argument("--component", metavar="MODULE", help="build the program and prove just the linked function declared by MODULE.peli")
    p.add_argument("--object", type=Path, metavar="FILE.o", help="prove the complete relocation-free function in this object file")
    p.add_argument("--code", type=Path, metavar="FILE.o", help="prove the function of this name in an object file or program from another compiler, not our own code for it")
    p.set_defaults(images={})
    p.add_argument("--contract", type=Path, metavar="FILE.peli", help="select the combined contract for --chain or prove this additional contract so a recipient needs no source")
    mode = p.add_mutually_exclusive_group()
    specialization_option(p)
    mode.add_argument("--coverage", action="store_true", help="check results on one build and report inlined instruction ranges separately")
    mode.add_argument("--expressions", action="store_true", help="check instruction ranges that match one program function's result, assuming entry at each range")
    mode.add_argument("--exact-result", action="store_true", help="derive result, status and arithmetic conditions for a function in a program with fn main()")
    mode.add_argument("--definition", action="store_true", help="prove the ordinary machine code against the definition from the source")
    mode.add_argument("--execution", action="store_const", const="execution", help="prove the ordinary code reaches the result and memory of the local source, including loops")
    mode.add_argument("--retained", metavar="ENTRY", help="check each labeled pure helper of ENTRY in --program and keep individual proofs even if others fail")
    mode.add_argument("--process", dest="execution", action="store_const", const="process", help="check a fixed-room Linux program from entry to the exit_group request")
    p.add_argument("--prefixes", action="store_true", help="with --events or --process, check every finite call prefix without requiring termination")
    mode.add_argument("--events", dest="execution", action="store_const", const="events", help="prove the order, arguments and replies of system calls and the source result")
    p.add_argument("--entry", metavar="NAME", help="select helpers of this program entry in --program")
    p.add_argument("--calls", action="store_true", help="check the isolated scalar calls and their returns with --definition, --entry and --program")
    p.add_argument("--isolate", action="append", default=[], metavar="NAME", help="with --definition, check the caller and its call graph, repeat for each helper")
    p.add_argument("--write-contract", type=Path, metavar="FILE.peli", help="write the contract of the function to this file and prove it")
    p.add_argument("--python", action="store_true", help="also check the proof with the second checker, written in Python")
    p.add_argument("--lemmas", action="store_true", help="also prove the lemmas that no function uses")
    p.add_argument("--focus", action="store_true", help="with --watch, check one named function or lemma and its dependencies, leaving unrelated bodies unchecked")
    p.add_argument("--watch", action="store_true", help="stay open and check again each time the file is saved, which is faster than a new start")
    p.add_argument("--requests", action="store_true", help='check linked functions once per JSON line on stdin, e.g. {"id":1}')
    p.add_argument("--unneeded", action="store_true", help="find the help that the proofs do not need: asserts, invariants, lemma calls, clauses of lemmas and of functions that others call")
    p.add_argument("--found", action="store_true", help="show the invariants and lemmas that the compiler found by itself")
    p.add_argument("--find", type=int, metavar="N", help="look N times as long for invariants, 0 does not look for any")
    p.add_argument("--seconds", type=int, metavar="N", help="stop after N seconds, 3600 if not given, 0 for no limit; 60 with --unneeded")
    p.add_argument("--jobs", type=int, help="how many proofs --unneeded tries at the same time")
    p.add_argument("--verbose", action="store_true", help="show the step of the proof that failed")
    p.add_argument("--without", default="", metavar="FACT", help=(
        cli.WITHOUT + ". With --execution, --events or --process, only haste is available"
    ))
    p.add_argument("--json", action="store_true")

    p = command("verify", verify, "Check proofs against your own contract (.peli) or source (.pel). Use --object and --program for a group of contracts.", [
        "pel check examples/packet --component load16 --out packet-proof",
        "pel verify packet-proof examples/packet/load16.peli --object packet-proof/component.o --program packet-proof/program",
        "pel check core/examples/copy_bytes.pel --contract core/examples/copy_bytes/interface.peli --out copy",
        "pel verify copy core/examples/copy_bytes/interface.peli",
    ])
    p.add_argument("bundle", type=Path)
    p.add_argument("file", type=Path)
    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--definition", action="store_true", help="derive the required result and safety conditions from your local source")
    mode.add_argument("--execution", action="store_const", const="execution", help="derive the execution rules from your own source and check the submitted proof")
    mode.add_argument("--retained", metavar="ENTRY", help="check each labeled pure helper of ENTRY in --program and keep individual proofs even if others fail")
    mode.add_argument("--process", dest="execution", action="store_const", const="process", help="check a fixed-room Linux program from entry to the exit_group request")
    p.add_argument("--prefixes", action="store_true", help="with --events or --process, check every finite call prefix without requiring termination")
    mode.add_argument("--events", dest="execution", action="store_const", const="events", help="check ordered system calls and the result against your local source")
    p.add_argument("--entry", metavar="NAME", help="select helpers of this program entry in --program")
    p.add_argument("--calls", action="store_true", help="check the isolated scalar calls and their returns with --definition, --entry and --program")
    p.add_argument("--isolate", action="append", default=[], metavar="NAME", help="with --definition, check the caller and its call graph, repeat for each helper")
    mode.add_argument("--caller", dest="convention", action="store_const", const="caller", help="verify a composed package under the caller convention")
    mode.add_argument("--callee", dest="convention", action="store_const", const="callee", help="verify a replacement package under the callee convention")
    p.add_argument("more", nargs="*", metavar="NAME_OR_FILE", help="a function name for source, or additional .peli declarations for a group")
    p.add_argument("--through", type=application.canonical_name, metavar="HELPER", help="check the caller declaration and both linked symbols with --program")
    p.add_argument("--pages", type=application.canonical_name, metavar="HELPER", help="check the page sites against the selected source and executable")
    p.add_argument("--program", type=Path, metavar="FILE", help="locate the proved bytes in an executable and report any unproved suffix or missing name")
    p.add_argument("--watch", action="store_true", help="pin this proof until restart and recheck the named executable function after source or program edits")
    p.add_argument("--records", action="store_true", help="also check the proof with the checker written in Pel")
    p.add_argument("--object", type=Path, metavar="FILE.o", help="require the complete named object symbol and, with --program, the same linked function")
    p.add_argument("--image", type=Path, help="check these bytes of machine code instead of the ones in the bundle")
    p.add_argument("--python", action="store_true", help="also check the proof with the second checker, written in Python")
    p.add_argument("--verbose", action="store_true")
    p.add_argument("--json", action="store_true")
    return top


def execute(args):
    try:
        if args.command == "build":
            return watch_program(args) if args.watch else build(args)
        if args.command == "run":
            return run(args)
        if args.command == "sites":
            return sites(args)
        if args.command in ("define", "goals"):
            return inspect_source(args)
        if args.command == "check" and args.coverage:
            return coverage_check(args)
        if args.command == "check" and args.expect:
            raise Told("--expect requires --coverage")
        if args.command == "check" and args.keep_proved:
            if args.file.is_dir():
                args.file = args.file / "main.pel"
            if (not args.out or len(application.checked_symbols(args)) < 2
                    or args.file.suffix != ".pel" or not application.main_source(read(args.file))):
                raise Told("--keep-proved needs --out and at least two named functions of a program with fn main()")
            return check_component(args)
        if args.command == "check" and args.specialize and not args.expressions:
            raise Told("--specialize needs --expressions")
        if (args.command in ("check", "verify") and args.from_entry and not args.chain
                and not (args.site or args.site_list or getattr(args, "expressions", False))):
            raise Told("--from-entry requires --chain, --expressions or a selected decision")
        if args.command in ("check", "verify") and (args.chain or getattr(args, "from_proofs", None)):
            return linked_chain(args)
        if args.command in ("check", "verify") and args.symbol is not None:
            return linked_symbol(args)
        if (args.command == "check" and args.expressions) or (args.command in ("check", "verify") and (args.site or args.site_list)):
            return linked_site(args)
        if args.command == "check" and args.guide is not None:
            raise Told("--guide requires --site or --site-list")
        if args.command in ("check", "verify") and args.through is not None:
            return direct_call(args)
        if args.command == "check" and args.requests:
            if args.file.is_dir():
                args.file = args.file / "main.pel"
            if args.watch or args.host or args.file.suffix != ".pel" or not application.checked_symbols(args):
                raise Told("--requests needs a program and function names without --watch or --host")
            args.watch = args.json = True
            return check_component(args)
        if args.command in ("check", "verify") and args.isolate and (not args.definition or args.calls or args.pages):
            raise Told("--isolate needs --definition without --calls or --pages")
        if getattr(args, "calls", False) and (not args.definition or not args.entry or not args.program or args.pages):
            raise Told("--calls needs --definition, --entry and --program, without --pages")
        if getattr(args, "retained", None) is not None:
            if not args.retained or not args.program or args.entry is not None or args.object:
                raise Told("--retained needs an entry and --program without --entry or --object")
            args.execution = "execution"
            args.entry = args.retained
        execution = getattr(args, "execution", False)
        if args.command in ("check", "verify"):
            if args.prefixes and execution not in ("events", "process"):
                raise Told("--prefixes needs --events or --process")
            if args.infer_stack and execution != "execution":
                raise Told("--infer-stack needs --execution")
            if args.stack_bytes is not None and not args.infer_stack:
                raise Told("--stack-bytes needs --infer-stack")
            if args.stack_bytes is not None and args.stack_bytes < 0:
                raise Told("--stack-bytes must be nonnegative")
        if execution and (args.pages or getattr(args, "write_contract", None)):
            raise Told(f"--{execution} cannot be used with --pages or --write-contract")
        if getattr(args, "entry", None) is not None and not (getattr(args, "definition", False) or execution):
            raise Told("--entry needs --definition, --execution or --events with --program")
        if args.command == "check" and (args.without_search or args.keep_call) and (
            args.types or args.definition or execution or args.pages is not None
            or not (args.component or application.checked_symbols(args))
        ):
            flag = "--keep-call" if args.keep_call else "--without-search"
            raise Told(f"{flag} needs a public function, module.name or --component in a program with fn main()")
        if getattr(args, "exact_result", False):
            if args.file.is_dir():
                args.file = args.file / "main.pel"
            if (not application.checked_symbols(args) or args.file.suffix != ".pel"
                    or not application.main_source(read(args.file))):
                raise Told("--exact-result needs a public function or module.name in a program with fn main()")
            return check_component(args)
        if getattr(args, "pages", None) is not None:
            import page_plan
            ready()
            return page_plan.run(BIN, args)
        if execution or getattr(args, "definition", False):
            return definition(args)
        if args.command == "check" and args.program:
            raise Told("use --program with --pages or --definition when checking a helper")
        if args.command == "check":
            return cli.program(args, check_component)
        return args.work(args)
    except (Unsaid, fastest.Unfit) as error:
        raise Told(str(error)) from None
    except Rejected as error:
        raise Refused(shorten(error, False)) from None
