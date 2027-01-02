from contextlib import closing
import json
import os
import select
import shlex
import subprocess
import sys
import time

import application
import component
from contract import Unsaid
from verify import ROOT, SYSTEM, Rejected, child, digest, module_names, sources, word


SCOPE = "The search covers one body and assumes the contracts of callees and the lemmas it uses. No proof checked."
CODES = {"no_gaps_found": 0, "unproved": 1, "pending": 1, "unavailable": 2, "timed_out": 124}


def short(text):
    return text if len(text) <= 240 else text[:237] + "..."


def location(paths, place):
    number, _, module = place.partition(" of ")
    return {"file": paths.get(module, module), "line": int(number)}


def goal(paths, line, reason, state, text):
    kind, _, site = reason.partition(" of the call on line ")
    claim, *notes = text.split("\x1f")
    if state not in ("unproved", "pending") or not claim:
        raise ValueError("invalid search result")
    result = location(paths, line)
    if site:
        result["call"] = location(paths, site)
    return result | {
        "status": state,
        "kind": kind.lower(),
        "need": claim,
        "known": [t for t in notes if t != "open" and not t.startswith("hint: ")],
        "hints": [t[6:] for t in notes if t.startswith("hint: ")],
    }


def read_goals(paths, table):
    head, *rows = table.rstrip("\n").split("\n")
    name, count = head.split()
    if name != "goals" or int(count) < len(rows):
        raise ValueError("invalid search result")
    goals = []
    for row in rows:
        place, reason, state, text = row.split("\t", 3)
        goals.append(goal(paths, place, reason, state, text))

    def order(item):
        site = item.get("call", item)
        return item["status"] == "pending", site["file"] != paths[""], site["line"]

    goals.sort(key=order)
    status = goals[0]["status"] if goals else "no_gaps_found"
    return {"status": status, "goals": goals, "total": int(count)}


def where(place):
    return f"{place['file']}:{place['line']}"


def title(item):
    call = f" for the call at {where(item['call'])}" if "call" in item else ""
    return f"{where(item)}  {item['status']} {item['kind']}{call}  {short(item['need'])}"


def describe(args, result):
    if args.json:
        print(json.dumps(result), flush=True)
        return
    print(f"{args.function}  Advisory search. {SCOPE}")
    if result["status"] == "unavailable":
        print(f"Search unavailable for {args.file}.")
        print(result["reason"])
        print("Proof pending.", flush=True)
        return
    goals = result["goals"]
    shown = goals[:8]
    for i, item in enumerate(shown):
        print(title(item))
        if i == 0 or i < 3 and item["status"] == "unproved":
            for known in item["known"]:
                print(f"    known  {short(known)}")
            for hint in item["hints"]:
                print(f"    hint   {short(hint)}")
    if len(goals) > len(shown):
        print(f"    and {len(goals) - len(shown)} more. Use --json for all goals.")
    if "reason" in result:
        print(result["reason"])
    else:
        pending = sum(g["status"] == "pending" for g in goals)
        count = len(goals) - pending
        found = f"{count} unproved, {pending} pending" if goals else "No gaps found"
        number = result["total"]
        print(f"{found} in {number} goal{'s' if number != 1 else ''}.")
    command = shlex.join(["pel", "check", str(args.file), args.function])
    print(f"Proof pending. To check it, run {command}", flush=True)


class Session:
    def __init__(self, tool):
        self.tool = tool
        self.process = None
        self.index = {}
        self.reuse = ""

    def close(self):
        if self.process is not None:
            with self.process as p:
                if p.poll() is None:
                    p.kill()
            self.process = None

    def current(self, path):
        index = {}

        def names(data):
            found = self.index.get(data)
            if found is None:
                found = module_names(data)
            index[data] = found
            return found

        try:
            files = sources(path, names=names)
            self.index = index
            return files
        except FileNotFoundError as e:
            return f"there is no file {e.filename}"
        except (OSError, UnicodeError) as e:
            return str(e)

    def submit(self, name, files):
        env = child(self.tool.parent) | {"PEL_EARLY": "1"}
        stat = self.tool.stat()
        modules = files.imports()
        compiler = (stat.st_dev, stat.st_ino, stat.st_mtime_ns, stat.st_ctime_ns)
        options = {k: v for k, v in env.items() if k.startswith("PEL_")}
        key = (name, len(modules), compiler, options)
        if self.process is not None and (key != self.key or self.process.poll() is not None):
            self.close()
        if self.process is None:
            self.process = subprocess.Popen(
                [self.tool, "goal-edits", name], env=env,
                stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            )
            self.key = key
            pipe = self.process.stdin
            pipe.write(word(len(modules)))
            for data in modules:
                pipe.write(word(len(data)))
                pipe.write(data)
        else:
            pipe = self.process.stdin
            changes = [(i, data) for i, data in enumerate(modules) if data != self.modules[i]]
            if changes:
                pipe.write(word(2) + word(len(changes)))
                for i, data in changes:
                    pipe.write(word(i) + word(len(data)))
                    pipe.write(data)
        pipe.write(word(0) + word(len(files.source)))
        pipe.write(files.source)
        pipe.flush()
        self.modules = modules

    def receive(self, args, files, paths, start):
        p = self.process
        response = bytearray()
        errors = bytearray()
        first = []
        size = None
        while True:
            left = args.seconds - (time.monotonic() - start)
            wait = min(0.05, max(0, left)) if args.seconds else 0.05
            ready = select.select([p.stdout, p.stderr], [], [], wait)[0]
            if p.stdout in ready:
                block = os.read(p.stdout.fileno(), 65536)
                if not block:
                    notes = [line for line in errors.split(b"\n") if not line.startswith(b"\x1d")]
                    reason = b"\n".join(notes).decode(errors="replace").strip()
                    raise ValueError(reason or "the compiler stopped before reporting the goals")
                response.extend(block)
                if len(response) >= 5:
                    size = int.from_bytes(response[1:5], "big") + 5
            complete = size is not None and len(response) >= size
            if p.stderr in ready or complete:
                while select.select([p.stderr], [], [], 0)[0]:
                    block = os.read(p.stderr.fileno(), 65536)
                    if not block:
                        break
                    errors.extend(block)
            if not complete and self.current(args.file) != files:
                self.close()
                return None
            if not first and not complete:
                for line in errors.split(b"\n")[:-1]:
                    if line.startswith(b"\x1d"):
                        place, reason, text = line[1:].decode().split("\t", 2)
                        first.append(goal(paths, place, reason, "pending", text))
                        if not args.json:
                            print(title(first[0]), file=sys.stderr, flush=True)
                        break
            if args.seconds and time.monotonic() - start >= args.seconds:
                self.close()
                reason = f"Search timed out after {args.seconds:g} s. Use --seconds N for more time."
                return {"status": "timed_out", "goals": first, "reason": reason}
            if complete:
                if len(response) != size or response[0] not in (0, 1):
                    raise ValueError("invalid search result")
                body = response[5:].decode()
                if response[0]:
                    return unavailable(body)
                reuse, table = body.split("\n", 1)
                self.reuse = "same selected source" if reuse == "unchanged" else reuse
                return read_goals(paths, table)


def search(args, session, files, inputs):
    paths = {"": str(args.file)}
    platform = ROOT / "core" / "system" / f"{SYSTEM}.pel"
    for path, data in inputs:
        if b"//= " in data and any(line.startswith(b"//= ") for line in data.splitlines()):
            return unavailable(f"{path} contains compiler line markers. Remove them to locate the goals.")
        if path != args.file:
            paths["system.pel" if path == platform else path.name] = str(path)
    start = time.monotonic()
    try:
        session.submit(args.function, files)
        return session.receive(args, files, paths, start)
    except (OSError, ValueError) as e:
        session.close()
        return unavailable(str(e))


def unavailable(message):
    return {"status": "unavailable", "goals": [], "reason": short(message)}


def run(args, tool):
    with closing(Session(tool)) as session:
        return report(args, session)


def stamps(paths):
    try:
        return [(s.st_dev, s.st_ino, s.st_size, s.st_mtime_ns, s.st_ctime_ns) for s in map(os.stat, paths)]
    except OSError:
        return None


def wait(paths, saved):
    if not saved:
        time.sleep(0.05)
        return
    limit = time.monotonic() + 1
    while time.monotonic() < limit:
        time.sleep(0.008)
        if stamps(paths) != saved:
            return


def report(args, session):
    last = None
    paths = []
    while True:
        saved = stamps(paths)
        files = session.current(args.file)
        if files == last:
            wait(paths, saved)
            continue
        inputs = []
        session.reuse = ""
        if isinstance(files, str):
            result = unavailable(files)
        else:
            inputs = [(args.file, files.source), *files.modules]
            result = search(args, session, files, inputs)
        if args.watch:
            paths = [path for path, _ in inputs]
            if paths:
                paths.extend({p.parent for p in paths})
            saved = stamps(paths)
        if result is None or files != session.current(args.file):
            if args.watch:
                if not args.json:
                    print("Inputs changed. Searching again.", file=sys.stderr, flush=True)
                last = None
                continue
            result = unavailable("inputs changed during the search, run it again")
        result.update(
            function=args.function, scope=SCOPE, verified=False,
            inputs={str(path): digest(data) for path, data in inputs},
        )
        if result["status"] == "unavailable" and hasattr(args, "project_hint"):
            result["reason"] += "\n" + args.project_hint
        describe(args, result)
        if not args.watch:
            return CODES[result["status"]]
        last = files
        before = f"{session.reuse}, " if session.reuse else ""
        print(f"{before}waiting for a change, Ctrl-C ends", file=sys.stderr, flush=True)
        wait(paths, saved)


def proposal(args, project, name, state):
    flags = ["--exact-result"] if args.exact_result else []
    flags.extend(application.build_options(args))
    result = dict(scope="component", function=name, symbol=name, verified=False, program_status="open",
                  exact_result=args.exact_result, inputs={}, goals=[])
    if args.through:
        result.update(scope="linked-call", helper=args.through)
        flags.extend(["--through", args.through])
    if isinstance(state, str):
        return result | unavailable(state)
    result["inputs"] = application.loaded(state.process)
    try:
        text, data = state.claim(0, True, name)
        if args.through:
            from author import retained
            interval = retained.source_call(state, name, args.through)
            text = interval.propose(text)
            result["program"] = interval.placement
        page = component.declared(text)
    except (Rejected, Unsaid) as error:
        reason = str(error)
        if not args.exact_result and "postcondition" in reason:
            command = shlex.join(["pel", args.command, str(project), name, "--exact-result", *flags])
            reason += f"\nFor a pure function without a written postcondition, try {command}"
        return result | dict(status="unavailable", reason=reason)
    unit = state.selected(name)
    symbol = unit.get("symbol", name)
    result["symbol"] = symbol
    if page.name != symbol:
        return result | unavailable("the proposed declaration names another function")
    selection = [name]
    if args.specialize:
        result.update(scope="linked-site", entry_status="assumed", function_status="open",
                      specialization=args.specialize)
        selection.append("--expressions")
        flags = application.build_options(args)
        for pair in args.specialize:
            flags.extend(["--specialize", pair])
        linkage = "Match the specialized predicate at each selected instruction range"
    elif args.through:
        linkage = f"Check '{symbol}' from entry to return through its direct call to '{args.through}'"
    else:
        linkage = f"Match the complete object symbol '{symbol}' to the linked function"
        try:
            at, image = component.selected(data, page)
            result["object"] = dict(name=symbol, sha256=digest(data), at=at, bytes=len(image))
        except Rejected as error:
            result["object_issue"] = application.symbol_issue(error, name, unit, args)
            if isinstance(error, component.MissingSymbol) and "loop" in unit and name not in args.keep_call:
                flags.extend(["--keep-call", name])
            if args.exact_result and isinstance(error, component.Relocation):
                from author.classifier import LengthCase

                try:
                    LengthCase.parse(page)
                except (Rejected, ValueError):
                    pass
                else:
                    result.pop("object_issue")
                    result.update(scope="linked-function", entry_status="open")
                    linkage = f"Check '{symbol}' from entry to return with its linked table"
                    selection = ["--symbol", name]
    for key in ("inlined", "direct_branches"):
        if key in unit:
            result[key] = unit[key]
    needs = [("postcondition", clause) for clause in page.ensures]
    assumptions = list(page.requires)
    if args.specialize:
        assumptions.append("Execution starts at each selected offset with the declared scalar inputs")
        needs.append(("execution", "Take the indicated branch and preserve memory"))
    else:
        needs.append(("execution", "Return without trapping and preserve memory outside the declared changes"))
    needs.append(("stack", "Keep the stack pointer fixed" if page.stack == "0" else f"Stay within {page.stack} stack bytes"))
    needs.append(("linkage", linkage))
    if page.slices:
        assumptions.append(page.valid)
    if page.written and len(page.slices) > 1:
        assumptions.append(page.alone())
    return result | dict(status="proposed" if args.command == "define" else "pending",
                         declaration=text.decode("ascii"), assumptions=assumptions,
                         goals=[dict(status="pending", kind=kind, need=need) for kind, need in needs],
                         total=len(needs), check=["pel", "check", str(project), *selection, *flags])


def show_project(args, result):
    if args.json:
        print(json.dumps(result), flush=True)
        return
    defining = args.command == "define"
    if result["status"] == "unavailable":
        print(result["reason"], file=sys.stderr if defining else sys.stdout, flush=True)
        return
    if defining:
        print(result["declaration"], end="")
    else:
        print(f"Open obligations for {result['symbol']}. No proof checked.")
        for clause in result["assumptions"]:
            print(f"  caller  {clause}")
        for goal in result["goals"]:
            print(f"  {goal['kind']}  {goal['need']}")
        if "direct_branches" in result:
            count = result["direct_branches"]
            print(f"The program object has {count} direct branch{'' if count == 1 else 'es'} to this symbol.")
        if result.get("inlined"):
            print("Inlined copies remain unchecked.")
        print("The callers and the rest of the program remain open.")
    if "object_issue" in result:
        print(f"Object check blocked. {result['object_issue']}", file=sys.stderr if defining else sys.stdout)
    label = "Proposed declaration. No proof checked." if defining else "Proof pending."
    target = "matching instruction ranges" if args.specialize else "the symbol"
    print(f"{label} To check {target}, run {shlex.join(result['check'])}",
          file=sys.stderr if defining else sys.stdout, flush=True)


def project(args, root, name):
    with closing(application.generations(args, proposal=name)) as builds:
        for state in builds:
            result = proposal(args, root, name, state)
            if not isinstance(state, str) and not state.current():
                if args.watch:
                    continue
                result = unavailable("inputs changed during inspection, run it again") | dict(
                    verified=False, program_status="open", scope=result["scope"], function=name, symbol=name, inputs={})
            show_project(args, result)
            if not args.watch:
                return 0 if result["status"] == "proposed" else CODES[result["status"]]
