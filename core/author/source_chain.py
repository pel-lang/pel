from contextlib import closing, contextmanager
from copy import copy
from pathlib import Path
import tempfile

import application
import component
from author.pipeline import Pipeline
from author.single import Single
from contract import Unsaid
from verify import ROOT, Rejected, Session, filter_issue


def compositions(state, names):
    def name(key):
        return state.exports[key].get("function", key)

    return {
        unit.get("symbol", key.replace("pel_local.", "pel_local_", 1)): row["symbol"]
        for key, unit in state.exports.items()
        for row in unit.get("compositions", ())
        if [name(row["first"]), name(row["second"])] == names
    }


def select(program, caller, symbols, merged, *, from_entry):
    def candidate(name):
        if name in merged:
            return Single.candidate(program, (name, merged[name]), from_entry=from_entry)
        route = Single if len(symbols) == 1 else Pipeline
        return route.candidate(program, (name, *symbols), from_entry=from_entry)

    if caller is not None:
        return candidate(caller)
    matches = []
    for name in sorted(component.retained_names(program) - set(symbols)):
        try:
            matches.append(candidate(name))
        except (Rejected, ValueError):
            continue
    if not matches:
        if merged and not from_entry:
            raise Rejected("the compiler combined these functions into one call. "
                           "Use --from-entry to check it or rebuild with --keep-call.")
        calls = " then ".join(f"'{name}'" for name in symbols)
        raise Rejected(f"no supported caller in --program for {calls}. "
                       "Use the same source, --without-search and --keep-call settings as the build.")
    if len(matches) > 1:
        names = ", ".join(match.caller.name for match in matches)
        choose = "Choose one with --chain CALLER FIRST SECOND" if len(symbols) == 2 else "Choose --entry CALLER"
        raise Rejected(f"multiple supported callers in --program ({names}). {choose}")
    return matches[0]


@contextmanager
def generate(args, binaries, program, policy, linked_result, hollow, rename):
    args = copy(args)
    args.function = args.chain[-2:]
    args.exact_result = True
    combined = policy is None and len(args.function) == 2
    with closing(application.generations(args, combined=combined)) as builds, tempfile.TemporaryDirectory() as work:
        state = next(builds)
        if isinstance(state, str):
            raise Rejected(state)
        requested = [state.selected(name).get("symbol", name) for name in args.function]
        caller = args.chain[0] if len(args.chain) == 3 else args.entry
        selected = select(program, caller, requested, compositions(state, args.function),
                          from_entry=args.from_entry)
        if policy is None:
            index = "chain" if combined else 0
            policy, _ = state.claim(index, True, args.function[0])
        tasks = []
        for i, helper in enumerate(selected.helpers):
            symbol = helper.name
            if len(selected.helpers) == 1:
                name, text = symbol, rename(policy, symbol)
            else:
                name = args.function[i]
                text, _ = state.claim(i, True, name)
            if component.extract(state.object, symbol)[1] != helper.data:
                raise Rejected(f"different code at '{symbol}' in --program. "
                               "Use the same source, --without-search and --keep-call settings as the build.")
            tasks.append((name, symbol, text))
        folders = []
        with Session(binaries, ROOT / "prover/theories", cache=None) as session:
            for i, (name, symbol, text) in enumerate(tasks):
                proof = component.LinkedProof(Path(work) / str(i))
                try:
                    linked_result(session, state, proof, name, text, state.object, symbol)
                except (Rejected, Unsaid) as error:
                    reason = filter_issue(error, proof.declaration(text)) if isinstance(error, Rejected) else None
                    raise Rejected(f"cannot prove '{name}'\n{reason or error}", getattr(error, "inner", "")) from error
                folders.append(proof.bundle)
        yield selected.using(folders, hollow), [text.decode("ascii") for _, _, text in tasks], policy
        if not state.current():
            raise Rejected("inputs changed while checking the call sequence")
