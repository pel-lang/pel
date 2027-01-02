from functools import cached_property
import json
from pathlib import Path
import tempfile

import component
from author import expression_sites, linked, retained, window
from author.entered import Entered
from author.lineage import Lineage
from contract import Unsaid
from verify import Rejected, digest


def write(path, value):
    path.write_text(json.dumps(value, indent=2) + "\n", encoding="ascii")


def replay(row, index):
    slot = row["path"]
    proof = slot if row.get("scope") == "component" else f"{slot}/proof"
    command = ["pel", "verify", proof, f"expected-{index}.peli", "--program", "program", "--python"]
    if part := row.get("observation"):
        if "sites" in part:
            command.extend(["--site-list", f"{slot}/sites.json"])
        else:
            command.extend(["--site", f"{slot}/site.json"])
            if part["entry_status"] == "proved":
                command.append("--from-entry")
    elif "through" in row:
        command.extend(["--through", row["through"]])
    else:
        command.extend(["--object", "component.o"])
    return command


def commands(rows):
    direct = [r["replay"] for r in rows if r.get("scope") == "component"]
    if len(direct) > 1:
        yield ["pel", "verify", ".", *(args[3] for args in direct), "--object", "component.o", "--program", "program", "--python"]
    else:
        yield from direct
    for row in rows:
        if "replay" in row and row.get("scope") != "component":
            yield row["replay"]


def candidates(program, page, containers, limit):
    found = {}
    for name in containers:
        for row in expression_sites.proposals(program, page, within=name):
            key = row["symbol"], row["offset"], row["bytes"]
            found.setdefault(key, row)
            if len(found) > limit:
                raise Rejected("too many possible ranges, select a site explicitly")
    if not found:
        raise Rejected("no result range found in the linked callers")
    return window.group(program, found.values())


def remove_copies(folder, text, program):
    for name, data in (("program", program), ("contract.peli", text)):
        copy = folder / name
        if copy.read_bytes() != data:
            raise Rejected("different inputs in the linked proof")
        copy.unlink()


class Coverage:
    def __init__(self, binaries, state, python, limit, direct):
        self.binaries = binaries
        self.state = state
        self.python = python
        self.limit = limit
        self.direct = direct

    @cached_property
    def lineage(self):
        return Lineage(self.state)

    def observe(self, text, page, name, folder):
        program = self.state.executable
        mappings = candidates(program, page, self.lineage.containers(name), self.limit)
        sites = [window.Site.select(program, page, json.dumps(row).encode("ascii")) for row in mappings]
        proof = folder / "proof"
        proof.mkdir()
        if len(sites) == 1:
            site, = sites
            if site.decision:
                try:
                    site = Entered.trace(site, page)
                except Rejected as error:
                    if error.internal:
                        raise
                else:
                    mappings[0]["entry"] = site.mapping
            result = linked.check(self.binaries, proof, text, site, program, self.python, True)
            remove_copies(proof, text, program)
            write(folder / "site.json", mappings[0])
            status = "proved" if site.predicate == "entered" else "assumed"
            return dict(scope="linked-site", site=mappings[0], entry_status=status, component=result)
        if any(s.predicate != "sliced" for s in sites):
            raise Rejected("select one table lookup at a time")
        results = linked.check_sites(self.binaries, proof, text, sites, program, self.python, True)
        for index in range(len(sites)):
            remove_copies(proof / str(index), text, program)
        write(folder / "sites.json", mappings)
        return dict(scope="linked-sites", sites=mappings, entry_status="assumed",
                    component=dict(accepted=True, ranges=results))

    def examine(self, name, index, folder, given):
        unit = self.state.selected(name)
        if given is None:
            text, data = self.state.claim(index, True, name)
        else:
            if unit.get("kind") != "body":
                raise Rejected(f"no application body for '{name}'")
            text, data = given, self.state.object
        page = component.declared(text)
        symbol = unit.get("symbol", name)
        if page.name != symbol:
            raise Rejected(f"expected a declaration for '{symbol}'")
        try:
            component.selected(data, page)
        except component.MissingSymbol:
            if not unit.get("inlined"):
                raise
            observation = self.observe(text, page, name, folder)
            row = dict(function_status="open", reason="no separate function body", observation=observation)
        except component.Relocation:
            helper = self.lineage.helper(name)
            if not helper:
                raise
            interval = retained.source_call(self.state, name, helper)
            if given is None:
                text = interval.propose(text)
            proof = folder / "proof"
            proof.mkdir()
            result = retained.check(self.binaries, proof, text, interval, self.state.executable, self.python, produce=True)
            remove_copies(proof, text, self.state.executable)
            row = dict(scope="linked-call", function_status="proved", helper=helper,
                       through=result["helper"], component=result)
        else:
            proof = component.LinkedProof(folder)
            result = self.direct(proof, name, text, data, symbol)
            row = dict(scope="component", function_status="proved", component=result)
        if not row.get("observation", row)["component"]["accepted"]:
            raise Rejected("no accepted proof for this selection")
        origin = folder
        destination = folder.parent / str(index)
        if row.get("scope") == "component":
            if not symbol.isascii() or not symbol.isidentifier():
                raise Rejected("invalid component symbol")
            origin = folder / "proof"
            destination = folder.parent / "symbols" / symbol
            destination.parent.mkdir(exist_ok=True)
        if destination.exists():
            raise Rejected(f"cannot distinguish '{symbol}' on this file system")
        (origin / "contract.peli").write_bytes(text)
        origin.rename(destination)
        row.update(symbol=symbol, declaration=text.decode("ascii"), path=str(destination.relative_to(folder.parent)))
        row["replay"] = replay(row, index)
        return row

    def collect(self, names, directory, expected, progress, verbose=False):
        rows = []
        for i, name in enumerate(names):
            progress(name)
            row = dict(function=name, function_status="open", contract="selected" if name in expected else "inferred")
            with tempfile.TemporaryDirectory(dir=directory) as scratch:
                folder = Path(scratch)
                try:
                    result = self.examine(name, i, folder, expected.get(name))
                except (Rejected, Unsaid) as error:
                    if isinstance(error, Rejected) and error.internal:
                        raise
                    reason = error.whole if verbose and isinstance(error, Rejected) else str(error)
                    if not verbose and "unsolved goal" in reason:
                        reason = "could not establish this contract on the linked code, use --verbose for the open goal"
                    row.update(reason=reason)
                else:
                    row.update(result)
            rows.append(row)
        accepted = bool(rows) and all(row["function_status"] == "proved" for row in rows)
        summary = dict(scope="application-coverage", accepted=accepted, program_status="open",
                       program=digest(self.state.executable), object=digest(self.state.object), functions=rows,
                       replay=list(commands(rows)))
        if any("path" in row for row in rows):
            (directory / "component.o").write_bytes(self.state.object)
            (directory / "program").write_bytes(self.state.executable)
        write(directory / "coverage.json", summary)
        return summary
