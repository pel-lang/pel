import program
from verify import CONTRACT, OUTPUT, SCRIPTS, Rejected, Session, digest


PLACEMENT = ("body.bin", "symbols.tsv", "calls.tsv")


def graph(name, targets, image, calls):
    if not targets:
        raise Rejected("expected at least one isolated helper")
    first = targets[0][1]
    if first <= 0 or first % 4:
        raise Rejected(f"unexpected placement of '{name}'")
    regions = {name: (0, first)}
    sites = {}
    end = first
    for target, offset, length in targets:
        if target in regions or offset != end or length <= 0 or length % 4:
            raise Rejected(f"unexpected placement of '{target}'")
        end += length
        regions[target] = offset, end
        sites[target] = []
    if end != len(image):
        raise Rejected("the selected functions do not cover the image")
    branches = {
        at: word for at in range(0, len(image), 4)
        if (word := int.from_bytes(image[at : at + 4], "little")) & 0xFC000000 == 0x94000000
    }
    callers = set()
    for row in calls.decode().splitlines():
        target, caller, offset, stack, keep = row.split("\t")
        if target not in sites or caller not in regions or (stack, keep) != ("0", "0"):
            raise Rejected("expected a direct call between selected functions")
        at = int(offset)
        begin, end = regions[caller]
        start = regions[target][0]
        if at % 4 or not begin <= at < end <= start:
            raise Rejected(f"invalid call offset from '{caller}' to '{target}'")
        if branches.pop(at, None) != 0x94000000 + (start - at) // 4:
            raise Rejected(f"no direct call to '{target}' at byte {at}")
        callers.add(caller)
        sites[target].append(dict(caller=caller, at=at))
    if branches or not all(sites.values()):
        raise Rejected("the call sites do not match the selected functions")
    return callers, sites


def describe(compiler, source, name, system, names, image, symbols, calls):
    targets = program.regions(symbols.decode(), names)
    callers, sites = graph(name, targets, image, calls)
    leaves = [n for n, *_ in targets if n not in callers]
    indices = tuple(str(i) for i in range(len(leaves)))
    entries = compiler.render(indices, "entries", source, OUTPUT, *leaves)
    ordinary = {}
    for target, body in zip(leaves, entries, strict=True):
        if body[:1] != b"\0":
            raise Rejected(body[1:].decode() or f"no separate body for '{target}'")
        ordinary[target], = compiler.render(("body.bin",), "compile", body[1:], OUTPUT, "--system", system)
    helpers = []
    for target, offset, length in targets:
        code = image[offset : offset + length]
        if target in ordinary and code != ordinary[target]:
            raise Rejected(f"the isolated code of '{target}' differs from its ordinary function")
        uses = sites[target]
        helpers.append(dict(name=target, at=offset, bytes=length, sha256=digest(code),
                            kind="leaf" if target in ordinary else "internal",
                            calls=[site["at"] for site in uses], sites=uses))
    first = targets[0][1]
    return dict(bytes=first, sha256=digest(image[:first]), helpers=helpers)


class Joined(Session):
    def assembled(self, source, name, system, names):
        self.arguments = source, OUTPUT, system, *names
        image, symbols, calls = self.compiler.render(PLACEMENT, "compile-library", *self.arguments)
        self.layout = symbols, calls
        return image, describe(self.compiler, source, name, system, names, image, symbols, calls)

    def generate(self, source, image, destination):
        files = (*PLACEMENT, *CONTRACT, *SCRIPTS, "defined.pel", "body.txt", "reasons.txt", "found.tsv", "origins.tsv")
        self.compiler.emit(destination, files, "whole-isolated", *self.arguments)
        if (destination / "defined.pel").read_bytes() != source:
            raise Rejected("the proof uses a different definition")
        if tuple((destination / f).read_bytes() for f in PLACEMENT) != (image, *self.layout):
            raise Rejected("the proof differs from the compiled code or its call sites")
        return lambda _: False, [0, 0], []
