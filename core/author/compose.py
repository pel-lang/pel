import argparse
import hashlib
from pathlib import Path
import sys
import tempfile

if __package__:
    from .hol import BOOL, BYTES, Trace, atom, const, declarations, dest, split
else:
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    from hol import BOOL, BYTES, Trace, atom, const, declarations, dest, split


def collect(*sections):
    out = bytearray(b"pel-hol-4\n")
    offset = 0
    for section in sections:
        lines = bytes(section).splitlines()
        if lines[:2] != [b"pel-hol-4", b"begin"] or lines[-1] != b"end":
            raise ValueError("expected a closed trace")
        labels = {}
        for line in lines[1:-1]:
            if line.startswith((b"seal ", b"SEALED ")):
                op, old, *rest = line.split()
                if op == b"seal":
                    if old in labels:
                        raise ValueError("duplicate seal in trace")
                    offset += 1
                    labels[old] = str(offset).encode()
                line = b" ".join([op, labels[old], *rest])
            out.extend(line + b"\n")
    return out + b"end\n"


def image_name(data):
    terms = []
    found = []
    for line in data.splitlines():
        op, *args = line.split()
        if op == b"begin":
            terms.clear()
        if op in (b"c", b"a", b"l", b"v", b"b"):
            terms.append((op, args))
        if op == b"theorem":
            application, operands = terms[int(args[2])]
            kind, image = terms[int(operands[1])]
            if application != b"a" or kind != b"c":
                raise ValueError("expected a theorem about a byte constant")
            found.append(image[0])
    if len(found) != 1:
        raise ValueError("expected a single entry point")
    return found[0]


class Namespace:
    def __init__(self, witness, prefix=b""):
        self.witness = witness
        self.prefix = prefix
        self.symbols = {}
        self.types = {}
        self.facts = {}

    def bind(self, table, name):
        if name in table:
            raise ValueError("duplicate private name")
        if table is self.symbols and name == self.witness:
            result = b"supplied_code"
        else:
            kind = b"private_"
            if table is self.facts:
                kind = b"lemma_"
            elif table is self.types:
                kind = b"type_"
            result = kind + str(len(table)).encode()
        table[name] = self.prefix + result
        return table[name]

    def relocate(self, data, last):
        output = bytearray()
        for line in data.splitlines():
            op, *args = line.split()
            if op == b"define":
                args[0] = self.bind(self.symbols, args[0])
            elif op == b"lemma":
                args[0] = self.bind(self.facts, args[0])
            elif op == b"deftype":
                args[0] = self.bind(self.types, args[0])
                for i in (1, 2):
                    args[i] = self.bind(self.symbols, args[i])
            elif op in (b"c", b"DEF"):
                args[0] = self.symbols.get(args[0], args[0])
            elif op in (b"ta", b"ABSREP", b"REPABS"):
                args[0] = self.types.get(args[0], args[0])
            elif op == b"NAMED":
                args[0] = self.facts.get(args[0], args[0])
            elif last and op == b"theorem":
                op, args[0] = b"lemma", self.prefix + b"implementation"
            elif op == b"theorem":
                args[0] = self.prefix + args[0]
            output.extend(b" ".join((op, *args)) + b"\n")
        return output


def specialize(profile, wrapper, depth, destination):
    library = dict(declarations(profile / "base.holproof", {"T", "!", "==>", "/\\"}))
    image = const("supplied_code", BYTES)
    library["implementation"] = atom("policy", BOOL, image)
    t = Trace(library)
    result = t.named("implementation")
    for level in range(1, depth + 1):
        name = f"transforms{level}"
        library.update(declarations(wrapper / f"caller{level}.holproof", {name}))
        instance = t.spec(t.named(name), image)
        result = t.mp(instance, result)
        (image,) = dest(
            result.term, "published" if level == depth else f"policy{level}", 1
        )
    if image == const("supplied_code", BYTES):
        t.write(destination, result)
        return
    code = t.define("linked_code", image)
    transport = t.comb(t.refl(split(result.term)[0]), t.sym(code))
    t.write(destination, t.eqmp(transport, result))


def caller_roles(depth):
    roles = ["decoding", "bridge", "policy"]
    for level in range(1, depth + 1):
        if level < depth:
            roles.append(f"policy{level}")
        roles.append(f"caller{level}")
    return roles


def compose(profile, wrapper, package, output):
    if output.exists():
        raise ValueError(f"{output} already exists")
    parts = sorted(package.glob("*.holproof"))
    if not 1 <= len(parts) <= 64:
        raise ValueError("invalid number of component proofs")
    depth = len(list(wrapper.glob("front*.bin")))
    if not 1 <= depth <= 8:
        raise ValueError("expected one to eight callers")
    with tempfile.TemporaryDirectory(dir=output.parent) as temp:
        out = Path(temp) / "export"
        out.mkdir()
        shared = set()
        roles = caller_roles(depth)
        for i, role in enumerate(roles):
            proof = (wrapper / (role + ".holproof")).read_bytes()
            (out / f"{i:03}.holproof").write_bytes(proof)
            shared.add(hashlib.sha256(proof).digest())
        index = len(roles)
        names = Namespace(image_name(parts[-1].read_bytes()))
        for i, path in enumerate(parts):
            if path.name != f"{i:03}.holproof":
                raise ValueError("missing component proof")
            data = path.read_bytes()
            if hashlib.sha256(data).digest() in shared:
                continue
            proof = names.relocate(data, i == len(parts) - 1)
            (out / f"{index:03}.holproof").write_bytes(proof)
            index += 1
        if index >= 64:
            raise ValueError("no room for a linking proof")
        specialize(profile, wrapper, depth, out / f"{index:03}.holproof")
        image = (package / "body.bin").read_bytes()
        for level in range(1, depth + 1):
            image = (wrapper / f"front{level}.bin").read_bytes() + image
        (out / "body.bin").write_bytes(image)
        out.rename(output)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(
        description="Specialize a caller proof to a submitted implementation"
    )
    parser.add_argument("profile", type=Path)
    parser.add_argument("wrapper", type=Path)
    parser.add_argument("package", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    compose(args.profile, args.wrapper, args.package, args.output)
