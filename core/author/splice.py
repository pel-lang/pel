from pathlib import Path
import re
import tempfile

from .compose import Namespace
from .hol import BOOL, BYTES, Trace, atom, const, declarations, dest


class Component(Namespace):
    def __init__(self, prefix):
        super().__init__(None, prefix.encode("ascii"))

    def bind(self, table, name):
        if name in table:
            raise ValueError("duplicate component name")
        table[name] = self.prefix + name
        return table[name]

    def copy(self, source, output, final=False):
        exports = 0
        with source.open("rb") as src, output.open("xb") as dst:
            while lines := src.readlines(1 << 20):
                for i, line in enumerate(lines):
                    if not line.startswith(b"theorem "):
                        continue
                    if final and line.startswith(b"theorem exact_image "):
                        exports += 1
                    elif source.stem.startswith("piece"):
                        lines[i] = b"lemma " + source.stem.encode() + b"_" + line.removeprefix(b"theorem ")
                    else:
                        raise ValueError("unexpected component export")
                dst.write(self.relocate(b"".join(lines), final))
        if final and exports != 1:
            raise ValueError("expected a single exact_image theorem")

    def append(self, folder, slot):
        self.copy(folder / "reference.holproof", slot())
        if b"request" not in self.symbols:
            raise ValueError("missing component request")
        for i, file in enumerate(sorted(folder.glob("piece*.holproof"))):
            if file.name != f"piece{i:02}.holproof":
                raise ValueError("missing component proof piece")
            self.copy(file, slot())
        self.copy(folder / "candidate.holproof", slot(), True)
        if b"body" not in self.symbols:
            raise ValueError("missing component body")


def close(base, connector, prefixes, output):
    library = dict(declarations(base, {"T", "/\\", "==>"}))
    library.update(declarations(connector, {"connect"}))
    if "connect" not in library:
        raise ValueError("missing connector lemma")
    t = Trace(library)
    result = t.named("connect")
    for prefix in prefixes:
        claim = atom(prefix + "request", BOOL, const(prefix + "body", BYTES))
        if dest(result.term, "==>", 2)[0] != claim:
            raise ValueError(f"unexpected connector premise for {prefix}")
        name = prefix + "implementation"
        library[name] = claim
        result = t.mp(result, t.named(name))
    if result.term != atom("chained", BOOL, const("combined", BYTES)):
        raise ValueError("expected connector conclusion chained combined")
    t.write(output, result)


def write(folder, components, connector, start=0, *, base):
    components = list(components)
    prefixes = [prefix for prefix, _ in components]
    if not prefixes or len(set(prefixes)) != len(prefixes):
        raise ValueError("expected distinct component prefixes")
    if not all(re.fullmatch(r"[a-zA-Z_][a-zA-Z_0-9]*", prefix) for prefix in prefixes):
        raise ValueError("invalid component prefix")
    if not 0 <= start < 64 or sorted(folder.glob("*.holproof")) != [
        folder / f"{i:03}.holproof" for i in range(start)
    ]:
        raise ValueError("expected a contiguous proof prefix")
    folder.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=folder) as work:
        files = []

        def slot():
            index = start + len(files)
            if index >= 64:
                raise ValueError("no room for the composite proof")
            path = Path(work) / f"{index:03}.holproof"
            files.append(path)
            return path

        data = connector.read_bytes()
        if b"\ndefine combined " not in data:
            raise ValueError("missing combined image definition")
        for prefix, source in components:
            part = Component(prefix)
            part.append(source, slot)
            if b"body_def" not in part.facts:
                data = re.sub(
                    rb"(?m)^NAMED " + part.prefix + rb"body_def$",
                    b"DEF " + part.prefix + b"body",
                    data,
                )
        if b"\ntheorem " in data:
            if data.count(b"\ntheorem ") != 1 or b"\ntheorem connect " not in data:
                raise ValueError("unexpected connector export")
            data = data.replace(b"\nlemma connect ", b"\nlemma connect_local ")
            data = data.replace(b"\ntheorem connect ", b"\nlemma connect ")
        link = slot()
        link.write_bytes(data)
        close(base, link, prefixes, slot())
        for path in files:
            path.rename(folder / path.name)
    return start + len(files)
