from contextlib import nullcontext
from copy import deepcopy
from functools import lru_cache
import shutil
import struct
import subprocess
import tempfile
from pathlib import Path

import objects
from check import linked, still
from contract import Unsaid, declarations, functions
from verify import Disagreement, Rejected, Undecided, destination, digest


def declared(text, *, reader=None):
    try:
        source = text.decode("ascii")
    except UnicodeError:
        raise Rejected("the component declaration must be ASCII") from None
    items = declarations(source, reader=reader)
    if len(items.functions) != 1 or items.lemmas:
        raise Rejected("choose a file with a single function declaration")
    pages = functions(source, declared=items)
    if len(pages) != 1:
        raise Rejected("expected a single contract")
    page = next(iter(pages.values()))
    page.sure(reader=reader)
    return page


@lru_cache(maxsize=2)
def _index(data, executable, mirrors, retained):
    if data.startswith(objects.ELF):
        kind = struct.unpack_from("<H", data, 16)[0]
        if kind not in ((2, 3) if executable else (1,)):
            raise Rejected("expected an ELF executable" if executable else "expected an ELF object")
        if not executable:
            at, width, count = struct.unpack_from("<Q10xHH", data, 40)
            if width != 64 or not count:
                raise Rejected("expected ELF sections")
            for row in linked.table(data, at, count, "IIQQQQIIQQ"):
                if row[1] in (9, 19) or row[1] == 4 and (row[5] % 24 or row[9] != 24):
                    raise Rejected("unsupported ELF relocation section")
    elif data.startswith(objects.MACHO):
        if struct.unpack_from("<I", data, 12)[0] != (2 if executable else 1):
            raise Rejected("expected a Mach-O executable" if executable else "expected a Mach-O object")
    else:
        raise Rejected("expected a single AArch64 object or executable")
    index = {}
    for name, start, end, marks in objects.functions(data, mirrors=mirrors, retained=retained):
        index[name] = None if name in index else (start, end, tuple(marks))
    return index


def retained_names(data):
    try:
        return _index(data, True, False, True).keys()
    except (IndexError, ValueError, struct.error, objects.Unread):
        raise Rejected("cannot read the executable's function names") from None


class Relocation(Rejected):
    pass


class MissingSymbol(Rejected):
    pass


def extract(data, name, executable=False, *, mirrors=False, retained=False):
    data = bytes(data)
    try:
        symbols = _index(data, executable, mirrors, retained and executable)
        entry = symbols.get(name)
        if entry is None:
            error = Rejected if name in symbols else MissingSymbol
            raise error(f"missing or ambiguous symbol '{name}'")
        start, end, marks = entry
        if not (0 <= start < end <= len(data)) or start % 4 or end % 4:
            raise Rejected(f"invalid extent for '{name}'")
        if any(0 <= spot < end - start for spot in marks):
            raise Relocation(f"relocation in '{name}'")
        return start, data[start:end]
    except (IndexError, ValueError, struct.error, objects.Unread):
        raise Rejected(f"cannot extract '{name}'") from None


def alignment(data, at, end, extra):
    size = len(extra)
    if size < 16 and extra == objects.NOP * (size // 4):
        return True
    if size >= 64 or size % 4 or any(extra) or at + size >= end:
        return False
    sections, _, rows = objects.apple_symbols(data)
    for index, row in enumerate(sections, 1):
        section, segment, address, length, offset, power = row[:6]
        if (objects.word(segment), objects.word(section)) != ("__TEXT", "__text"):
            continue
        if not offset <= at < end < offset + length:
            continue
        following = address + end - offset
        widths = (1 << n for n in range(4, min(power, 6) + 1))
        if not any(size < width and following % width == 0 for width in widths):
            continue
        return any(s[2] == index and s[4] == following for s in rows)
    return False


def show_padding(site, prefix=""):
    if site["padding"]:
        print(f"{prefix}the next {site['padding']} bytes are alignment padding outside this proof", flush=True)


def trailing_padding(data, at, end, extra):
    last = extra[-4:]
    if last not in (objects.NOP, bytes(4)):
        return 0
    size = 4
    while size < min(len(extra), 64) and extra[-size - 4:-size] == last:
        size += 4
    return size if alignment(data, at, end, extra[-size:]) else 0


def match(data, name, image, *, prefix=False, retained=False):
    elf = prefix and data.startswith(objects.ELF)
    at, actual = extract(data, name, True, mirrors=elf, retained=retained)
    if prefix and len(actual) < len(image) and data.startswith(image, at):
        raise Rejected(f"the {len(image)} proved bytes extend beyond the {len(actual)} bytes of '{name}'")
    target = actual if elf else image
    try:
        platform = linked.check(data, name, target)
    except (ValueError, struct.error) as exc:
        raise Rejected(f"cannot place '{name}' in the program: {exc}") from None
    if not actual.startswith(image):
        raise Rejected(f"different code at '{name}'")
    extra = actual[len(image):]
    site = dict(name=name, at=at, bytes=len(image), padding=0, platform=platform, sha256=digest(data))
    if extra and platform == "macos-arm64":
        site["padding"] = trailing_padding(data, at, at + len(actual), extra)
    if behind := len(extra) - site["padding"]:
        if not prefix:
            raise Rejected(f"unexpected instructions after '{name}'")
        site.update(coverage="prefix", behind=behind, placement="local" if platform == "linux-arm64" else "receiver")
    return site


def confirm(receipt, program):
    if (receipt.get("Linked") != program["sha256"] or receipt.get("Symbol") != program["name"]
            or receipt.get("Platform") != program["platform"]):
        raise Rejected("the receipt does not match the selected executable and name")


def witness(tool, policy):
    if not tool.is_file():
        return None
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder) / "request.peli"
        path.write_text(policy)
        proposed = subprocess.run([tool, "proposal", "--policy", path], capture_output=True)
    if proposed.returncode == 1:
        return None
    proposed.check_returncode()
    return proposed.stdout


def selected(data, page):
    offset, image = extract(data, page.name)
    if page.stack == "0" and (cause := still.moved(image)):
        raise Rejected(f"the zero stack condition requires a stable stack pointer: {cause}")
    if page.macos and not data.startswith(objects.MACHO):
        raise Rejected("a macOS declaration needs a macOS object")
    return offset, image


def receive(session, bundle, text, data, program):
    return _receive(session, bundle, text, data, program, declared(text))


def receive_group(session, bundle, files, data, program):
    reports = []
    selected = {}
    for file in files:
        report = {"scope": "component", "file": str(file), "program_status": "open"}
        reports.append(report)
        try:
            text = file.read_bytes()
            page = declared(text)
        except (OSError, Rejected, Unsaid) as error:
            report["component"] = {"accepted": False, "reason": str(error)}
            continue
        if page.name in selected:
            raise Rejected(f"duplicate declaration for '{page.name}'")
        report["symbol"] = page.name
        selected[page.name] = page, text, report

    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder) / "program"
        path.write_bytes(program)
        for name, (page, text, report) in selected.items():
            try:
                proof = bundle / "symbols" / name
                report["component"] = _receive(session, proof, text, data, program, page, path=path)
            except (OSError, Rejected, Unsaid, Disagreement, Undecided) as error:
                report["component"] = {"accepted": False, "reason": str(error)}
    return reports


def _receive(session, bundle, text, data, program, page, place=None, path=None):
    offset, image = selected(data, page)
    if (bundle / "body.bin").read_bytes() != image:
        raise Rejected(f"the bundle must contain the entire object symbol '{page.name}'")
    result = {"object": dict(sha256=digest(data), at=offset, name=page.name, bytes=len(image))}
    with tempfile.TemporaryDirectory() if path is None else nullcontext() as folder:
        location = None
        if program is not None:
            if data[:4] != program[:4]:
                raise Rejected("object and program target different systems")
            result["program"] = match(program, page.name, image)
            if path is None:
                path = Path(folder) / "linked"
                path.write_bytes(program)
            location = path, page.name
        if place is None:
            receipt = session.receive(None, bundle, image=image, interface=text, linked=location)
        else:
            receipt = place(location)
    if not receipt["OK"] or receipt.get("Image") != digest(image) or receipt.get("Interface") != digest(text):
        raise Rejected("the receipt does not match the selected contract and image")
    if program is not None:
        confirm(receipt, result["program"])
    return {"accepted": True, "receipt": receipt, **result}


class LinkedProof:
    def __init__(self, directory, *, watch=False):
        self.watch = watch
        self.place = None
        self.checked = None
        self.bundle = Path(directory) / "proof"
        self.declaration = lru_cache(maxsize=1)(declared)
        self.last = None

    def check(self, session, text, data, linked, produce, *, symbol=None, path=None):
        finish = self.prepare(session, text, data, produce, symbol=symbol)
        program = linked()
        return finish(program, path), program

    def prepare(self, session, text, data, produce, *, symbol=None):
        self.pending = ticket = object()
        reader = session.compiler.read_contract if self.watch else None
        page = self.declaration(text, reader=reader)
        if symbol is not None and page.name != symbol:
            raise Rejected(f"expected a contract for '{symbol}', received '{page.name}'")
        _, image = selected(data, page)
        key = session, text, image
        reused = self.last == key
        self.last = None
        if not reused:
            self.place = None
            self.checked = None
            self.bundle.parent.mkdir(parents=True, exist_ok=True)
            if self.bundle.exists():
                shutil.rmtree(self.bundle)
            produce(deepcopy(page), image, self.bundle)
            if self.watch:
                self.place = session.linked_claim(self.bundle, text, image)

        def finish(program, path=None):
            if self.pending is not ticket:
                raise Rejected("this component check has already finished or been replaced")
            self.pending = None
            if self.checked and self.checked[:2] == (data, program):
                self.last = key
                return dict(deepcopy(self.checked[2]), proof_reused=True, receipt_reused=True)
            answer = _receive(session, self.bundle, text, data, program, page, self.place, path)
            self.last = key
            if self.watch:
                self.checked = data, program, deepcopy(answer)
            return dict(answer, proof_reused=reused)

        return finish


def export(output, exports, data, program):
    path = destination(output)
    with tempfile.TemporaryDirectory(dir=path.parent) as temp:
        target = Path(temp) / "bundle"
        for name, bundle, declaration in exports:
            dest = target if len(exports) == 1 else target / "symbols" / name
            if dest.exists():
                raise Rejected(f"cannot distinguish '{name}' on this file system")
            shutil.copytree(bundle, dest)
            if declaration is not None:
                (dest / "contract.peli").write_bytes(declaration)
        (target / "component.o").write_bytes(data)
        (target / "program").write_bytes(program)
        target.rename(path)
