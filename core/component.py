from copy import deepcopy
from functools import lru_cache
import shutil
import struct
import subprocess
import tempfile
from pathlib import Path

import objects
from check import linked, still
from contract import declarations, functions
from verify import Rejected, destination, digest


def declared(text):
    try:
        source = text.decode("ascii")
    except UnicodeError:
        raise Rejected("the component declaration must be ASCII") from None
    items = declarations(source)
    if len(items.functions) != 1 or items.lemmas:
        raise Rejected("choose a file with a single function declaration")
    pages = functions(source, declared=items)
    if len(pages) != 1:
        raise Rejected("expected a single contract")
    page = next(iter(pages.values()))
    page.sure()
    return page


def extract(data, name, executable=False):
    try:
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
        found = [row for row in objects.functions(data) if row[0] == name]
        if len(found) != 1:
            raise Rejected(f"missing or ambiguous symbol '{name}'")
        _, start, end, marks = found[0]
        if not (0 <= start < end <= len(data)) or start % 4 or end % 4:
            raise Rejected(f"invalid extent for '{name}'")
        if any(0 <= spot < end - start for spot in marks):
            raise Rejected(f"relocation in '{name}'")
        return start, data[start:end]
    except (IndexError, ValueError, struct.error, objects.Unread):
        raise Rejected(f"cannot extract '{name}'") from None


def match(data, name, image):
    at, actual = extract(data, name, True)
    try:
        platform = linked.check(data, name, image)
    except (ValueError, struct.error) as exc:
        raise Rejected(f"cannot place '{name}' in the program: {exc}") from None
    if not actual.startswith(image):
        raise Rejected(f"different code at '{name}'")
    extra = actual[len(image):]
    if extra and (platform != "macos-arm64" or len(extra) >= 16 or extra != objects.NOP * (len(extra) // 4)):
        raise Rejected(f"unexpected instructions after '{name}'")
    return dict(name=name, at=at, bytes=len(image), padding=len(extra), platform=platform, sha256=digest(data))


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


def _receive(session, bundle, text, data, program, page):
    offset, image = selected(data, page)
    if (bundle / "body.bin").read_bytes() != image:
        raise Rejected(f"the bundle must contain the entire object symbol '{page.name}'")
    result = {"object": dict(sha256=digest(data), at=offset, name=page.name, bytes=len(image))}
    with tempfile.TemporaryDirectory() as folder:
        location = None
        if program is not None:
            if data[:4] != program[:4]:
                raise Rejected("object and program target different systems")
            result["program"] = match(program, page.name, image)
            fixed = Path(folder) / "linked"
            fixed.write_bytes(program)
            location = fixed, page.name
        receipt = session.receive(None, bundle, image=image, interface=text, linked=location)
    if not receipt["OK"] or receipt.get("Image") != digest(image) or receipt.get("Interface") != digest(text):
        raise Rejected("the receipt does not match the selected contract and image")
    if program is not None and (receipt.get("Linked") != digest(program) or receipt.get("Symbol") != page.name or receipt.get("Platform") != result["program"]["platform"]):
        raise Rejected("the receipt does not match the selected executable and name")
    return {"accepted": True, "receipt": receipt, **result}


class LinkedProof:
    def __init__(self, directory):
        self.bundle = Path(directory) / "proof"
        self.declaration = lru_cache(maxsize=1)(declared)
        self.last = None

    def check(self, session, text, data, linked, produce, *, symbol=None):
        page = self.declaration(text)
        if symbol is not None and page.name != symbol:
            raise Rejected(f"expected a contract for '{symbol}', received '{page.name}'")
        _, image = selected(data, page)
        key = text, image
        reused = self.last == key
        self.last = None
        if not reused:
            self.bundle.parent.mkdir(parents=True, exist_ok=True)
            if self.bundle.exists():
                shutil.rmtree(self.bundle)
            produce(deepcopy(page), image, self.bundle)
        program = linked()
        answer = _receive(session, self.bundle, text, data, program, page)
        self.last = key
        return dict(answer, proof_reused=reused), program

    def export(self, output, data, program, *, declaration=None):
        path = destination(output)
        with tempfile.TemporaryDirectory(dir=path.parent) as temp:
            target = Path(temp) / "bundle"
            shutil.copytree(self.bundle, target)
            if declaration is not None:
                (target / "contract.peli").write_bytes(declaration)
            (target / "component.o").write_bytes(data)
            (target / "program").write_bytes(program)
            target.rename(path)
