import hashlib
import json
from pathlib import Path
from struct import pack
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from linked_interval import BIN, BODY, READERS, literal_proof
from check import linked
import component


PLAIN = "project"
DOTTED = "pel_local.project.Row.8.fn.pick"
BASE = 0x400000
TEXT = 256
OTHER = bytes.fromhex("000080d2") + BODY[4:]


def symbols(functions):
    strings = bytearray(b"\0")
    text = bytearray()
    rows = []
    for name, code in functions:
        rows.append((len(strings), BASE + len(text), len(code)))
        strings.extend(name.encode("ascii") + b"\0")
        text.extend(code)
    return bytes(strings), bytes(text), rows


def elf(functions):
    strings, text, rows = symbols(functions)
    records = bytes(24) + b"".join(
        pack("<IBBHQQ", name, 18, 0, 1, address, size) for name, address, size in rows
    )
    table = TEXT + len(text)
    start = table + 4 * 64
    file = pack(
        "<16sHHIQQQIHHHHHH", b"\x7fELF\x02\x01\x01", 2, 183, 1, BASE, 64, table,
        0, 64, 56, 1, 64, 4, 0,
    )
    file += pack("<IIQQQQQQ", 1, 5, TEXT, BASE, BASE, len(text), len(text), 4)
    sections = bytes(64)
    sections += pack("<IIQQQQIIQQ", 0, 1, 6, BASE, TEXT, len(text), 0, 0, 4, 0)
    sections += pack("<IIQQQQIIQQ", 0, 3, 0, 0, start + len(records), len(strings), 0, 0, 1, 0)
    sections += pack("<IIQQQQIIQQ", 0, 2, 0, 0, start, len(records), 2, 1, 8, 24)
    return file.ljust(TEXT, b"\0") + text + sections + records + strings


def macho(functions):
    strings, text, rows = symbols(functions)
    records = b"".join(pack("<IBBHQ", name, 15, 1, 0, address) for name, address, _ in rows)
    start = TEXT + len(text)
    file = pack("<8I", 0xFEEDFACF, 0x100000C, 0, 2, 2, 176, 0, 0)
    file += pack(
        "<II16sQQQQIIII", 0x19, 152, b"__TEXT", BASE, len(text), TEXT, len(text), 5, 5, 1, 0
    )
    file += pack(
        "<16s16sQQIIIIIIII", b"__text", b"__TEXT", BASE, len(text), TEXT, 2, 0, 0, 0x80000400, 0, 0, 0
    )
    file += pack("<6I", 2, 24, start, len(rows), start + len(records), len(strings))
    return file.ljust(TEXT, b"\0") + text + records + strings


FORMATS = (("linux", elf, ""), ("macos", macho, "_"))


class LinkedNames(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        temp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(temp.cleanup)
        directory = Path(temp.name)
        cls.claim, package = literal_proof(directory)
        cls.program = directory / "program"
        reader = READERS[0]
        pin = json.loads(subprocess.check_output([*reader, "--identify", cls.claim]))["Claim"]
        cls.verify = ("--verify", cls.claim, pin, package)
        cls.bare = json.loads(subprocess.check_output([*reader, *cls.verify]))

    def readers(self, args, *, expected=None, reject=None):
        for reader in READERS:
            with self.subTest(reader=reader[0]):
                done = subprocess.run([*reader, *args], capture_output=True, timeout=120)
                reply = done.stdout + done.stderr
                if reject is None:
                    self.assertEqual(done.returncode, 0, reply)
                    self.assertEqual(json.loads(done.stdout), expected)
                else:
                    self.assertIn(done.returncode, (1, 2), reply)
                    self.assertIn(reject, reply)
                    self.assertNotIn(b"Traceback", reply)
                    self.assertNotIn(b"panic:", reply)

    def select(self, file, symbol, *, platform=None, offset=0, reject=None):
        self.program.write_bytes(file)
        expected = None
        if reject is None:
            self.assertEqual(linked.locate(file, symbol, BODY), (platform, BASE + offset, TEXT + offset))
            expected = dict(
                self.bare, Linked=hashlib.sha256(file).hexdigest(), Platform=platform, Symbol=symbol
            )
        self.readers((*self.verify, "--linked", self.program, symbol), expected=expected, reject=reject)

    def test_literal_names(self):
        for system, make, prefix in FORMATS:
            with self.subTest(system=system):
                name = prefix + DOTTED
                file = make([(prefix + PLAIN, BODY), (name, BODY), ("_" + name, OTHER)])
                self.select(file, PLAIN, platform=system + "-arm64")
                self.select(file, DOTTED, platform=system + "-arm64", offset=len(BODY))
                self.select(file, "_" + DOTTED, reject=b"linked bytes differ")
                self.select(file, DOTTED[:-1], reject=b"ambiguous linked symbol")
                self.select(file, DOTTED.replace(".8.", ".16."), reject=b"ambiguous linked symbol")
                self.select(make([(name, BODY), (name, BODY)]), DOTTED, reject=b"ambiguous linked symbol")

    def test_native_underscore(self):
        for system, make, prefix in FORMATS:
            with self.subTest(system=system):
                file = make([("_" + prefix + DOTTED, BODY)])
                self.select(file, DOTTED, reject=b"ambiguous linked symbol")
                self.select(file, "_" + DOTTED, platform=system + "-arm64")
        self.select(macho([(DOTTED, BODY)]), DOTTED, reject=b"ambiguous linked symbol")

    def test_word_must_match_at_selected_symbol(self):
        for system, make, prefix in FORMATS:
            with self.subTest(system=system):
                file = make([(prefix + PLAIN, BODY), (prefix + DOTTED, OTHER)])
                self.select(file, DOTTED, reject=b"linked bytes differ")

    def test_object_names(self):
        for system, _, prefix in FORMATS:
            for symbol in (PLAIN, DOTTED, "_" + DOTTED):
                with self.subTest(system=system, symbol=symbol):
                    data = subprocess.check_output(
                        [BIN / "pel-receive", "--object", system, symbol], input=BODY, timeout=20
                    )
                    self.assertIn((prefix + symbol).encode() + b"\0", data)
                    self.assertEqual(component.extract(data, symbol)[1], BODY)

    def test_separate_grammars(self):
        maximum = "a." + "b" * 253
        file = elf([(maximum, BODY)])
        self.select(file, maximum, platform="linux-arm64")
        for name in (maximum + "c", ".project", "project.", "project..Row", "8.fn.pick"):
            with self.subTest(name=name):
                self.select(file, name, reject=b"invalid symbol name")
        self.readers((*self.verify, "--interval", self.program, DOTTED, PLAIN, "8"),
                     reject=b"distinct valid symbols")
        predicate = self.claim / "predicate"
        saved = predicate.read_bytes()
        try:
            predicate.write_text("literal.Row\n")
            self.readers(("--identify", self.claim), reject=b"invalid predicate name")
        finally:
            predicate.write_bytes(saved)


if __name__ == "__main__":
    unittest.main()
