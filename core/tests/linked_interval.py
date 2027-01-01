from contextlib import closing
import hashlib
import json
from pathlib import Path
from struct import pack
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from verify import HERE, ROOT, Prover, Worker

BIN = ROOT / "target/release"
READERS = ((BIN / "pel-accept",), (sys.executable, "-IB", HERE / "check/submission.py"))
FUNCTION = bytes.fromhex("1f2003d5 c0035fd6")
BODY = FUNCTION * 2


def literal_proof(directory, body=BODY):
    claim, package = directory / "claim", directory / "package"
    claim.mkdir()
    package.mkdir()
    literal = "".join(f"Byte {n} (" for n in body) + "End" + ")" * len(body)
    theories = ROOT / "prover/theories"
    with closing(Worker(BIN / "pel-prover", "--worker")) as worker:
        prover = Prover(worker, directory)
        deps = []
        for name, inputs in (
            (
                "base",
                [(theories / (t + ".thy")).read_bytes() for t in ("bool", "num", "tree", "arith")],
            ),
            ("arm", [b"datatype bytes = End | Byte num bytes;"]),
            ("machine", [f"define expected = {literal};".encode()]),
            ("policy", [b"define literal (image:bytes) = image = expected;"]),
        ):
            node, _ = prover.build(name, deps, inputs)
            deps.append(node)
            (claim / node.path.name).write_bytes(node.path.read_bytes())
        text = f"""define tested = {literal};
theorem identity: literal tested
proof rewrite [literal_def, expected_def, tested_def] qed
"""
        node, _ = prover.build("candidate", deps, [text.encode()], "identity")
        (package / "000.holproof").write_bytes(node.path.read_bytes())
    (claim / "predicate").write_text("literal\n")
    (package / "body.bin").write_bytes(body)
    return claim, package


def elf(virtual_gap=0, file_gap=0, mode=5, duplicate=False, second_size=len(FUNCTION)):
    va, at, tables = 0x400000, 192, 256
    size = len(FUNCTION)
    addresses = (va, va + size + virtual_gap)
    offsets = (at, at + size + file_gap)
    modes = (5, mode)
    labels = b"\0first\0second\0"
    records = [bytes(24)]
    program = bytearray(
        pack(
            "<16sHHIQQQIHHHHHH",
            b"\x7fELF\x02\x01\x01",
            2,
            183,
            1,
            va,
            64,
            tables,
            0,
            64,
            56,
            2,
            64,
            5,
            3,
        )
    )
    sections = bytearray(64)
    for i in range(2):
        base, offset = addresses[i], offsets[i]
        program += pack("<IIQQQQQQ", 1, modes[i], offset, base, base, size, size, 4)
        sections += pack("<IIQQQQIIQQ", 0, 1, 6, base, offset, size, 0, 0, 4, 0)
        records.append(pack("<IBBHQQ", (1, 7)[i], 18, 0, i + 1, base, (size, second_size)[i]))
    if duplicate:
        records.append(records[-1])
    symbols = b"".join(records)
    start = tables + 5 * 64
    sections += pack("<IIQQQQIIQQ", 0, 3, 0, 0, start + len(symbols), len(labels), 0, 0, 1, 0)
    sections += pack("<IIQQQQIIQQ", 0, 2, 0, 0, start, len(symbols), 3, 1, 8, 24)
    program = program.ljust(at, b"\0") + FUNCTION + bytes(file_gap) + FUNCTION
    return bytes(program.ljust(tables, b"\0") + sections + symbols + labels)


def macho(protection=5, duplicate=False, tables=1):
    va, at = 0x100000000, 256
    labels = b"\0_first\0_second\0"
    size = len(BODY)
    records = pack("<IBBHQ", 1, 15, 1, 0, va) + pack("<IBBHQ", 8, 15, 1, 0, va + len(FUNCTION))
    if duplicate:
        records += records[:16]
    program = pack("<8I", 0xFEEDFACF, 0x100000C, 0, 2, 1 + tables, 152 + tables * 24, 0, 0)
    program += pack("<II16sQQQQIIII", 0x19, 152, b"__TEXT", va, size, at, size, 5, protection, 1, 0)
    program += pack(
        "<16s16sQQIIIIIIII", b"__text", b"__TEXT", va, size, at, 2, 0, 0, 0x80000400, 0, 0, 0
    )
    start = at + size
    program += (
        pack("<6I", 2, 24, start, len(records) // 16, start + len(records), len(labels)) * tables
    )
    return program.ljust(at, b"\0") + BODY + records + labels


class LinkedInterval(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        temp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(temp.cleanup)
        directory = Path(temp.name)
        claim, package = literal_proof(directory)
        cls.exe = directory / "program"
        pin = json.loads(subprocess.check_output([*READERS[0], "--identify", claim]))["Claim"]
        cls.request = ("--verify", claim, pin, package)
        cls.bare = json.loads(subprocess.check_output([*READERS[0], *cls.request]))

    def check(self, program, *selection, reject=None):
        self.exe.write_bytes(program)
        receipts = []
        for command in READERS:
            process = subprocess.run(
                [*command, *self.request, "--interval", self.exe, *selection],
                capture_output=True,
                timeout=120,
            )
            if reject is not None:
                self.assertIn(process.returncode, (1, 2), (command, process.stdout, process.stderr))
                message = b"rejected:" if process.returncode == 1 else b"error:"
                self.assertIn(message, process.stdout + process.stderr)
                self.assertIn(reject, process.stdout + process.stderr)
                self.assertNotIn(b"Traceback", process.stderr)
                self.assertNotIn(b"panic:", process.stderr)
            else:
                self.assertEqual(process.returncode, 0, (process.stdout, process.stderr))
                receipts.append(json.loads(process.stdout))
        if reject is None:
            self.assertEqual(*receipts)
            return receipts[0]

    def test_selection(self):
        for platform, program in (("linux-arm64", elf()), ("macos-arm64", macho())):
            with self.subTest(platform=platform):
                result = self.check(program, "first", "second", "8")
                self.assertTrue(result["Accepted"])
                self.assertEqual(result["Image"], hashlib.sha256(BODY).hexdigest())
                self.assertIs(type(result["Split"]), int)
                self.assertEqual(
                    result,
                    dict(
                        self.bare,
                        Linked=hashlib.sha256(program).hexdigest(),
                        Platform=platform,
                        FirstSymbol="first",
                        SecondSymbol="second",
                        Split=8,
                    ),
                )

    def test_reversed_identical_functions(self):
        for program in (elf(), macho()):
            with self.subTest(magic=program[:4]):
                self.check(
                    program, "second", "first", "8", reject=b"do not form the selected interval"
                )

    def test_ordinary_receipt(self):
        fields = {"FirstSymbol", "SecondSymbol", "Split", "Symbol", "Entry", "Helper", "Callee"}
        self.assertFalse(fields.intersection(self.bare))
        program = macho()
        self.exe.write_bytes(program)
        for reader in READERS:
            ordinary = json.loads(
                subprocess.check_output([*reader, *self.request, "--linked", self.exe, "first"])
            )
            self.assertEqual(
                ordinary,
                dict(
                    self.bare,
                    Symbol="first",
                    Platform="macos-arm64",
                    Linked=hashlib.sha256(program).hexdigest(),
                ),
            )

    def test_invalid_selection(self):
        for args in (
            ("first", "first", "8"),
            ("absent", "second", "8"),
            ("first", "absent", "8"),
            ("first", "second-", "8"),
            ("first", "0", "second", "8"),
            ("second", "8", "first", "0"),
            ("first", "second", "8", "--linked", self.exe, "first"),
            ("first", "second", "8", "--interval", self.exe, "first", "second", "8"),
        ):
            with self.subTest(args=args):
                self.check(elf(), *args, reject=b"")
        for split in ("0", "08", "+8", "-8", " 8", "8\n", "0x8", "2", "4", "16", "20", "1048576"):
            with self.subTest(split=split):
                self.check(macho(), "first", "second", split, reject=b"")

    def test_mappings(self):
        for problem, program, message in (
            ("address", elf(virtual_gap=4), b"do not form the selected interval"),
            ("offset", elf(file_gap=4), b"do not form the selected interval"),
            ("ELF writable", elf(mode=7), b"executable"),
            ("ELF data", elf(mode=4), b"executable"),
            ("ELF duplicate", elf(duplicate=True), b"ambiguous linked symbol"),
            ("ELF size", elf(second_size=4), b"proved size"),
            ("Mach-O writable", macho(protection=7), b"executable"),
            ("Mach-O data", macho(protection=1), b"executable"),
            ("Mach-O duplicate", macho(duplicate=True), b"ambiguous linked symbol"),
            ("Mach-O tables", macho(tables=2), b"symbol table"),
        ):
            with self.subTest(problem=problem):
                self.check(program, "first", "second", "8", reject=message)

    def test_replaced_word(self):
        for original in (elf(), macho()):
            for offset in (0, 4, 8, 12):
                with self.subTest(magic=original[:4], offset=offset):
                    changed = bytearray(original)
                    changed[original.index(BODY) + offset] ^= 1
                    symbol = b"second" if offset >= len(FUNCTION) else b"first"
                    self.check(
                        changed, "first", "second", "8", reject=b"linked bytes differ for " + symbol
                    )


if __name__ == "__main__":
    unittest.main()
