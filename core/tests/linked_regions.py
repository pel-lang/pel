import hashlib
import json
from pathlib import Path
from struct import pack, pack_into
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from linked_interval import FUNCTION, READERS, elf as split_elf, literal_proof
from linked_names import DOTTED, FORMATS, OTHER, TEXT, elf


def record(offset, body):
    return pack("<II", offset, len(body)) + body


CONSTANTS = pack("<III", 0xD10043FF, 0xD65F03C0, 0x91000240)


def constants(mac, *, next_offset=20, writable=False):
    base, at = 0x400000, 384
    parts = FUNCTION + bytes(4) + CONSTANTS
    labels = bytearray(b"\0.rodata\0")
    entries = bytearray() if mac else bytearray(24)
    for name, kind, section, offset, size in (
        ("first", 2, 1, 0, 8), ("pel.bytes.0", 1, 2, 12, 8), ("last", 1, 2, next_offset, 4),
    ):
        if mac:
            entries += pack("<IBBHQ", len(labels), 14, section, 0, base + offset)
            labels += b"_"
        else:
            entries += pack("<IBBHQQ", len(labels), kind, 0, section, base + offset, size)
        labels += name.encode("ascii") + b"\0"
    table = at + len(parts)
    if mac:
        header = pack("<8I", 0xFEEDFACF, 0x100000C, 0, 2, 2, 256, 0, 0)
        header += pack(
            "<II16sQQQQIIII", 0x19, 232, b"__TEXT", base, len(parts), at, len(parts),
            7 if writable else 5, 5, 2, 0,
        )
        for label, offset, size in ((b"__text", 0, 8), (b"__const", 12, 12)):
            header += pack(
                "<16s16sQQI28x", label, b"__TEXT", base + offset, size, at + offset,
            )
        header += pack("<6I", 2, 24, table, 3, table + len(entries), len(labels))
        return header.ljust(at, b"\0") + parts + entries + labels
    header = pack(
        "<16sHHIQQQIHHHHHH", b"\x7fELF\x02\x01\x01", 2, 183, 1, base,
        64, table, 0, 64, 56, 2, 64, 5, 3,
    )
    sections = bytes(64)
    for name, offset, size, flags, mode in ((0, 0, 8, 6, 5), (1, 12, 12, 2, 6 if writable else 4)):
        va = base + offset
        header += pack("<IIQQQQQQ", 1, mode, at + offset, va, va, size, size, 4)
        sections += pack("<IIQQQQIIQQ", name, 1, flags, va, at + offset, size, 0, 0, 4, 0)
    start = table + 5 * 64
    sections += pack("<IIQQQQIIQQ", 0, 3, 0, 0, start + len(entries), len(labels), 0, 0, 1, 0)
    sections += pack("<IIQQQQIIQQ", 0, 2, 0, 0, start, len(entries), 3, 1, 8, 24)
    return header.ljust(at, b"\0") + parts + sections + entries + labels


class LinkedRegions(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.directory = Path(temp.name)
        self.program = self.directory / "program"

    def proof(self, image):
        directory = Path(tempfile.mkdtemp(dir=self.directory))
        claim, package = literal_proof(directory, image)
        pin = json.loads(subprocess.check_output([*READERS[0], "--identify", claim]))["Claim"]
        self.verify = ("--verify", claim, pin, package)
        self.bare = json.loads(subprocess.check_output([*READERS[0], *self.verify]))
        self.assertEqual(self.bare["Bytes"], len(image))
        self.assertEqual(self.bare["Image"], hashlib.sha256(image).hexdigest())
        self.assertFalse({"Regions", "Symbol", "Split", "FirstSymbol", "SecondSymbol"} & self.bare.keys())

    def readers(self, args, expected=None, reject=None):
        for command in READERS:
            with self.subTest(reader=command[0]):
                done = subprocess.run([*command, *args], capture_output=True, timeout=120)
                message = done.stdout + done.stderr
                if reject is None:
                    self.assertEqual(done.returncode, 0, message)
                    self.assertEqual(json.loads(done.stdout), expected)
                else:
                    self.assertIn(done.returncode, (1, 2), message)
                    self.assertIn(reject, message)
                    self.assertNotIn(b"panic:", message)
                    self.assertNotIn(b"Traceback", message)

    def check(self, program, names, regions=None, *, reject=None, still=False):
        self.program.write_bytes(program)
        args = (*self.verify, "--regions", self.program, names)
        if still:
            args = ("--still", *args)
        expected = None
        if regions:
            expected = dict(
                self.bare, Linked=hashlib.sha256(program).hexdigest(),
                Platform="linux-arm64" if program.startswith(b"\x7fELF") else "macos-arm64",
                Regions=[dict(Symbol=n, Offset=o, Bytes=b) for n, o, b in regions],
            )
        self.readers(args, expected, reject)

    def test_receipt_and_independent_ranges(self):
        self.proof(record(0, FUNCTION) + record(12, OTHER) + record(28, FUNCTION))
        names = "first," + DOTTED + ",last"
        regions = [("first", 0, 8), (DOTTED, 12, 16), ("last", 28, 8)]
        for platform, make, prefix in FORMATS:
            with self.subTest(platform=platform):
                data = make([(prefix + name, code) for name, code in (
                    ("first", FUNCTION), ("gap", bytes(4)), (DOTTED, OTHER), ("last", FUNCTION),
                )])
                self.check(data, names, regions, still=True)
                for offset in (0, 8, 12, 32):
                    changed = bytearray(data)
                    changed[TEXT + offset] ^= 1
                    if offset == 8:
                        self.check(changed, names, regions)
                    else:
                        self.check(changed, names, reject=b"linked bytes differ")
                self.check(data, "last," + DOTTED + ",first", reject=b"region offset differs")
                self.check(data, "first,absent,last", reject=b"ambiguous linked symbol")

    def test_only_virtual_displacements(self):
        self.proof(record(0, FUNCTION) + record(12, FUNCTION))
        regions = [("first", 0, 8), ("second", 12, 8)]
        self.check(split_elf(virtual_gap=4, file_gap=8), "first,second", regions)
        shared = bytearray(split_elf(virtual_gap=4))
        pack_into("<Q", shared, 64 + 56 + 8, 192)
        pack_into("<Q", shared, 256 + 2 * 64 + 24, 192)
        self.check(shared, "first,second", regions)
        for gap in (0, 8, (1 << 32) + 4):
            self.check(split_elf(virtual_gap=gap), "first,second", reject=b"region offset differs")
        for options, message in (
            (dict(mode=7), b"executable"), (dict(duplicate=True), b"ambiguous linked symbol"),
            (dict(second_size=4), b"proved size"),
        ):
            self.check(split_elf(virtual_gap=4, **options), "first,second", reject=message)

    def test_large_offsets_are_data(self):
        for offset in (0x91000240, 0xFFFFFFFC):
            self.proof(record(0, FUNCTION) + record(offset, FUNCTION))
            self.check(
                split_elf(virtual_gap=offset - len(FUNCTION)), "first,second",
                [("first", 0, 8), ("second", offset, 8)], still=True,
            )
        self.proof(record(0, FUNCTION) + record(0xFFFFFFFC, FUNCTION) + record(4, FUNCTION))
        self.check(split_elf(), "first,second,last", reject=b"nonoverlapping")

    def test_region_counts_and_names(self):
        for count in (1, 32):
            names = [f"part.{i}" for i in range(count)]
            self.proof(b"".join(record(i * 8, FUNCTION) for i in range(count)))
            data = elf([(name, FUNCTION) for name in names])
            self.check(data, ",".join(names), [(name, i * 8, 8) for i, name in enumerate(names)])
        for selection in ("", "a,", "a,,b", "a,a", "a, b", ".a", "a..b", "a" * 256, ",".join(names + ["b"])):
            self.check(data, selection, reject=b"distinct valid symbols")
        self.check(data, "part.0", reject=b"unexpected bytes")

    def test_malformed_proved_records(self):
        first = record(0, FUNCTION)
        for image, message in (
            (record(4, FUNCTION), b"start at zero"),
            (first, b"missing region header"),
            (first + bytes(4), b"missing region header"),
            (first + record(4, FUNCTION), b"nonoverlapping"),
            (first + record(10, FUNCTION), b"aligned"),
            (first + record(8, b""), b"region length"),
            (first + pack("<II", 8, 2) + bytes(4), b"region length"),
            (first + pack("<II", 8, 0xFFFFFFFC), b"region length"),
            (first + record(8, FUNCTION) + bytes(4), b"unexpected bytes"),
        ):
            with self.subTest(image=image.hex()):
                self.proof(image)
                self.check(split_elf(), "first,second", reject=message)

    def test_proof_and_one_shot_selection(self):
        image = record(0, FUNCTION)
        self.proof(image)
        _, claim, pin, package = self.verify
        regions = ("--regions", self.program, "first")
        self.program.write_bytes(split_elf())
        for args in (
            ("--batch", *regions), ("--serve", claim, pin, *regions),
            (*self.verify, *regions, *regions), (*self.verify, *regions, "--linked", self.program, "first"),
        ):
            self.readers(args, reject=b"")
        self.readers(("--verify", claim, "0" * 64, package, *regions), reject=b"selected claim")
        (package / "body.bin").write_bytes(record(0, OTHER[:8]))
        self.readers((*self.verify, *regions), reject=b"submitted image differs")
        (package / "body.bin").write_bytes(image)
        proof = package / "000.holproof"
        proof.write_bytes(proof.read_bytes().removesuffix(b"end\n"))
        self.readers((*self.verify, *regions), reject=b"cut short")

    def test_still_checks_later_code(self):
        code = pack("<II", 0xD10043FF, 0xD65F03C0)
        self.proof(record(0, FUNCTION) + record(8, code))
        data = elf([("first", FUNCTION), ("last", code)])
        self.check(data, "first,last", [("first", 0, 8), ("last", 8, 8)])
        self.check(data, "first,last", still=True, reject=b"moves the stack pointer")

    def test_read_only_constants(self):
        self.proof(record(0, FUNCTION) + record(12, CONSTANTS[:8]) + record(20, CONSTANTS[8:]))
        names = "first,@pel.bytes.0,@last"
        regions = [("first", 0, 8), ("@pel.bytes.0", 12, 8), ("@last", 20, 4)]
        for mac in (False, True):
            program = constants(mac)
            self.check(program, names, regions, still=True)
            changed = bytearray(program)
            changed[program.index(CONSTANTS) + 8] ^= 1
            self.check(changed, names, reject=b"linked bytes differ for last")
            self.check(constants(mac, writable=True), names, reject=b"read-only data mapping")
            for start in (12, 16):
                self.check(constants(mac, next_offset=start), names, reject=b"overlapping data symbols")
            self.check(program, names.replace("@", ""), reject=b"")
        for invalid in ("@first,@pel.bytes.0,@last", "first,@first,@last", "first,@@x,@last"):
            self.check(program, invalid, reject=b"distinct valid symbols")
        self.readers((*self.verify, "--linked", self.program, "@first"), reject=b"invalid symbol name")

    def test_constant_offset_from_code(self):
        self.proof(record(0, FUNCTION) + record(12, CONSTANTS[:8]) + record(24, CONSTANTS[8:]))
        for mac in (False, True):
            self.check(constants(mac), "first,@pel.bytes.0,@last", reject=b"linked region offset differs for @last")

    def test_constant_extent(self):
        self.proof(record(0, FUNCTION) + record(12, CONSTANTS[:4]))
        names = "first,@pel.bytes.0"
        self.check(constants(True), names, [("first", 0, 8), ("@pel.bytes.0", 12, 4)])
        self.check(constants(False), names, reject=b"ELF object of the proved size")


if __name__ == "__main__":
    unittest.main()
