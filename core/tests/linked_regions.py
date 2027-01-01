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


if __name__ == "__main__":
    unittest.main()
