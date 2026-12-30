from hashlib import sha256
import json
from pathlib import Path
import struct
import subprocess
import tempfile
import unittest
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

ROOT = Path(__file__).resolve().parents[2]
PEL = ROOT / "bin/pel"
PROJECT = ROOT / "examples/zipstat"
INVALID = (1, b"", b"zipstat: unreadable or unsupported ZIP32 directory\n")


class Zipstat(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        folder = tempfile.TemporaryDirectory()
        cls.addClassCleanup(folder.cleanup)
        cls.work = Path(folder.name)
        cls.program = cls.work / "zipstat"
        cls.ordinary = cls.work / "ordinary"
        cls.objects = cls.work / "objects"
        subprocess.run([PEL, "build", PROJECT, "--objects", cls.objects, "-o", cls.program],
                       cwd=cls.work, check=True, timeout=90)
        subprocess.run([PEL, "build", PROJECT, "--without-search", "-o", cls.ordinary],
                       cwd=cls.work, check=True, timeout=90)
        cls.sample = cls.work / "mixed archive.zip"
        with ZipFile(cls.sample, "w", allowZip64=False) as archive:
            archive.writestr("docs/", b"")
            item = ZipInfo("docs/café.txt")
            item.extra = struct.pack("<HH", 0xCAFE, 2) + b"\0\xff"
            item.comment = b"note\0"
            archive.writestr(item, b"Pel\n" * 64, compress_type=ZIP_DEFLATED)
            archive.writestr("docs/data.bin", b"\0\xff")

    def expect(self, path, expected):
        for tool in (self.program, self.ordinary):
            with self.subTest(tool=tool.name):
                result = subprocess.run([tool, path], capture_output=True, timeout=5)
                self.assertEqual((result.returncode, result.stdout, result.stderr), expected)

    def test_report(self):
        with ZipFile(self.sample) as archive:
            packed = sum(item.compress_size for item in archive.infolist())
        report = (b"entries\t3\ndirectories\t1\nstored\t2\ndeflated\t1\n"
                  b"compressed_bytes\t%d\nuncompressed_bytes\t258\nlargest_bytes\t256\n" % packed)
        self.expect(self.sample, (0, report, b""))
        empty = self.work / "empty.zip"
        with ZipFile(empty, "w"):
            pass
        zeros = b"".join(line.split(b"\t")[0] + b"\t0\n" for line in report.splitlines())
        self.expect(empty, (0, zeros, b""))

    def test_invalid_directory(self):
        path = self.work / "bad.zip"
        self.expect(path, INVALID)
        raw = self.sample.read_bytes()
        with ZipFile(self.sample) as archive:
            start = archive.start_dir
        short = bytearray(raw[:start + 45] + raw[-22:])
        struct.pack_into("<I", short, len(short) - 10, 45)
        path.write_bytes(short)
        self.expect(path, INVALID)
        for offset, value in [(0, 0), (8, 8), (10, 12), (28, 0), (30, 65535), (32, 65535)]:
            with self.subTest(offset=offset):
                data = bytearray(raw)
                struct.pack_into("<H", data, start + offset, value)
                path.write_bytes(data)
                self.expect(path, INVALID)

    def test_linked_entry_end(self):
        def report(*args, status=0):
            result = subprocess.run([PEL, *args, "--json"], cwd=self.work, capture_output=True, timeout=180)
            self.assertEqual(result.returncode, status, (result.stdout[-600:], result.stderr[-600:]))
            return json.loads(result.stdout)

        proof = self.work / "proof"
        checked = report("check", PROJECT, "entry_end", "--exact-result", "--out", proof)
        self.assertTrue(checked["exact_result"] and checked["component"]["accepted"])
        self.assertEqual(checked["program_status"], "open")
        self.assertGreater(checked["direct_branches"], 0)
        declaration = PROJECT / "entry_end.peli"
        obj = self.objects / "pel.program.o"
        inputs = ["--object", obj, "--program", self.program]
        verified = report("verify", proof, declaration, *inputs)
        self.assertTrue(verified["accepted"])
        receipt = verified["receipt"]
        self.assertEqual(receipt["Mode"], "received")
        self.assertEqual(receipt["Symbol"], "entry_end")
        self.assertEqual(receipt["Linked"], sha256(self.program.read_bytes()).hexdigest())
        self.assertEqual(receipt["Interface"], sha256(declaration.read_bytes()).hexdigest())
        self.assertEqual(verified["object"]["sha256"], sha256(obj.read_bytes()).hexdigest())

        wrong = self.work / "wrong.peli"
        text = declaration.read_text()
        self.assertIn("result.1 == 22", text)
        wrong.write_text(text.replace("result.1 == 22", "result.1 == 34", 1))
        refused = report("verify", proof, wrong, *inputs, status=1)
        self.assertFalse(refused["accepted"])
        self.assertNotIn("receipt", refused)
        self.assertIn("contract", refused["reason"])


if __name__ == "__main__":
    unittest.main()
