import errno
import json
import os
from pathlib import Path
import struct
import subprocess
import tempfile
import time
import unittest

ROOT = Path(__file__).resolve().parents[2]


def archive(values):
    payload = b"".join(values)
    end = 16
    table = bytearray()
    for value in values:
        end += len(value)
        table.extend(struct.pack("<Q", end))
    return struct.pack("<4sIQ", b"IDX1", len(values), end) + payload + table


class IndexedFile(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        directory = tempfile.TemporaryDirectory()
        cls.addClassCleanup(directory.cleanup)
        cls.work = Path(directory.name)
        cls.tool = cls.work / "indexed_file"
        subprocess.run([ROOT / "bin/pel", "build", ROOT / "examples/indexed_file", "-o", cls.tool],
                       check=True, cwd=cls.work, timeout=60)

    def invoke(self, *args, output=b"", status=0):
        result = subprocess.run([self.tool, *args], cwd=self.work, capture_output=True, timeout=10)
        self.assertEqual(result.returncode, status, (args, result.stderr))
        self.assertEqual(result.stdout, output, args)

    def test_transfer_limit(self):
        program = ROOT / "examples/indexed_file"
        bundle = self.work / "proof"
        policy = self.work / "expected.peli"
        policy.write_text("""fn block_end(start: usize, length: usize) -> usize stack 0
    requires start <= length
    ensures length - start <= 65536 ==> result == length,
            length - start > 65536 ==> result == start + 65536;
""")

        def pel(*args):
            reply = subprocess.run([ROOT / "bin/pel", *args, "--json"], capture_output=True,
                                   cwd=self.work, timeout=90)
            self.assertEqual(reply.returncode, 0, reply.stderr[-500:] or reply.stdout[-500:])
            return json.loads(reply.stdout)

        report = pel("check", program, "block_end", "--out", bundle)
        self.assertEqual(report["program_status"], "open")
        self.assertTrue(report["component"]["accepted"])
        replay = pel("verify", bundle, policy, "--object", bundle / "component.o",
                     "--program", bundle / "program")
        self.assertTrue(replay["accepted"])

    def test_pack_and_lookup(self):
        values = [b"", bytes(range(256)), b"\0\n\xff" * 50000, b""]
        files = []
        for i, value in enumerate(values):
            path = self.work / f"input {i}"
            path.write_bytes(value)
            files.append(path)
        path = self.work / "packed"
        self.invoke("pack", path, *files, files[1])
        values.append(values[1])
        self.assertEqual(path.read_bytes(), archive(values))
        for i, value in enumerate(values):
            self.invoke("get", path, f"{i:03}", output=value)
        for index in ("", "-1", "+1", " 1", "5", str(1 << 64)):
            self.invoke("get", path, index, status=1)
        self.invoke("pack", path, status=1)
        self.assertEqual(path.read_bytes(), archive(values))

    def test_empty_and_missing(self):
        path = self.work / "empty"
        self.invoke("pack", path, path, status=1)
        self.assertFalse(path.exists())
        self.invoke("pack", path)
        self.assertEqual(path.read_bytes(), archive([]))
        self.invoke("get", path, "0", status=1)

    def test_failed_pack_leaves_no_file(self):
        folder = self.work / "new archive"
        folder.mkdir()
        first = folder / "first"
        first.write_bytes(bytes(range(256)) * 512)
        dest = folder / "index"
        self.invoke("pack", dest, first, folder / "absent", status=1)
        self.assertEqual(list(folder.iterdir()), [first])
        dest.symlink_to("absent")
        self.invoke("pack", dest, first, status=1)
        self.assertTrue(dest.is_symlink())
        self.assertEqual(set(folder.iterdir()), {first, dest})
        dest.unlink()
        self.invoke("pack", dest, first)
        self.assertEqual(dest.read_bytes(), archive([first.read_bytes()]))
        self.assertEqual(set(folder.iterdir()), {first, dest})

    def test_no_early_publication_or_replacement(self):
        folder = self.work / "writers"
        folder.mkdir()
        dest = folder / ".pel.F2a6kY"
        source = folder / "input"
        gate = folder / "gate"
        source.write_bytes(b"complete")
        os.mkfifo(gate)
        with subprocess.Popen([self.tool, "pack", dest, source, gate], cwd=self.work) as writer:
            try:
                deadline = time.monotonic() + 10
                while True:
                    try:
                        fd = os.open(gate, os.O_WRONLY | os.O_NONBLOCK)
                        break
                    except OSError as exc:
                        if exc.errno != errno.ENXIO or writer.poll() is not None or time.monotonic() > deadline:
                            raise
                        time.sleep(0.01)
                with os.fdopen(fd, "wb") as pipe:
                    self.assertFalse(dest.exists())
                    self.assertEqual(list(folder.glob(".pel.*")), [])
                    self.invoke("pack", dest, source)
                    self.assertEqual(dest.read_bytes(), archive([b"complete"]))
                    pipe.write(b"second")
                self.assertEqual(writer.wait(timeout=10), 1)
            finally:
                if writer.poll() is None:
                    writer.kill()
        self.assertEqual(dest.read_bytes(), archive([b"complete"]))
        self.assertEqual(set(folder.iterdir()), {source, gate, dest})

    def test_reject_damage_before_writing(self):
        path = self.work / "damaged"
        data = archive([b"first", b"second", b"last"])
        table = len(data) - 24
        cases = [data[:end] for end in (0, 15, 16, table, len(data) - 1)]
        cases.extend([b"!" + data[1:], data + b"x", data[:4] + b"\xff" * 4 + data[8:]])
        for offset, value in ((8, 15), (8, 1 << 63), (8, (1 << 64) - 1), (table, 15),
                              (table + 8, 20), (table + 8, table + 1), (table + 16, table - 1)):
            cases.append(data[:offset] + struct.pack("<Q", value) + data[offset + 8:])
        for damaged in cases:
            with self.subTest(damaged=damaged):
                path.write_bytes(damaged)
                self.invoke("get", path, "0", status=1)

    def test_index_size_limit(self):
        path = self.work / "many"
        values = [b""] * 65535 + [b"last"]
        path.write_bytes(archive(values))
        self.invoke("get", path, "65535", output=b"last")
        path.write_bytes(archive(values + [b""]))
        self.invoke("get", path, "65535", status=1)

    def test_read_past_a_large_sparse_value(self):
        path = self.work / "sparse"
        start = (1 << 32) + 123
        payload = b"tail\0"
        end = start + len(payload)
        with path.open("wb") as file:
            file.write(struct.pack("<4sIQ", b"IDX1", 2, end))
            file.seek(start)
            file.write(payload + struct.pack("<QQ", start, end))
        self.invoke("get", path, "1", output=payload)


if __name__ == "__main__":
    unittest.main()
