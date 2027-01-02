from io import BytesIO
import os
from pathlib import Path
import shutil
import socket
import struct
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from kv import OK, PEL, PROJECT, bulk, connect, contents, exchange, limit_writes, receive, request, running, snapshot


DUMP = PROJECT.with_name("kv_dump")
BLOCK = bytes(range(256))
BINARY = [(b"", b""), (b"k\0\r\n\xff", b"\0$4\r\nPING\r\n"), (BLOCK * 4, BLOCK * 512)]


def full(extra=0):
    pairs = [(bytes([i]), BLOCK * 512) for i in range(7)]
    remaining = 1048576 - len(snapshot(pairs + [(b"x", b"")]))
    return pairs + [(b"x", b"v" * (remaining + extra))]


def state(path):
    info = path.stat()
    return info.st_ino, info.st_mode, info.st_mtime_ns, path.read_bytes()


class Dump(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        folder = tempfile.TemporaryDirectory()
        cls.addClassCleanup(folder.cleanup)
        cls.tools = []
        for mode, flags in (("default", []), ("ordinary", ["--without-search"])):
            dump = Path(folder.name) / mode
            server = Path(folder.name) / (mode + "-server")
            for project, exe in ((DUMP, dump), (PROJECT, server)):
                subprocess.run([PEL, "build", project, *flags, "-o", exe],
                               cwd=folder.name, check=True, timeout=90)
            cls.tools.append((dump, server))

    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.work = Path(folder.name)
        self.source = self.work / "source snapshot"

    def check_stream(self, data, pairs):
        pending = dict(pairs)
        stream = BytesIO(data)
        while pending:
            self.assertEqual(stream.readline(), b"*3\r\n")
            cmd = bulk(b"SET")
            self.assertEqual(stream.read(len(cmd)), cmd)
            header = stream.readline()
            key = stream.read(int(header[1:-2]))
            self.assertEqual(header + key + stream.read(2), bulk(key))
            self.assertIn(key, pending)
            value = bulk(pending.pop(key))
            self.assertEqual(stream.read(len(value)), value)
        self.assertEqual(stream.read(), b"")

    def test_binary_stream_and_limits(self):
        many = [(bytes([i]), bytes([255 - i])) for i in range(256)]
        self.assertEqual(len(snapshot(full())), 1048576)
        for pairs in ([], BINARY, many, full()):
            self.source.write_bytes(snapshot(pairs))
            before = state(self.source)
            for dump, _ in self.tools:
                with self.subTest(mode=dump.name, keys=len(pairs)):
                    result = subprocess.run([dump, self.source], capture_output=True, timeout=10)
                    self.assertEqual((result.returncode, result.stderr), (0, b""))
                    self.check_stream(result.stdout, pairs)
                    self.assertEqual(state(self.source), before)

    def test_pipe_into_empty_server_and_reopen(self):
        self.source.write_bytes(snapshot(BINARY))
        self.source.chmod(0o400)
        before = state(self.source)
        for dump, server in self.tools:
            target = self.work / dump.name
            with self.subTest(mode=dump.name):
                with running(server, target) as port, connect(port) as peer:
                    with subprocess.Popen([dump, self.source], stdout=subprocess.PIPE,
                                          stderr=subprocess.PIPE) as child:
                        with peer.makefile("wb") as writer:
                            shutil.copyfileobj(child.stdout, writer, 8192)
                        self.assertEqual(child.wait(timeout=10), 0)
                        self.assertEqual(child.stderr.read(), b"")
                    peer.shutdown(socket.SHUT_WR)
                    self.assertEqual(receive(peer), OK * len(BINARY))
                self.assertEqual(contents(target), dict(BINARY))
                with running(server, target) as port:
                    gets = b"".join(request(b"GET", key) for key, _ in BINARY)
                    self.assertEqual(exchange(port, gets), b"".join(bulk(value) for _, value in BINARY))
                self.assertEqual(state(self.source), before)

    def test_invalid_snapshot_never_emits_a_prefix(self):
        valid = snapshot(BINARY)
        duplicate = snapshot(BINARY + [(b"", b"again")])
        late = snapshot(BINARY + [(b"", b"")])[:-8] + struct.pack("<II", 0xffffffff, 0xffffffff)
        invalid = [
            b"", b"PKV1", b"PKV2" + valid[4:], valid[:-1], valid + b"!", duplicate, late,
            snapshot([(b"x" * 1025, b"")]), snapshot([(b"", b"x" * 131073)]),
            snapshot([(i.to_bytes(2, "little"), b"") for i in range(257)]), snapshot(full(1)),
        ]
        for i, data in enumerate(invalid):
            self.source.write_bytes(data)
            before = state(self.source)
            for dump, _ in self.tools:
                with self.subTest(mode=dump.name, case=i):
                    result = subprocess.run([dump, self.source], capture_output=True, timeout=10)
                    self.assertEqual((result.returncode, result.stdout, result.stderr),
                                     (1, b"", b"kv_dump: invalid snapshot\n"))
                    self.assertEqual(state(self.source), before)

    def test_usage_and_missing_path(self):
        for dump, _ in self.tools:
            with self.subTest(mode=dump.name):
                for args in ([], [self.source, self.source]):
                    result = subprocess.run([dump, *args], capture_output=True, timeout=5)
                    self.assertEqual((result.returncode, result.stdout, result.stderr),
                                     (1, b"", b"usage: kv_dump SNAPSHOT\n"))
                result = subprocess.run([dump, self.source], capture_output=True, timeout=5)
                self.assertEqual((result.returncode, result.stdout, result.stderr),
                                 (1, b"", b"kv_dump: cannot read snapshot (error 2)\n"))
                self.assertFalse(self.source.exists())

    def test_short_write_and_closed_pipe(self):
        pair = BINARY[-1]
        self.source.write_bytes(snapshot([pair]))
        before = state(self.source)
        for dump, _ in self.tools:
            output = self.work / dump.name
            with self.subTest(mode=dump.name):
                with output.open("wb") as dest:
                    result = subprocess.run([dump, self.source], stdout=dest, stderr=subprocess.PIPE,
                                            preexec_fn=limit_writes, timeout=5)
                self.assertEqual(result.returncode, 1)
                self.assertIn(b"kv_dump: cannot write RESP stream", result.stderr)
                self.assertEqual(output.read_bytes(), request(b"SET", *pair)[:32])
                reader, writer = os.pipe()
                os.close(reader)
                with os.fdopen(writer, "wb") as pipe:
                    result = subprocess.run([dump, self.source], stdout=pipe, stderr=subprocess.PIPE,
                                            restore_signals=False, timeout=5)
                self.assertEqual(result.returncode, 1)
                self.assertIn(b"kv_dump: cannot write RESP stream", result.stderr)
                self.assertEqual(state(self.source), before)


if __name__ == "__main__":
    unittest.main()
