from contextlib import ExitStack
from pathlib import Path
import select
import socket
import struct
import subprocess
import sys
import tempfile
import time
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from kv import FAILED, INCOMPLETE, LOOPBACK, NIL, OK, PEL, PONG, PROJECT, PROTOCOL
from kv import bulk, connect, contents, exchange, limit_files, limit_writes, request, running, snapshot
from tcp_service import connect as buffered_connect, ended, expect

PING = request(b"PING")


class Clients(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        folder = tempfile.TemporaryDirectory()
        cls.addClassCleanup(folder.cleanup)
        cls.tools = []
        for name, flags in (("default", []), ("ordinary", ["--without-search"])):
            tool = Path(folder.name) / name
            subprocess.run([PEL, "build", PROJECT, *flags, "-o", tool],
                           cwd=folder.name, check=True, timeout=90)
            cls.tools.append(tool)

    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.work = Path(folder.name)

    def test_stalled_frame_and_recovery(self):
        key = b"\r\n\0"
        value = bytes(range(256)) * 512
        put = request(b"SET", key, value)
        get = request(b"GET", key)
        for tool in self.tools:
            path = self.work / tool.name
            with self.subTest(tool=tool.name):
                with running(tool, path) as port, connect(port) as stalled, connect(port) as other:
                    stalled.sendall(PING + put[:-1])
                    expect(stalled, PONG)
                    other.sendall(get + request(b"SET", key, b"interim") + get)
                    expect(other, NIL + OK + bulk(b"interim"))
                    self.assertEqual(contents(path), {key: b"interim"})
                    stalled.sendall(put[-1:] + get + request(b"DEL", key)[:-2])
                    stalled.shutdown(socket.SHUT_WR)
                    expect(stalled, OK + bulk(value) + INCOMPLETE)
                    ended(stalled)
                    self.assertEqual(exchange(port, PING + b"!" + request(b"DEL", key)), PONG + PROTOCOL)
                    other.sendall(get)
                    expect(other, bulk(value))
                with running(tool, path) as port:
                    self.assertEqual(exchange(port, get), bulk(value))
                    self.assertEqual(contents(path), {key: value})

    def test_slow_reader_keeps_its_reply(self):
        before = bytes(range(256)) * 512
        block = before[::-1]
        get = request(b"GET", b"version")
        count = 64
        for tool in self.tools:
            path = self.work / tool.name
            path.write_bytes(snapshot([(b"version", before), (b"block", block)]))
            with self.subTest(tool=tool.name), running(tool, path) as port:
                with buffered_connect((LOOPBACK, port), receive=32768) as slow:
                    slow.sendall(get + request(b"GET", b"block") * count + PING)
                    slow.shutdown(socket.SHUT_WR)
                    expect(slow, bulk(before)[:12])
                    self.assertEqual(exchange(port, request(b"SET", b"version", b"new") + get),
                                     OK + bulk(b"new"))
                    self.assertEqual(exchange(port, PING), PONG)
                    expect(slow, bulk(before)[12:])
                    for _ in range(count):
                        expect(slow, bulk(block))
                    expect(slow, PONG)
                    ended(slow)

    def test_full_capacity_and_reuse(self):
        for tool in self.tools:
            path = self.work / tool.name
            with self.subTest(tool=tool.name), running(tool, path, limit_files) as port, ExitStack() as live:
                waiting = []
                for i in range(16):
                    peer = live.enter_context(connect(port))
                    message = bytes([i]) * (i + 1)
                    peer.sendall(PING + request(b"PING", message)[:-1])
                    expect(peer, PONG)
                    waiting.append((peer, message))
                with connect(port) as queued:
                    queued.sendall(PING)
                    self.assertFalse(select.select([queued], [], [], 0.02)[0])
                    first, _ = waiting.pop(0)
                    first.shutdown(socket.SHUT_WR)
                    expect(first, INCOMPLETE)
                    ended(first)
                    expect(queued, PONG)
                for i in range(32):
                    with connect(port) as reset:
                        reset.sendall(PING + b"*2\r\n$4\r\nPING\r\n$")
                        expect(reset, PONG)
                        reset.setsockopt(socket.SOL_SOCKET, socket.SO_LINGER, struct.pack("ii", 1, 0))
                    self.assertEqual(exchange(port, request(b"PING", bytes([i]))), bulk(bytes([i])))
                for peer, message in waiting:
                    peer.sendall(b"\n")
                    peer.shutdown(socket.SHUT_WR)
                    expect(peer, bulk(message))
                    ended(peer)

    def test_deadlines_reclaim_partial_frames_at_capacity(self):
        for tool in self.tools:
            path = self.work / tool.name
            with self.subTest(tool=tool.name), ExitStack() as live:
                port = live.enter_context(running(tool, path, limit_files, idle_ms=600))
                active = live.enter_context(connect(port))
                idle = [live.enter_context(connect(port)) for _ in range(15)]
                for peer in idle:
                    peer.sendall(PING + request(b"SET", b"x", b"y")[:-1])
                    expect(peer, PONG)
                queued = live.enter_context(connect(port))
                queued.sendall(PING)
                self.assertFalse(select.select([queued], [], [], 0.02)[0])
                self.keep_active(active, queued)
                expect(queued, PONG)
                for peer in idle:
                    ended(peer)
                for peer in (active, queued):
                    peer.sendall(PING + request(b"GET", b"x"))
                    expect(peer, PONG + NIL)
                for _ in range(32):
                    self.assertEqual(exchange(port, PING), PONG)
                self.assertEqual(contents(path), {})

    def keep_active(self, peer, waiting):
        limit = time.monotonic() + 5
        while True:
            peer.sendall(PING)
            expect(peer, PONG)
            if select.select([waiting], [], [], 0.05)[0]:
                return
            self.assertLess(time.monotonic(), limit)

    def test_read_and_queue_during_publication(self):
        query = request(b"GET", b"state")
        for name, flags in (("default", []), ("ordinary", ["--without-search"])):
            path = self.work / (name + ".db")
            path.write_bytes(snapshot([(b"state", b"old")]))
            tool = self.work / name
            host = Path(__file__).with_name("kv_sync.c")
            subprocess.run([PEL, "build", PROJECT, *flags, "--host", host, "-o", tool],
                           cwd=self.work, check=True, timeout=90)
            with self.subTest(tool=name), ExitStack() as stack:
                gate, child = socket.socketpair()
                stack.enter_context(gate)
                stack.enter_context(child)
                gate.settimeout(5)
                port = stack.enter_context(running(tool, path, channel=child, idle_ms=800))
                a, b, reader = [stack.enter_context(connect(port)) for _ in range(3)]
                a.sendall(request(b"SET", b"state", b"new") + PING)
                expect(gate, b"S")
                b.sendall(request(b"SET", b"state", b"failed") + query)
                reader.sendall(PING + query)
                expect(reader, PONG + bulk(b"old"))
                with connect(port) as stalled:
                    stalled.sendall(PING + query[:-1])
                    expect(stalled, PONG)
                    self.keep_active(reader, stalled)
                    ended(stalled)
                self.assertEqual(contents(path), {b"state": b"old"})
                self.assertFalse(select.select([a, b, gate], [], [], 0)[0])
                gate.sendall(b"Y")
                expect(gate, b"S")
                expect(a, OK + PONG)
                reader.sendall(query)
                expect(reader, bulk(b"new"))
                self.assertEqual(contents(path), {b"state": b"new"})
                gate.sendall(b"N")
                expect(b, FAILED + bulk(b"new"))
                self.assertEqual(contents(path), {b"state": b"new"})

                peers = [a, b, reader] + [stack.enter_context(connect(port)) for _ in range(13)]
                for i, peer in enumerate(peers):
                    peer.sendall(request(b"SET", bytes([i]), b"v") + PING)
                for _ in peers:
                    expect(gate, b"S")
                    gate.sendall(b"Y")
                for peer in peers:
                    expect(peer, OK + PONG)
                self.assertEqual(contents(path), {b"state": b"new"} | {bytes([i]): b"v" for i in range(16)})

    def test_failed_publication_is_invisible(self):
        initial = snapshot([(b"a", b"x" * 64), (b"b", b"y")])
        reads = request(b"GET", b"a") + request(b"GET", b"b")
        for tool in self.tools:
            path = self.work / tool.name
            path.write_bytes(initial)
            with self.subTest(tool=tool.name), running(tool, path, limit_writes) as port:
                with connect(port) as reader, connect(port) as writer:
                    reader.sendall(PING + reads[:2])
                    expect(reader, PONG)
                    writer.sendall(request(b"SET", b"a", b"z" * 64) + request(b"DEL", b"b"))
                    expect(writer, FAILED * 2)
                    reader.sendall(reads[2:])
                    expect(reader, bulk(b"x" * 64) + bulk(b"y"))
                    self.assertEqual(path.read_bytes(), initial)
                    writer.sendall(request(b"SET", b"a", b"z"))
                    expect(writer, OK)
                    reader.sendall(reads)
                    expect(reader, bulk(b"z") + bulk(b"y"))
                    self.assertEqual(contents(path), {b"a": b"z", b"b": b"y"})


if __name__ == "__main__":
    unittest.main()
