from contextlib import ExitStack, contextmanager
import json
from pathlib import Path
import resource
import select
import socket
import struct
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
PEL = ROOT / "bin/pel"
SOURCE = Path(__file__).resolve().with_suffix(".pel")
TIMEOUT = 15
PUSH = 8 * 1024 * 1024 + 37


def limit_files():
    resource.setrlimit(resource.RLIMIT_NOFILE, (24, 24))


def connect(port, window=None):
    sock = socket.socket()
    try:
        sock.settimeout(TIMEOUT)
        if window:
            sock.setsockopt(socket.SOL_SOCKET, socket.SO_RCVBUF, window)
        sock.connect(("127.0.0.1", port))
        return sock
    except BaseException:
        sock.close()
        raise


def receive(sock, count):
    data = bytearray()
    while len(data) < count:
        chunk = sock.recv(min(65536, count - len(data)))
        if not chunk:
            raise EOFError((len(data), count))
        data.extend(chunk)
    return data


class TcpReady(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        folder = tempfile.TemporaryDirectory()
        cls.addClassCleanup(folder.cleanup)
        cls.work = Path(folder.name)
        cls.tools = []
        for name, flags in (("default", []), ("ordinary", ["--without-search"])):
            tool = cls.work / name
            subprocess.run([PEL, "build", SOURCE, *flags, "-o", tool, "--obligations", tool.with_suffix(".json")],
                           cwd=cls.work, check=True, timeout=60)
            cls.tools.append(tool)

    @contextmanager
    def server(self, tool, mode, capacity=2, count=1):
        with subprocess.Popen([tool], cwd=self.work, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                              stderr=subprocess.PIPE, bufsize=0,
                              preexec_fn=limit_files if mode in (3, 7, 10) else None) as child:
            try:
                child.stdin.write(bytes((mode, capacity, count)))
                yield child
                out, err = child.communicate(timeout=TIMEOUT)
                self.assertEqual((child.returncode, out, err), (0, b"", b""))
            finally:
                if child.poll() is None:
                    child.kill()
                child.wait(timeout=5)

    def number(self, child):
        self.assertTrue(select.select([child.stdout], [], [], TIMEOUT)[0], "no server progress")
        data = child.stdout.read(4)
        self.assertEqual(len(data), 4, child.poll())
        return int.from_bytes(data, "big")

    def test_echo(self):
        for tool in self.tools:
            with self.subTest(tool=tool.name), self.server(tool, 0, 32, 48) as child:
                port = self.number(child)
                with ExitStack() as stack:
                    sockets = [stack.enter_context(connect(port)) for _ in range(32)]
                    for i, peer in enumerate(sockets[1:], 1):
                        peer.sendall(bytes([i]) * 513)
                    for i in reversed(range(1, 32)):
                        self.assertEqual(receive(sockets[i], 513), bytes([i]) * 513)
                    first = sockets[0]
                    data = bytes(range(256)) * 1027 + b"last"
                    first.sendall(data)
                    first.shutdown(socket.SHUT_WR)
                    self.assertEqual(receive(first, len(data)), data)
                    self.assertEqual(first.recv(1), b"")
                    for peer in sockets[1:]:
                        peer.shutdown(socket.SHUT_WR)
                        self.assertEqual(peer.recv(1), b"")
                for i in range(16):
                    with connect(port) as peer:
                        peer.sendall(bytes((i,)))
                        self.assertEqual(receive(peer, 1), bytes((i,)))
                        if i % 2:
                            peer.setsockopt(socket.SOL_SOCKET, socket.SO_LINGER, struct.pack("ii", 1, 0))
                        else:
                            peer.shutdown(socket.SHUT_WR)
                            self.assertEqual(peer.recv(1), b"")

    def test_stalled_reader(self):
        for tool in self.tools:
            with self.subTest(tool=tool.name), self.server(tool, 1) as child:
                port = self.number(child)
                with connect(port, 16384) as slow:
                    sent = self.number(child)
                    self.assertGreater(sent, 0)
                    self.assertLess(sent, PUSH)
                    with connect(port) as fast:
                        fast.sendall(b"!")
                        self.assertEqual(receive(fast, 1), b"!")
                        self.assertEqual(fast.recv(1), b"")
                    data = receive(slow, PUSH)
                    self.assertEqual(slow.recv(1), b"")
                    self.assertTrue(data == (bytes(range(251)) * (PUSH // 251 + 1))[:PUSH])

    def test_reuse_and_fairness(self):
        for tool in self.tools:
            with self.subTest(tool=tool.name), self.server(tool, 2) as child:
                port = self.number(child)
                with connect(port) as first, connect(port) as second:
                    self.assertEqual(self.number(child), 1)
                    with connect(port) as queued:
                        child.stdin.write(b"!")
                        self.assertEqual(second.recv(1), b"")
                        self.assertEqual(receive(queued, 3), b"new")
                        self.assertEqual(receive(first, 8), b"original")
                        self.assertEqual(first.recv(1), b"")
                        self.assertEqual(queued.recv(1), b"")

    def test_error_cleanup(self):
        for tool in self.tools:
            with self.subTest(tool=tool.name), self.server(tool, 3, count=32) as child:
                for _ in range(32):
                    port = self.number(child)
                    with connect(port) as first, connect(port) as second:
                        self.assertEqual(first.recv(1), b"")
                        self.assertEqual(second.recv(1), b"")

    def test_writer_and_busy_listener(self):
        for tool in self.tools:
            with self.subTest(tool=tool.name), self.server(tool, 4, count=16) as child:
                port = self.number(child)
                with connect(port) as first, ExitStack() as stack:
                    self.assertEqual(self.number(child), 1)
                    queued = [stack.enter_context(connect(port)) for _ in range(16)]
                    child.stdin.write(b"!")
                    self.assertEqual(receive(first, 16), b"." * 16)
                    for peer in queued:
                        self.assertEqual(peer.recv(1), b"")

    def test_duplex_and_half_close(self):
        for tool in self.tools:
            with self.subTest(tool=tool.name), self.server(tool, 5) as child:
                with connect(self.number(child)) as peer:
                    peer.sendall(b"!")
                    peer.shutdown(socket.SHUT_WR)
                    self.assertEqual(receive(peer, 9), b"after EOF")
                    self.assertEqual(peer.recv(1), b"")

    def test_invalid_configuration(self):
        for tool in self.tools:
            with self.subTest(tool=tool.name), self.server(tool, 6):
                pass

    def test_local_pair_duplex_and_cleanup(self):
        for tool in self.tools:
            with self.subTest(tool=tool.name), self.server(tool, 7, count=32):
                pass

    def test_full_shutdown_after_partial_read_and_half_close(self):
        for tool in self.tools:
            with self.subTest(tool=tool.name), self.server(tool, 10, count=32):
                pass

    def test_switch_drain_and_change_interest(self):
        for tool in self.tools:
            with self.subTest(tool=tool.name), self.server(tool, 8):
                pass

    def test_wake_empty_and_full_server(self):
        for tool in self.tools:
            with self.subTest(tool=tool.name), self.server(tool, 9) as child:
                with connect(self.number(child)) as stream:
                    port = self.number(child)
                    self.assertFalse(select.select([child.stdout], [], [], 0.05)[0])
                    stream.sendall(b"x")
                    self.assertEqual(self.number(child), 1)
                    with connect(port) as peer:
                        self.assertEqual(self.number(child), 2)
                        self.assertFalse(select.select([child.stdout], [], [], 0.05)[0])
                        stream.sendall(b"y")
                        self.assertEqual(self.number(child), 3)
                        stream.shutdown(socket.SHUT_WR)
                        self.assertEqual(self.number(child), 4)
                        peer.sendall(b"!")
                        self.assertEqual(receive(peer, 1), b"!")

    def test_scope(self):
        source = self.work / "invalid.pel"
        start = """use tcp: Peer, Stream, serve_ipv4, accept_ready, retire, local_pair, write_stream;
fn send_both(a: &mut Stream, b: &mut Stream) -> error with io {
    write_stream(a, ".")?;
    write_stream(b, ".")?;
    return 0;
}
fn main() -> error with io {
"""
        acquire = "    using s = brand First in serve_ipv4(0x7f000001, 0, 2, 2)?;\n"
        other = """    using t = brand Second in serve_ipv4(0x7f000001, 0, 2, 2)?;
    let peer = accept_ready(s)?;
    retire(t, peer)?;
"""
        for body, error in (
            ("let pair = local_pair()?;", "requires a using binding"),
            ("using pair = local_pair()?; let copy = move(pair.first);", "cannot move a borrowed record"),
            ("using pair = local_pair()?; let fd = pair.second.fd;", "is sealed"),
            ("using pair = local_pair()?; send_both(pair.first, pair.first)?;", "overlapping loans"),
            (acquire.replace("using s", "let s"), "requires a using binding"),
            (acquire + other.replace("Second", "First"), "fresh type name"),
            (acquire + "let x = move(s);", "cannot move a borrowed record"),
            (acquire + "let fd = s.listener;", "is sealed"),
            (acquire + "let peer = accept_ready(s)?; let index = peer.slot;", "is sealed"),
            (acquire + "let peer = Peer[First] {slot: 0, generation: 1};", "is sealed"),
            (acquire + other, "conflicting types for type argument"),
        ):
            with self.subTest(body=body):
                source.write_text(start + body + "\n    return 0;\n}\n")
                p = subprocess.run([PEL, "check", "--types", source], cwd=self.work,
                                   capture_output=True, text=True, timeout=30)
                self.assertEqual(p.returncode, 1)
                self.assertIn(error, p.stderr)

    def test_native_calls_remain_open(self):
        for tool in self.tools:
            report = json.loads(tool.with_suffix(".json").read_bytes())
            self.assertEqual(report["status"], "open")
            calls = report["functions"]
            for name in ("poll", "socket", "socketpair", "fcntl", "bind", "listen", "getsockname",
                         "accept", "recv", "send", "shutdown", "close"):
                self.assertEqual(calls[name]["abi"], "posix")
                self.assertEqual(calls[name]["status"], "open")
            self.assertEqual(calls["poll"]["pointer_args"], [0])
            self.assertEqual(calls["socketpair"]["pointer_args"], [3])
            self.assertEqual(calls["fcntl"]["variadic_from"], 2)


if __name__ == "__main__":
    unittest.main()
