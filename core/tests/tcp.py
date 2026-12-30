from contextlib import contextmanager
import errno
import json
from pathlib import Path
import resource
import select
import socket
import struct
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
PEL = ROOT / "bin/pel"
LOOPBACK = "127.0.0.1"

PROGRAM = """use tcp: Listener, Stream, listen_ipv4, local_port, accept_stream, connect_ipv4,
    read_stream, write_stream, shutdown_write;
use process: argument;
use digits: parse_uint;
use io: write_all;

const HOST: usize = 0x7f000001;

fn number(n: usize) -> error with io {
    let mut bytes = local_array[u8](2);
    bytes[0: be u16] = n;
    write_all(1, bytes)?;
    return 0;
}

fn echo(stream: &mut Stream) -> error with io {
    let mut bytes = local_array[u8](257);
    if read_stream(stream, bytes[..0])? != 0 { return 1; }
    write_stream(stream, "")?;
    while true {
        let n = read_stream(stream, bytes)?;
        if n == 0 { break; }
        write_stream(stream, bytes[..n])?;
    }
    shutdown_write(stream)?;
    return 0;
}

fn serve(count: usize) -> error with io {
    using listener = listen_ipv4(HOST, 0, 8)?;
    number(local_port(listener)?)?;
    for i in 0..count {
        using stream = accept_stream(listener)?;
        echo(stream)?;
    }
    return 0;
}

fn request(port: usize) -> error with io {
    using stream = connect_ipv4(HOST, port)?;
    let mut data = allocate[u8](262319)?;
    for i in 0..data.len() { data[i] = i % 251; }
    write_stream(stream, data)?;
    shutdown_write(stream)?;
    match try write_stream(stream, "late") {
        ok { return 1; }
        error(code) { number(code)?; }
    }
    while true {
        let n = read_stream(stream, data)?;
        if n == 0 { break; }
        write_all(1, data[..n])?;
    }
    return 0;
}

fn disconnected(port: usize) -> error with io {
    using stream = connect_ipv4(HOST, port)?;
    write_stream(stream, "!")?;
    let mut byte = local_array[u8](1);
    match try read_stream(stream, byte) {
        ok(n) { return 1; }
        error(code) { number(code)?; }
    }
    match try write_stream(stream, "failed") {
        ok { return 1; }
        error(code) { number(code)?; }
    }
    return 0;
}

fn attempt(kind: usize, value: usize) -> error with io {
    if kind == 2 {
        using listener = listen_ipv4(HOST, value, 1)?;
        return 0;
    }
    if kind == 3 {
        using stream = connect_ipv4(HOST, value)?;
        return 0;
    }
    if kind == 4 {
        using listener = listen_ipv4(value, 0, 1)?;
        return 0;
    }
    using listener = listen_ipv4(HOST, 0, value)?;
    fail 77;
}

fn main() -> error with io {
    let action = argument(0)?;
    let input = argument(1)?;
    let kind = parse_uint(action, 10)?;
    let value = parse_uint(input, 10)?;
    if kind == 0 { serve(value)?; return 0; }
    if kind == 1 { request(value)?; return 0; }
    if kind == 6 { disconnected(value)?; return 0; }
    for i in 0..48 {
        match try attempt(kind, value) {
            ok { return 1; }
            error(code) { number(code)?; }
        }
    }
    return 0;
}
"""


def limit_files():
    resource.setrlimit(resource.RLIMIT_NOFILE, (24, 24))


def receive(stream):
    chunks = []
    while chunk := stream.recv(8192):
        chunks.append(chunk)
    return b"".join(chunks)


class Tcp(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        folder = tempfile.TemporaryDirectory()
        cls.addClassCleanup(folder.cleanup)
        cls.work = Path(folder.name)
        source = cls.work / "main.pel"
        source.write_text(PROGRAM)
        cls.tools = []
        for option in ([], ["--without-search"]):
            target = cls.work / ("ordinary" if option else "default")
            report = target.with_suffix(".json")
            subprocess.run([PEL, "build", source, *option, "--obligations", report, "-o", target],
                           check=True, cwd=cls.work, timeout=60)
            cls.tools.append(target)

    @contextmanager
    def running(self, tool, kind, value):
        with subprocess.Popen([tool, str(kind), str(value)], stdin=subprocess.DEVNULL,
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE, cwd=self.work,
                              preexec_fn=limit_files) as child:
            try:
                yield child
            finally:
                if child.poll() is None:
                    child.kill()
                child.wait(timeout=5)

    def done(self, child):
        out, err = child.communicate(timeout=10)
        self.assertEqual((child.returncode, err), (0, b""))
        return out

    def test_listener(self):
        for tool in self.tools:
            with self.subTest(tool=tool.name), self.running(tool, 0, 48) as child:
                self.assertTrue(select.select([child.stdout], [], [], 10)[0])
                port, = struct.unpack("!H", child.stdout.read(2))
                self.assertGreater(port, 0)
                for i in range(48):
                    payload = bytes(range(256)) * i
                    with socket.create_connection((LOOPBACK, port), timeout=10) as peer:
                        peer.sendall(payload[:3])
                        peer.sendall(payload[3:])
                        peer.shutdown(socket.SHUT_WR)
                        self.assertEqual(receive(peer), payload)
                self.assertEqual(self.done(child), b"")

    def test_client(self):
        for tool in self.tools:
            with self.subTest(tool=tool.name), socket.socket() as host:
                host.settimeout(10)
                host.bind((LOOPBACK, 0))
                host.listen(1)
                with self.running(tool, 1, host.getsockname()[1]) as child:
                    peer, address = host.accept()
                    with peer:
                        self.assertEqual(address[0], LOOPBACK)
                        peer.settimeout(10)
                        self.assertEqual(receive(peer), bytes(i % 251 for i in range(262319)))
                        reply = b"reply\x00\xff" * 370
                        peer.sendall(reply)
                        peer.shutdown(socket.SHUT_WR)
                        self.assertEqual(self.done(child), struct.pack("!H", errno.EPIPE) + reply)

    def test_peer_reset(self):
        for tool in self.tools:
            with self.subTest(tool=tool.name), socket.socket() as host:
                host.settimeout(10)
                host.bind((LOOPBACK, 0))
                host.listen(1)
                with self.running(tool, 6, host.getsockname()[1]) as child:
                    peer, _ = host.accept()
                    with peer:
                        peer.settimeout(10)
                        self.assertEqual(peer.recv(1), b"!")
                        peer.setsockopt(socket.SOL_SOCKET, socket.SO_LINGER, struct.pack("ii", 1, 0))
                    first, second = struct.unpack("!HH", self.done(child))
                    self.assertEqual(first, errno.ECONNRESET)
                    self.assertIn(second, (errno.EPIPE, errno.ECONNRESET))

    def test_failures_and_cleanup(self):
        with socket.socket() as reserved:
            reserved.bind((LOOPBACK, 0))
            port = reserved.getsockname()[1]
            for tool in self.tools:
                cases = [
                    (2, port, errno.EADDRINUSE),
                    (2, 65536, errno.EINVAL), (3, 65536, errno.EINVAL),
                    (3, 0, errno.EINVAL), (4, 0x17f000001, errno.EINVAL),
                    (5, 1 << 31, errno.EINVAL), (5, 1, 77),
                ]
                if sys.platform == "linux":
                    cases.append((3, port, errno.ECONNREFUSED))
                for kind, value, expected in cases:
                    with self.subTest(tool=tool.name, kind=kind, value=value):
                        with self.running(tool, kind, value) as child:
                            self.assertEqual(self.done(child), struct.pack("!H", expected) * 48)

    def test_handles_are_scoped_and_sealed(self):
        source = self.work / "invalid.pel"
        acquire = "using s = listen_ipv4(0x7f000001, 0, 1)?; "
        for body, issue in [
            ("let forged = Stream {fd: 1};", "is sealed"),
            ("let forged = Listener {fd: 1};", "is sealed"),
            (acquire + "let fd = s.fd;", "is sealed"),
            (acquire + "let stolen = move(s);", "cannot move a borrowed record"),
            (acquire + 'write_stream(s, "data")?;', "expected Unique Stream"),
            ("let s = connect_ipv4(0x7f000001, 1)?;", "requires a using binding"),
        ]:
            with self.subTest(body=body):
                source.write_text(f"""use tcp: Stream, Listener, listen_ipv4, connect_ipv4, write_stream;
fn main() -> error with io {{
    {body}
    return 0;
}}
""")
                refused = subprocess.run([PEL, "check", "--types", source], capture_output=True,
                                         text=True, cwd=self.work, timeout=30)
                self.assertEqual(refused.returncode, 1)
                self.assertIn(issue, refused.stderr)

    def test_native_calls_remain_open(self):
        for tool in self.tools:
            functions = json.loads(tool.with_suffix(".json").read_bytes())["functions"]
            for name in ("socket", "bind", "listen", "connect", "accept", "getsockname", "fcntl",
                         "recv", "send", "shutdown", "close"):
                self.assertEqual(functions[name]["abi"], "posix")
                self.assertEqual(functions[name]["status"], "open")
            self.assertEqual(functions["fcntl"]["variadic_from"], 2)
            for name in ("accept", "getsockname"):
                self.assertEqual(functions[name]["pointer_args"], [1, 2])
            for name in ("bind", "connect"):
                self.assertEqual(functions[name]["pointer_args"], [1])


if __name__ == "__main__":
    unittest.main()
