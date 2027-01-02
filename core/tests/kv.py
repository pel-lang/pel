from contextlib import contextmanager
import hashlib
import json
import os
from pathlib import Path
import random
import resource
import select
import signal
import socket
import struct
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
PEL = ROOT / "bin/pel"
PROJECT = ROOT / "examples/kv"
LOOPBACK = "127.0.0.1"
PONG = b"+PONG\r\n"
OK = b"+OK\r\n"
NIL = b"$-1\r\n"
FULL = b"-ERR database full\r\n"
FAILED = b"-ERR snapshot failed\r\n"
UNKNOWN = b"-ERR unsupported command or arity\r\n"
TOO_LARGE = b"-ERR request too large\r\n"
PROTOCOL = b"-ERR protocol error\r\n"
INCOMPLETE = b"-ERR incomplete request\r\n"


def bulk(value):
    return b"$%d\r\n%s\r\n" % (len(value), value)


def request(*parts):
    return b"*%d\r\n" % len(parts) + b"".join(map(bulk, parts))


def snapshot(pairs):
    data = bytearray(struct.pack("<4sI", b"PKV1", len(pairs)))
    for key, value in pairs:
        data.extend(struct.pack("<II", len(key), len(value)))
        data.extend(key)
        data.extend(value)
    return bytes(data)


def contents(path):
    data = path.read_bytes()
    magic, count = struct.unpack_from("<4sI", data)
    pos = 8
    result = {}
    for _ in range(count):
        k, v = struct.unpack_from("<II", data, pos)
        pos += 8
        result[data[pos:pos + k]] = data[pos + k:pos + k + v]
        pos += k + v
    if magic != b"PKV1" or pos != len(data) or len(result) != count:
        raise AssertionError((magic, count, len(result), pos, len(data)))
    return result


def connect(port):
    return socket.create_connection((LOOPBACK, port), timeout=5)


def receive(peer, count=None):
    data = bytearray()
    while count is None or len(data) < count:
        chunk = peer.recv(65536 if count is None else count - len(data))
        if not chunk:
            break
        data.extend(chunk)
    return bytes(data)


def exchange(port, data, half_close=True):
    with connect(port) as peer:
        peer.sendall(data)
        if half_close:
            peer.shutdown(socket.SHUT_WR)
        return receive(peer)


def limit_writes():
    signal.signal(signal.SIGXFSZ, signal.SIG_IGN)
    _, hard = resource.getrlimit(resource.RLIMIT_FSIZE)
    resource.setrlimit(resource.RLIMIT_FSIZE, (32, hard))


def limit_files():
    _, hard = resource.getrlimit(resource.RLIMIT_NOFILE)
    resource.setrlimit(resource.RLIMIT_NOFILE, (24, hard))


@contextmanager
def running(tool, path, setup=None, *, channel=subprocess.DEVNULL, idle_ms=None):
    args = [tool, path] if idle_ms is None else [tool, path, str(idle_ms)]
    with subprocess.Popen(args, cwd=path.parent, preexec_fn=setup,
                          stdin=channel, stdout=subprocess.PIPE, stderr=subprocess.PIPE) as child:
        try:
            if not select.select([child.stdout], [], [], 10)[0]:
                raise AssertionError("No port announced within ten seconds")
            line = os.read(child.stdout.fileno(), 32)
            if not line:
                raise AssertionError((child.wait(timeout=5), child.stderr.read()))
            port = int(line)
            if line != b"%d\n" % port or not 1 <= port <= 65535:
                raise AssertionError(line)
            yield port
            if child.poll() is not None:
                raise AssertionError((child.returncode, child.stderr.read()))
        finally:
            if child.poll() is None:
                child.kill()
            child.wait(timeout=5)


class Kv(unittest.TestCase):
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

    def test_binary_pipeline_and_reopen(self):
        key = b"\0\xff\r\n"
        value = bytes(range(256)) + b"\r\n$9\r\n"
        query = b"".join([
            request(b"pInG"), request(b"PING", value), request(b"get", key),
            request(b"Set", key, b"first"), request(b"SET", key, value),
            request(b"GET", key), request(b"SET", b"", b""), request(b"GET", b""),
        ])
        for tool in self.tools:
            path = self.work / (tool.name + " db")
            with self.subTest(tool=tool.name):
                with running(tool, path) as port:
                    self.assertEqual(path.read_bytes(), snapshot([]))
                    old = path.with_suffix(".old")
                    os.link(path, old)
                    self.assertEqual(exchange(port, query), PONG + bulk(value) + NIL + OK * 2 +
                                     bulk(value) + OK + bulk(b""))
                    self.assertEqual(old.read_bytes(), snapshot([]))
                    self.assertEqual(contents(path), {key: value, b"": b""})
                with running(tool, path) as port:
                    self.assertEqual(exchange(port, request(b"GET", key)), bulk(value))
                    delete = request(b"del", key)
                    self.assertEqual(exchange(port, delete + delete + request(b"GET", key)),
                                     b":1\r\n:0\r\n" + NIL)
                with running(tool, path) as port:
                    self.assertEqual(exchange(port, request(b"GET", key) + request(b"GET", b"")),
                                     NIL + bulk(b""))
                    self.assertEqual(contents(path), {b"": b""})

    def test_short_reads_and_buffer_reuse(self):
        key = bytes(range(256)) * 4
        value = bytes(range(256)) * 512
        wire = request(b"SET", key, value)
        for tool in self.tools:
            path = self.work / tool.name
            with self.subTest(tool=tool.name), running(tool, path) as port, connect(port) as peer:
                peer.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
                peer.sendall(request(b"PING") + wire[:2])
                self.assertEqual(receive(peer, len(PONG)), PONG)
                start = 2
                for end in (3, 6, 10, 12, 14, 20, 1043, 1050, 65536, len(wire) - 2, len(wire) - 1):
                    peer.sendall(wire[start:end])
                    self.assertFalse(select.select([peer], [], [], 0.005)[0])
                    start = end
                self.assertEqual(path.read_bytes(), snapshot([]))
                peer.sendall(wire[start:] + request(b"GET", key))
                self.assertEqual(receive(peer, len(OK) + len(bulk(value))), OK + bulk(value))
                peer.sendall(request(b"bad", b"x" * 40000) * 7 + request(b"ping"))
                peer.shutdown(socket.SHUT_WR)
                self.assertEqual(receive(peer), UNKNOWN * 7 + PONG)
                self.assertEqual(contents(path), {key: value})

    def test_pipeline_against_dictionary(self):
        for tool in self.tools:
            path = self.work / tool.name
            rng = random.Random(6209)
            keys = [b"", b"\0", b"k", b"K", b"k\0"] + [rng.randbytes(12) for _ in range(20)]
            model = {key: rng.randbytes(24) for key in keys[::2]}
            path.write_bytes(snapshot(list(model.items())))
            with self.subTest(tool=tool.name), running(tool, path) as port:
                for _ in range(4):
                    wire = bytearray()
                    replies = bytearray()
                    for _ in range(10):
                        key = rng.choice(keys)
                        if rng.randrange(3) == 0:
                            wire.extend(request(b"DEL", key))
                            replies.extend(b":1\r\n" if key in model else b":0\r\n")
                            model.pop(key, None)
                        else:
                            model[key] = rng.randbytes(rng.randrange(256))
                            wire.extend(request(b"SET", key, model[key]))
                            replies.extend(OK)
                    for key in keys:
                        wire.extend(request(b"GET", key))
                        replies.extend(bulk(model[key]) if key in model else NIL)
                    self.assertEqual(exchange(port, wire), replies)
                    self.assertEqual(contents(path), model)

    def test_protocol_errors(self):
        ping = request(b"PING")
        put = request(b"SET", b"k", b"new")
        invalid = [b"PING\r\n", b"*\r\n", b"*-1\r\n", b"*0\r\n", b"*4\r\n",
                   b"*01\r\n", b"*1\n", b"*1\rX", b"*1\r\n:1\r\n", b"*1\r\n$-1\r\n",
                   b"*1\r\n$01\r\na\r\n", b"*1\r\n$+4\r\n", put[:-2] + b"\n", put[:-1] + b"x"]
        huge = [b"*1\r\n$131073\r\n", b"*1\r\n$18446744073709551616",
                b"*3\r\n" + bulk(b"SET") + bulk(b"k" * 2000) + b"$131072\r\n"]
        for tool in self.tools:
            path = self.work / tool.name
            with self.subTest(tool=tool.name), running(tool, path, limit_files) as port:
                for data in invalid:
                    self.assertEqual(exchange(port, data, half_close=False), PROTOCOL, data)
                for data in huge:
                    self.assertEqual(exchange(port, data, half_close=False), TOO_LARGE)
                for size in (1, 2, 3, 4, 7, 10, 15, len(put) - 2, len(put) - 1):
                    self.assertEqual(exchange(port, put[:size]), INCOMPLETE)
                wrong = (request(b"GET") + request(b"SET", b"k") + request(b"DEL", b"k", b"v") +
                         request(b"unknown") + request(b"PING", b"1", b"2"))
                self.assertEqual(exchange(port, wrong + request(b"GET", b"k" * 1025) + ping),
                                 UNKNOWN * 5 + b"-ERR key too large\r\n" + PONG)
                self.assertEqual(path.read_bytes(), snapshot([]))
                self.assertEqual(exchange(port, put + b"?", half_close=False), OK + PROTOCOL)
                self.assertEqual(exchange(port, request(b"GET", b"k")), bulk(b"new"))

    def test_request_interrupted_by_reset_and_process_exit(self):
        committed = request(b"SET", b"k", b"old")
        partial = request(b"SET", b"k", b"new")[:-1]
        for tool in self.tools:
            path = self.work / tool.name
            with self.subTest(tool=tool.name):
                with running(tool, path) as port:
                    with connect(port) as peer:
                        peer.sendall(committed + partial)
                        self.assertEqual(receive(peer, len(OK)), OK)
                        peer.setsockopt(socket.SOL_SOCKET, socket.SO_LINGER, struct.pack("ii", 1, 0))
                    self.assertEqual(exchange(port, request(b"GET", b"k")), bulk(b"old"))
                    pending = connect(port)
                    self.addCleanup(pending.close)
                    pending.sendall(request(b"PING") + partial)
                    self.assertEqual(receive(pending, len(PONG)), PONG)
                    self.assertFalse(select.select([pending], [], [], 0.02)[0])
                pending.close()
                with running(tool, path) as port:
                    self.assertEqual(exchange(port, request(b"GET", b"k")), bulk(b"old"))
                    self.assertEqual(contents(path), {b"k": b"old"})

    def test_snapshot_limits(self):
        for tool in self.tools:
            path = self.work / tool.name
            pairs = [(bytes([n]), b"") for n in range(256)]
            path.write_bytes(snapshot(pairs))
            with self.subTest(tool=tool.name, limit="keys"), running(tool, path) as port:
                add = request(b"SET", b"more", b"")
                self.assertEqual(exchange(port, add), FULL)
                self.assertEqual(path.read_bytes(), snapshot(pairs))
                self.assertEqual(exchange(port, request(b"SET", b"\0", b"changed") +
                                          request(b"DEL", b"\xff") + add), OK + b":1\r\n" + OK)
                model = dict(pairs)
                model[b"\0"] = b"changed"
                del model[b"\xff"]
                model[b"more"] = b""
                self.assertEqual(contents(path), model)

            pairs = [(bytes([n]), b"v" * 131072) for n in range(7)]
            pairs.append((b"x", b"x" * (131072 - 80)))
            initial = snapshot(pairs)
            self.assertEqual(len(initial), 1048576)
            path.write_bytes(initial)
            with self.subTest(tool=tool.name, limit="bytes"), running(tool, path) as port:
                add = request(b"SET", b"more", b"")
                too_big = request(b"SET", b"x", pairs[-1][1] + b"x")
                self.assertEqual(exchange(port, add + too_big), FULL * 2)
                self.assertEqual(path.read_bytes(), initial)
                self.assertEqual(exchange(port, request(b"SET", b"x", b"") + add), OK * 2)
                model = dict(pairs)
                model.update({b"x": b"", b"more": b""})
                self.assertEqual(contents(path), model)

    def test_failed_update_preserves_disk_and_memory(self):
        initial = snapshot([(b"a", b"x" * 64), (b"b", b"y")])
        for tool in self.tools:
            path = self.work / tool.name
            path.write_bytes(initial)
            with self.subTest(tool=tool.name), running(tool, path, limit_writes) as port:
                before = set(self.work.iterdir())
                refused = request(b"SET", b"a", b"z" * 64) + request(b"DEL", b"b")
                reads = request(b"GET", b"a") + request(b"GET", b"b")
                self.assertEqual(exchange(port, refused + reads), FAILED * 2 + bulk(b"x" * 64) + bulk(b"y"))
                self.assertEqual(path.read_bytes(), initial)
                self.assertEqual(set(self.work.iterdir()), before)
                self.assertEqual(exchange(port, request(b"SET", b"a", b"z") + reads),
                                 OK + bulk(b"z") + bulk(b"y"))
                self.assertEqual(contents(path), {b"a": b"z", b"b": b"y"})

    def test_failure_after_one_complete_block(self):
        def limited():
            signal.signal(signal.SIGXFSZ, signal.SIG_IGN)
            resource.setrlimit(resource.RLIMIT_FSIZE, (65536 + 17, resource.getrlimit(resource.RLIMIT_FSIZE)[1]))

        initial = snapshot([(b"k", b"old")])
        too_much = request(b"SET", b"k", bytes(range(256)) * 512)
        get = request(b"GET", b"k")
        exact = b"x" * 65536
        self.assertEqual(len(snapshot([(b"k", exact)])), 65536 + 17)
        for tool in self.tools:
            path = self.work / tool.name
            path.write_bytes(initial)
            with self.subTest(tool=tool.name), running(tool, path, limited) as port:
                before = set(self.work.iterdir())
                with connect(port) as peer:
                    peer.sendall(too_much + get)
                    first = FAILED + bulk(b"old")
                    self.assertEqual(receive(peer, len(first)), first)
                    self.assertEqual(path.read_bytes(), initial)
                    self.assertEqual(set(self.work.iterdir()), before)
                    peer.sendall(request(b"SET", b"k", exact) + get)
                    peer.shutdown(socket.SHUT_WR)
                    self.assertEqual(receive(peer), OK + bulk(exact))
                self.assertEqual(contents(path), {b"k": exact})
            with running(tool, path) as port:
                self.assertEqual(exchange(port, get), bulk(exact))

    def test_unaligned_snapshot_entries(self):
        pairs = [(b"", b""), (b"x", b"ab"), (bytes(range(256)) * 4, bytes(range(256)) * 512),
                 (b"last", b"\xff\0")]
        data = snapshot(pairs)
        query = b"".join(request(b"GET", key) for key, _ in pairs)
        replies = b"".join(bulk(value) for _, value in pairs)
        for tool in self.tools:
            path = self.work / tool.name
            path.write_bytes(data)
            with self.subTest(tool=tool.name), running(tool, path) as port:
                self.assertEqual(exchange(port, query), replies)
                self.assertEqual(path.read_bytes(), data)

    def test_invalid_startup(self):
        good = snapshot([(b"k", b"v")])
        pair = snapshot([(b"a", b""), (b"xyz", b"12")])
        second = len(snapshot([(b"a", b"")]))
        invalid = [
            b"", b"PKV1", b"PKV2" + good[4:], good[:10], good[:-1], good + b"!",
            *(pair[:i] for i in range(second, len(pair))),
            snapshot([(b"", b""), (b"", b"")]), snapshot([(b"x" * 1025, b"")]),
            snapshot([(b"", b"v" * 131073)]), struct.pack("<4sI", b"PKV1", 257),
            struct.pack("<4sIII", b"PKV1", 1, 0xffffffff, 0xffffffff),
            snapshot([(bytes([n]), b"a" * 131072) for n in range(7)] + [(b"x", b"a" * (131072 - 79))]),
        ]
        for tool in self.tools:
            path = self.work / tool.name
            with self.subTest(tool=tool.name):
                for args in ([], [path, path], [path, ""], [path, "0"], [path, "-1"], [path, "1s"],
                             [path, "4294967296"], [path, "18446744073709551616"], [path, "1", "2"]):
                    result = subprocess.run([tool, *args], capture_output=True, timeout=5)
                    self.assertEqual((result.returncode, result.stdout, result.stderr),
                                     (1, b"", b"usage: kv SNAPSHOT [IDLE_MS]\n"))
                    self.assertFalse(path.exists())
                result = subprocess.run([tool, self.work / "missing" / "store"], capture_output=True, timeout=5)
                self.assertEqual((result.returncode, result.stdout, result.stderr),
                                 (1, b"", b"kv: I/O or resource error 2\n"))
                for data in invalid:
                    path.write_bytes(data)
                    result = subprocess.run([tool, path], capture_output=True, timeout=5)
                    self.assertEqual((result.returncode, result.stdout, result.stderr),
                                     (1, b"", b"kv: invalid snapshot\n"), data[:32])
                    self.assertEqual(path.read_bytes(), data)


class Publication(unittest.TestCase):
    def test_short_writes_at_every_byte_and_lost_acknowledgement(self):
        with tempfile.TemporaryDirectory() as directory:
            work = Path(directory)
            source = Path(__file__).with_name("kv_storage.pel")
            (work / "main.pel").write_bytes(source.read_bytes())
            for module in ("snapshot.pel", "resp.pel"):
                (work / module).write_bytes((PROJECT / module).read_bytes())
            for flags in ([], ["--without-search"]):
                with self.subTest(flags=flags):
                    subprocess.run([PEL, "run", work, *flags], check=True, timeout=90)


class Linked(unittest.TestCase):
    def test_bulk_end(self):
        declaration = """fn bulk_end(start: usize, length: usize, limit: usize) -> usize
    stack 0
    requires start <= limit
    ensures limit - start < 2 ==> result == 0,
        limit - start >= 2 && length > limit - start - 2 ==> result == 0,
        limit - start >= 2 && length <= limit - start - 2 ==> result == start + length + 2;
"""
        self.check_helper("bulk_end", declaration, ("start + length + 2", "start + length + 1"))

    def test_entry_end(self):
        declaration = (PROJECT / "entry_end.peli").read_text()
        self.check_helper("entry_end", declaration, ("result.0 == pos + 8", "result.0 == pos + 7"),
                          ("result.1 == 1002", "result.1 == 0"), exact=True)

    def test_compact(self):
        declaration = (PROJECT / "compact.peli").read_text()
        self.check_helper("compact", declaration, ("old(bytes[start + j])", "old(bytes[j])"),
                          ("old(bytes[j])", "0"), exact=True)

    def check_helper(self, name, declaration, *changes, exact=False):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        work = Path(directory.name)
        program = work / "kv"
        objects = work / "objects"
        proof = work / "proof"
        expected = work / (name + ".peli")
        expected.write_text(declaration)
        keep = [] if exact else ["--keep-call", name]
        result_flags = ["--exact-result"] if exact else []
        subprocess.run([PEL, "build", PROJECT, *keep, "--objects", objects, "-o", program],
                       cwd=work, check=True, timeout=90)
        path = work / "state"
        path.write_bytes(snapshot([(b"x", b""), (b"", b"\xff")]))
        with running(program, path) as port:
            body = b"\0\r\n" * 63
            query = request(b"PING", body)
            with connect(port) as peer:
                peer.sendall(request(b"PING") + query[:-8])
                self.assertEqual(receive(peer, len(PONG)), PONG)
                peer.sendall(query[-8:] + request(b"GET", b""))
                peer.shutdown(socket.SHUT_WR)
                self.assertEqual(receive(peer), bulk(body) + bulk(b"\xff"))

        def report(*args, status=0):
            result = subprocess.run([PEL, *args, "--json"], cwd=work, capture_output=True, timeout=180)
            self.assertEqual(result.returncode, status, (result.stdout[-600:], result.stderr[-600:]))
            return json.loads(result.stdout)

        checked = report("check", PROJECT, name, *keep, *result_flags, "--out", proof)
        self.assertEqual(checked["program_status"], "open")
        self.assertTrue(checked["component"]["accepted"])
        self.assertGreater(checked["direct_branches"], 0)
        self.assertFalse(checked.get("inlined"))
        obj = objects / "pel.program.o"
        args = ["verify", proof, expected, "--object", obj, "--program", program]
        verified = report(*args, "--python")
        self.assertTrue(verified["accepted"])
        receipt = verified["receipt"]
        self.assertTrue(receipt["Python"])
        self.assertEqual(receipt["Symbol"], name)
        self.assertEqual(receipt["Linked"], hashlib.sha256(program.read_bytes()).hexdigest())
        self.assertEqual(receipt["Interface"], hashlib.sha256(expected.read_bytes()).hexdigest())
        self.assertEqual(verified["object"]["sha256"], hashlib.sha256(obj.read_bytes()).hexdigest())
        image = bytearray(program.read_bytes())
        at = verified["program"]["at"]
        self.assertEqual(image[at:at + receipt["Bytes"]], (proof / "body.bin").read_bytes())
        image[at] ^= 1
        changed = work / "changed"
        changed.write_bytes(image)
        refused = report(*args[:-1], changed, status=1)
        self.assertFalse(refused["accepted"])
        self.assertNotIn("receipt", refused)
        for good, bad in changes:
            self.assertIn(good, declaration)
            expected.write_text(declaration.replace(good, bad))
            refused = report(*args, status=1)
            self.assertFalse(refused["accepted"])
            self.assertNotIn("receipt", refused)


if __name__ == "__main__":
    unittest.main()
