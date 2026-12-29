from pathlib import Path
import random
import select
import socket
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
PEL = ROOT / "bin/pel"


def frame(data):
    return len(data).to_bytes(2, "little") + data


class Deframe(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        directory = tempfile.TemporaryDirectory()
        cls.addClassCleanup(directory.cleanup)
        cls.work = Path(directory.name)
        cls.tool = cls.work / "deframe"
        subprocess.run([PEL, "build", ROOT / "examples/deframe", "-o", cls.tool],
                       check=True, cwd=cls.work, timeout=60)

    def decode(self, expected, status=0, **io):
        result = subprocess.run([self.tool], cwd=self.work, capture_output=True, timeout=10, **io)
        self.assertEqual(result.returncode, status, result.stderr)
        self.assertEqual(result.stdout, expected)

    def test_binary_and_empty_frames(self):
        self.decode(b"", input=b"")
        rng = random.Random(911)
        sizes = [0, 0, 255, 256, 65535, 1, 65534, 0] + [rng.randrange(4096) for _ in range(128)]
        values = [rng.randbytes(n) for n in sizes]
        self.decode(b"".join(values), input=b"".join(map(frame, values)))

    def test_compact_partial_frame(self):
        src = self.work / "frames"
        body = bytes(range(255)) * 257
        src.write_bytes(frame(b"x") + frame(body) + frame(b"z"))
        with src.open("rb") as file:
            self.decode(b"x" + body + b"z", stdin=file)

    def test_split_headers_and_payloads(self):
        sender, source = socket.socketpair(type=socket.SOCK_DGRAM)
        with sender, source:
            sender.settimeout(2)
            for chunk in [b"\0", b"\0\x04", b"\0a\xff", b"\0b\x03", b"\0", b"x\ny", b""]:
                sender.send(chunk)
            self.decode(b"a\xff\0bx\ny", stdin=source)

    def test_output_before_eof(self):
        with subprocess.Popen([self.tool], stdin=subprocess.PIPE, stdout=subprocess.PIPE) as process:
            process.stdin.write(frame(b"first") + b"\x02")
            process.stdin.flush()
            self.assertTrue(select.select([process.stdout], [], [], 5)[0])
            self.assertEqual(process.stdout.read1(5), b"first")
            tail, _ = process.communicate(b"\0ok", timeout=5)
        self.assertEqual(process.returncode, 0)
        self.assertEqual(tail, b"ok")

    def test_truncated_record_never_contributes_output(self):
        valid = frame(b"done") + frame(b"")
        next_frame = frame(b"\0\xffabc")
        for cut in range(1, len(next_frame)):
            self.decode(b"done", input=valid + next_frame[:cut], status=1)
        self.decode(b"", input=b"\xff\xff" + bytes(65534), status=1)

    def test_io_errors(self):
        path = self.work / "sink"
        with path.open("wb") as sink:
            self.decode(b"", stdin=sink, status=1)
        with path.open("rb") as source:
            result = subprocess.run([self.tool], input=frame(b"x"), stdout=source, timeout=10)
            self.assertEqual(result.returncode, 1)

    def test_generic_views(self):
        source = self.work / "words.pel"
        source.write_text("""
use slice: prefix, drop_prefix;

fn main() -> error with alloc {
    let mut data = allocate[u32](4)?;
    for i in 0..4 { data[i] = 1000 + i; }
    for n in 0..7 {
        let left = prefix(data, n);
        let right = drop_prefix(data, n);
        if left.len() + right.len() != 4 { return 1; }
        if n <= 4 && left.len() != n { return 2; }
        if n > 4 && right.len() != 0 { return 3; }
        for i in 0..left.len() { if left[i] != 1000 + i { return 4; } }
        for i in 0..right.len() { if right[i] != 1000 + n + i { return 5; } }
    }
    let all = prefix(data, 0xffffffffffffffff);
    let empty = drop_prefix(data, 0xffffffffffffffff);
    if all.len() != 4 || empty.len() != 0 { return 6; }
    if prefix(empty, 2).len() != 0 || drop_prefix(empty, 2).len() != 0 { return 7; }
    return 0;
}
""")
        subprocess.run([PEL, "run", source], check=True, cwd=self.work, timeout=60)


if __name__ == "__main__":
    unittest.main()
