from pathlib import Path
import random
import socket
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
PEL = ROOT / "bin/pel"


class TailBytes(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        directory = tempfile.TemporaryDirectory()
        cls.addClassCleanup(directory.cleanup)
        cls.work = Path(directory.name)
        cls.tool = cls.work / "tail_bytes"
        subprocess.run([PEL, "build", ROOT / "examples/tail_bytes", "-o", cls.tool],
                       check=True, cwd=cls.work, timeout=60)

    def invoke(self, *args, status=0, **io):
        result = subprocess.run([self.tool, *args], cwd=self.work, capture_output=True, timeout=10, **io)
        self.assertEqual(result.returncode, status, (args, result.stderr))
        return result.stdout

    def test_binary_suffix(self):
        rng = random.Random(4093)
        for n, length in [(0, 0), (0, 200000), (1, 100), (7, 0), (11, 5), (257, 257),
                          (4093, 70001), (65536, 65537), (65537, 150000), (300001, 2000003)]:
            with self.subTest(n=n, length=length):
                data = rng.randbytes(length)
                expected = data[-n:] if n else b""
                self.assertEqual(self.invoke(str(n), input=data), expected)

    def test_short_reads(self):
        chunks = [b"ab", b"0123456789", b"\0\xff", b"end\n"]
        sender, source = socket.socketpair(type=socket.SOCK_DGRAM)
        with sender, source:
            sender.settimeout(2)
            for chunk in [*chunks, b""]:
                sender.send(chunk)
            self.assertEqual(self.invoke("011", stdin=source), b"".join(chunks)[-11:])

    def test_errors_before_output(self):
        for args in [(), ("1", "2"), ("",), ("-1",), ("1 ",), (str(1 << 63),), (str(1 << 64),)]:
            self.assertEqual(self.invoke(*args, input=b"data", status=1), b"")
        with (self.work / "write-only").open("wb") as sink:
            for size in ("0", "5"):
                self.assertEqual(self.invoke(size, stdin=sink, status=1), b"")

    def test_discard_and_refill_records(self):
        source = self.work / "records.pel"
        source.write_text("""
use ring: ring, capacity, length, extend, front, discard;

struct Sample { value: u16, mark: bool }

fn main() -> error with alloc {
    let mut input = allocate[Sample](8)?;
    for i in 0..8 { input[i] = Sample { value: 257 + i, mark: i == 4 }; }
    let mut r = ring[Sample](4)?;
    extend(r, input[..3])?;
    discard(r, 2)?;
    extend(r, input[3..6])?;
    match try discard(r, 5) {
        ok { return 1; }
        error(code) { if code != 34 { return 2; } }
    }
    if length(r) != 4 || capacity(r) != 4 { return 3; }
    let a = front(r);
    if a.len() != 2 || a[0].value != 259 || a[1].value != 260 { return 4; }
    discard(r, 3)?;
    if front(r)[0].value != 262 { return 5; }
    extend(r, input)?;
    if !front(r)[0].mark || front(r)[0].value != 261 { return 6; }
    discard(r, 4)?;
    if front(r).len() != 0 { return 7; }
    return 0;
}
""")
        subprocess.run([PEL, "run", source], check=True, cwd=self.work, timeout=60)


if __name__ == "__main__":
    unittest.main()
