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


class RingQueue(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.work = Path(directory.name)
        self.source = self.work / "main.pel"

    def test_owned_jobs_wrap_and_drain(self):
        self.source.write_text("""
use ring: Ring, ring, capacity, length, front, push_back, push_front, pop_front, pop_back;

struct Job { id: usize, payload: Buffer[u8] }

fn job(id: usize) -> (Job, error) with alloc {
    let mut data = allocate[u8](id + 1)?;
    data[id] = id;
    return (Job { id: id, payload: move(data) }, 0);
}

fn check(item: &Job, id: usize) -> error {
    if item.id != id || item.payload.len() != id + 1 || item.payload[id] != id { return 22; }
    return 0;
}

fn empty(q: &mut Ring[Job]) -> error with alloc {
    match try pop_front(q) {
        ok(item) { return 1; }
        error(code) { if code != 34 { return 2; } }
    }
    match try pop_back(q) {
        ok(item) { return 3; }
        error(code) { if code != 34 { return 4; } }
    }
    if length(q) != 0 || front(q).len() != 0 { return 5; }
    return 0;
}

fn full(q: &mut Ring[Job]) -> error with alloc {
    match try push_back(q, job(90)?) {
        ok { return 6; }
        error(code) { if code != 34 { return 7; } }
    }
    match try push_front(q, job(91)?) {
        ok { return 8; }
        error(code) { if code != 34 { return 9; } }
    }
    if length(q) != capacity(q) { return 10; }
    return 0;
}

fn main() -> error with alloc {
    let mut zero = ring[Job](0)?;
    full(zero)?;
    empty(zero)?;
    let mut queue = ring[Job](3)?;
    empty(queue)?;
    for i in 1..4 {
        push_back(queue, job(i)?)?;
        if length(queue) != i { return 12; }
    }
    let first = pop_front(queue)?;
    push_back(queue, job(4)?)?;
    full(queue)?;
    if capacity(queue) != 3 || front(queue).len() != 2 { return 11; }
    check(first, 1)?;
    for i in 2..5 {
        let item = pop_front(queue)?;
        check(item, i)?;
    }
    empty(queue)?;
    push_front(queue, move(first))?;
    push_front(queue, job(5)?)?;
    push_back(queue, job(6)?)?;
    full(queue)?;
    let last = pop_back(queue)?;
    let urgent = pop_front(queue)?;
    let retry = pop_back(queue)?;
    check(last, 6)?;
    check(urgent, 5)?;
    check(retry, 1)?;
    return empty(queue);
}
""")
        for name, flags in (("default", []), ("ordinary", ["--without-search"])):
            with self.subTest(build=name):
                tool = self.work / name
                subprocess.run([PEL, "build", self.source, *flags, "-o", tool],
                               check=True, cwd=self.work, timeout=60)
                subprocess.run([tool], check=True, cwd=self.work, timeout=10)

    def test_queue_ownership_errors(self):
        for push, pop in (("push_back", "pop_front"), ("push_front", "pop_back")):
            cases = [
                (0, f"""match try {push}(queue, move(value)) {{
        ok {{ return 1; }}
        error(code) {{ return value.len(); }}
    }}""", b"moved"),
                (1, f"""{push}(queue, move(value))?;
    let view = front(queue);
    let taken = {pop}(queue)?;
    return view[0].len();""", b"live view"),
            ]
            for capacity, body, reason in cases:
                self.source.write_text(f"""
use ring: ring, front, {push}, {pop};
fn main() -> error with alloc {{
    let mut queue = ring[Buffer[u8]]({capacity})?;
    let value = allocate[u8](5)?;
    {body}
}}
""")
                for flags in ([], ["--without-search"]):
                    with self.subTest(push=push, reason=reason, flags=flags):
                        result = subprocess.run([PEL, "build", self.source, *flags, "-o", self.work / "bad"],
                                                cwd=self.work, capture_output=True, timeout=60)
                        self.assertEqual(result.returncode, 1)
                        self.assertIn(reason, result.stderr)


if __name__ == "__main__":
    unittest.main()
