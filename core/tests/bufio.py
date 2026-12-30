from pathlib import Path
import random
import struct
import subprocess
import tempfile
import unittest


PEL = Path(__file__).resolve().parents[2] / "bin/pel"
MAX = (1 << 64) - 1
CONSUME, READ, ERROR, EXCESS = range(4)
SOURCE = """use bufio: input, available, consume, fill;
use io: read_all, write_all;
use process: argument_count, argument;
use file: File, open_file, read_file;
use digits: parse_uint;

struct Source {
    bytes: Buffer[u8],
    offset: usize,
    mode: usize,
    request: usize,
    calls: usize,
    room: usize,
}

fn fragment(s: &mut Source, out: &mut [u8]) -> (usize, error) with io {
    s.calls = s.calls + 1;
    s.room = out.len();
    if out.len() == 0 { fail 99; }
    for i in 0..out.len() { out[i] = 255; }
    if s.mode == 2 { fail s.request; }
    if s.mode == 3 { return (s.request, 0); }
    let mut n = s.request;
    if n > out.len() { n = out.len(); }
    if n > s.bytes.len() - s.offset { n = s.bytes.len() - s.offset; }
    for i in 0..n { out[i] = s.bytes[s.offset + i]; }
    s.offset = s.offset + n;
    return (n, 0);
}

fn trace() -> error with io {
    let data = read_all(0)?;
    let mut b = input(data[0: le u64])?;
    let count = data[8: le u64];
    let base = 16 + count * 9;
    let mut s = Source { bytes: move(data), offset: base, mode: 0, request: 0, calls: 0, room: 0 };
    let mut report = local_array[u8](48);
    for i in 0..count {
        s.mode = s.bytes[16 + i * 9];
        s.request = s.bytes[17 + i * 9: le u64];
        s.room = 0;
        let mut status = 0;
        let mut added = 0;
        if s.mode == 0 {
            match try consume(b, s.request) {
                ok {}
                error(code) { status = code; }
            }
        } else {
            match try fill[Source, fn fragment](b, s) {
                ok(n) { added = n; }
                error(code) { status = code; }
            }
        }
        let unread = available(b);
        report[0: le u64] = status;
        report[8: le u64] = added;
        report[16: le u64] = s.calls;
        report[24: le u64] = s.room;
        report[32: le u64] = s.offset - base;
        report[40: le u64] = unread.len();
        write_all(1, report)?;
        write_all(1, unread)?;
    }
    return 0;
}

fn copy(path: &[u8], size: usize) -> error with io {
    using file = open_file(path)?;
    let mut b = input(size)?;
    while true {
        let n = fill[File, fn read_file](b, file)?;
        let bytes = available(b);
        if n == 0 {
            write_all(1, bytes)?;
            return 0;
        }
        let take = (bytes.len() + 1) / 2;
        write_all(1, bytes[..take])?;
        consume(b, take)?;
    }
}

fn main() -> error with io {
    if argument_count() == 2 {
        let path = argument(0)?;
        let size = argument(1)?;
        copy(path, parse_uint(size, 10)?)?;
        return 0;
    }
    match try trace() {
        ok { return 0; }
        error(code) {
            let mut status = local_array[u8](8);
            status[0: le u64] = code;
            write_all(2, status)?;
            return code;
        }
    }
}
"""


class Bufio(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        directory = tempfile.TemporaryDirectory()
        cls.addClassCleanup(directory.cleanup)
        cls.root = Path(directory.name)
        source = cls.root / "main.pel"
        source.write_text(SOURCE)
        cls.tools = [cls.root / "default", cls.root / "ordinary"]
        for tool, flags in zip(cls.tools, ([], ["--without-search"]), strict=True):
            subprocess.run([PEL, "build", source, *flags, "-o", tool], cwd=cls.root, check=True, timeout=60)

    def compare(self, capacity, data, commands):
        trace = struct.pack("<QQ", capacity, len(commands))
        trace += b"".join(struct.pack("<BQ", op, arg) for op, arg in commands) + data
        for tool in self.tools:
            run = subprocess.run([tool], input=trace, capture_output=True, timeout=15)
            self.assertEqual((run.returncode, run.stderr), (0, b""))
            unread = bytearray()
            offset = calls = cursor = 0
            for i, (op, arg) in enumerate(commands):
                status = added = room = 0
                if op == CONSUME:
                    if arg > len(unread):
                        status = 34
                    else:
                        del unread[:arg]
                elif len(unread) == capacity:
                    status = 28
                else:
                    room = capacity - len(unread)
                    calls += 1
                    if op == ERROR:
                        status = arg
                    elif op == EXCESS:
                        status = 5
                    else:
                        added = min(room, arg, len(data) - offset)
                        unread.extend(data[offset:offset + added])
                        offset += added
                expected = (status, added, calls, room, offset, len(unread))
                step = (tool.name, capacity, i, op, arg)
                self.assertEqual(struct.unpack_from("<6Q", run.stdout, cursor), expected, step)
                cursor += 48
                self.assertEqual(run.stdout[cursor:cursor + len(unread)], unread, step)
                cursor += len(unread)
            self.assertEqual(cursor, len(run.stdout))

    def test_fragments_and_failures(self):
        self.compare(1, b"", [(CONSUME, 0), (CONSUME, MAX), (READ, 1), (READ, 1)])
        self.compare(4, b"abcde", [
            (READ, 2), (READ, 0), (ERROR, 11), (EXCESS, 3), (READ, MAX),
            (READ, 0), (ERROR, 17), (CONSUME, 5), (CONSUME, 3), (READ, 3),
            (READ, 1), (READ, 2), (CONSUME, 2), (READ, 3),
        ])

    def test_small_consumes_across_compactions(self):
        for size in (1, 2, 7, 257):
            block = [(CONSUME, 1), (READ, 1)] * (size - 1)
            block += [(CONSUME, 1), (ERROR, 41), (EXCESS, MAX), (READ, 1), (READ, 1)]
            self.compare(size, bytes(range(256)) * 12, [(READ, MAX)] + block * 8)

    def test_random_boundaries(self):
        rng = random.Random(58013)
        for size in (1, 3, 16, 31, 65, 513, 4093):
            commands = []
            for _ in range(400):
                op = rng.choice((CONSUME, CONSUME, READ, READ, READ, ERROR, EXCESS))
                if op == ERROR:
                    arg = rng.choice((4, 11, 70))
                elif op == EXCESS:
                    arg = rng.choice((size + 1, MAX))
                else:
                    arg = rng.choice((0, 1, size, MAX, rng.randrange(size + 1)))
                commands.append((op, arg))
            self.compare(size, rng.randbytes(size * 47), commands)

    def test_invalid_capacities(self):
        for tool in self.tools:
            for size, code in ((0, 22), (1 << 62, 27), (MAX, 27)):
                run = subprocess.run([tool], input=struct.pack("<QQ", size, 0), capture_output=True, timeout=10)
                self.assertEqual((run.returncode, run.stdout, run.stderr), (1, b"", struct.pack("<Q", code)))

    def test_sealed_state_and_live_view(self):
        source = self.root / "invalid.pel"
        prefix = """use bufio: input, available, consume, fill;
use file: File, open_file, read_file;

fn main() -> error with io {
    let mut b = input(8)?;
    using file = open_file("input")?;
    let view = available(b);
"""
        for statement, message in (
            ("return b.first;", b"representation of 'Input' is sealed"),
            ("consume(b, 0)?; return view.len();", b"live view"),
            ("let n = fill[File, fn read_file](b, file)?; return n + view.len();", b"live view"),
        ):
            source.write_text(prefix + statement + "\n}\n")
            result = subprocess.run([PEL, "check", "--types", source], cwd=self.root,
                                    capture_output=True, timeout=30)
            self.assertEqual(result.returncode, 1, statement)
            self.assertIn(message, result.stderr)

    def test_file(self):
        rng = random.Random(9753)
        path = self.root / "input"
        for size, length in ((1, 0), (1, 257), (17, 17001), (4096, 65536), (65537, 270331)):
            data = rng.randbytes(length)
            path.write_bytes(data)
            for tool in self.tools:
                run = subprocess.run([tool, path, str(size)], capture_output=True, timeout=15)
                self.assertEqual((run.returncode, run.stderr), (0, b""))
                self.assertEqual(run.stdout, data)


if __name__ == "__main__":
    unittest.main()
