import errno
from pathlib import Path
import random
import resource
import signal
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

OUTGOING = """use bufio: output, pending, write_buffered, flush;
use io: read_all, write_all;
use process: argument_count, argument;
use file: File, create_file, write_some;
use digits: parse_uint;

struct Sink {
    before: usize,
    limit: usize,
    done: usize,
    code: usize,
}

fn offer(s: &mut Sink, data: &[u8]) -> (usize, error) with io {
    if data.len() == 0 { fail 99; }
    let mut size = local_array[u8](8);
    size[0: le u64] = data.len();
    write_all(1, size)?;
    write_all(1, data)?;
    if s.before == 0 { return (s.done, s.code); }
    s.before = s.before - 1;
    if s.limit < data.len() { return (s.limit, 0); }
    return (data.len(), 0);
}

fn trace() -> error with io {
    let input = read_all(0)?;
    let mut b = output(input[0: le u64])?;
    let mut at = 8;
    let mut report = local_array[u8](32);
    while at < input.len() {
        let size = input[at: le u64];
        let mut sink = Sink {
            before: input[at + 8: le u64], limit: input[at + 16: le u64],
            done: input[at + 24: le u64], code: input[at + 32: le u64],
        };
        at = at + 40;
        let mut status = 0;
        let mut accepted = 0;
        if size == 18446744073709551615 {
            match try flush[Sink, fn offer](b, sink) {
                ok {}
                error(code) { status = code; }
            }
        } else {
            match try write_buffered[Sink, fn offer](b, sink, input[at..at + size]) {
                ok(n) { accepted = n; }
                error(done, code) { accepted = done; status = code; }
            }
            at = at + size;
        }
        let remaining = pending(b);
        report[0: le u64] = 0;
        report[8: le u64] = status;
        report[16: le u64] = accepted;
        report[24: le u64] = remaining.len();
        write_all(1, report)?;
        write_all(1, remaining)?;
    }
    return 0;
}

fn save(path: &[u8], capacity: usize, chunk: usize) -> error with io {
    if chunk == 0 { return 22; }
    using file = create_file(path)?;
    let data = read_all(0)?;
    let mut b = output(capacity)?;
    let mut at = 0;
    while at < data.len() {
        let mut n = data.len() - at;
        if chunk < n { n = chunk; }
        let accepted = write_buffered[File, fn write_some](b, file, data[at..at + n])?;
        if accepted != n { return 5; }
        at = at + n;
    }
    match try flush[File, fn write_some](b, file) {
        ok { return flush[File, fn write_some](b, file); }
        error(code) {
            write_all(1, pending(b))?;
            return code;
        }
    }
}

fn run() -> error with io {
    if argument_count() == 3 {
        return save(argument(0)?, parse_uint(argument(1)?, 10)?, parse_uint(argument(2)?, 10)?);
    }
    return trace();
}

fn main() -> error with io {
    match try run() {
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


class CompiledClient(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        directory = tempfile.TemporaryDirectory()
        cls.addClassCleanup(directory.cleanup)
        cls.root = Path(directory.name)
        source = cls.root / "main.pel"
        source.write_text(cls.source)
        cls.tools = [cls.root / "default", cls.root / "ordinary"]
        for tool, flags in zip(cls.tools, ([], ["--without-search"]), strict=True):
            subprocess.run([PEL, "build", source, *flags, "-o", tool], cwd=cls.root, check=True, timeout=60)

    def reject(self, prefix, cases):
        source = self.root / "invalid.pel"
        for statement, message in cases:
            source.write_text(prefix + statement + "\n}\n")
            result = subprocess.run([PEL, "check", "--types", source], cwd=self.root,
                                    capture_output=True, timeout=30)
            self.assertEqual(result.returncode, 1, statement)
            self.assertIn(message, result.stderr)


class Bufio(CompiledClient):
    source = SOURCE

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
        prefix = """use bufio: input, available, consume, fill;
use file: File, open_file, read_file;

fn main() -> error with io {
    let mut b = input(8)?;
    using file = open_file("input")?;
    let view = available(b);
"""
        self.reject(prefix, (
            ("return b.first;", b"representation of 'Input' is sealed"),
            ("consume(b, 0)?; return view.len();", b"live view"),
            ("let n = fill[File, fn read_file](b, file)?; return n + view.len();", b"live view"),
        ))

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


class BufferedOutput(CompiledClient):
    source = OUTGOING

    def compare(self, capacity, commands, expected=None, expected_calls=None):
        trace = bytearray(struct.pack("<Q", capacity))
        for data, before, limit, done, code in commands:
            size = MAX if data is None else len(data)
            trace.extend(struct.pack("<5Q", size, before, limit, done, code))
            trace.extend(data or b"")
        for tool in self.tools:
            run = subprocess.run([tool], input=trace, capture_output=True, timeout=15)
            self.assertEqual((run.returncode, run.stderr), (0, b""))
            pending = b""
            cursor = calls = 0
            results = []
            for i, (data, before, limit, done, code) in enumerate(commands):
                step = (tool.name, capacity, i)
                supplied = data or b""
                stream = pending + supplied
                sent = error = 0
                while True:
                    size, = struct.unpack_from("<Q", run.stdout, cursor)
                    cursor += 8
                    if not size:
                        break
                    calls += 1
                    self.assertEqual(error, 0, step)
                    self.assertLessEqual(sent + size, len(stream), step)
                    self.assertEqual(run.stdout[cursor:cursor + size], stream[sent:sent + size], step)
                    cursor += size
                    if before:
                        before -= 1
                        n = min(size, limit)
                    else:
                        n, error = done, code
                    if n > size or (not n and not error):
                        error = 5
                    else:
                        sent += n
                status, accepted, length = struct.unpack_from("<3Q", run.stdout, cursor)
                cursor += 24
                self.assertEqual(status, error, step)
                self.assertLessEqual(accepted, len(supplied), step)
                if not status:
                    self.assertEqual(accepted, len(supplied), step)
                    if data is None:
                        self.assertEqual(length, 0, step)
                self.assertLessEqual(length, capacity, step)
                self.assertEqual(sent + length, len(pending) + accepted, step)
                pending = run.stdout[cursor:cursor + length]
                cursor += length
                self.assertEqual(pending, stream[sent:sent + length], step)
                results.append((status, accepted, pending))
            self.assertEqual(cursor, len(run.stdout))
            if expected is not None:
                self.assertEqual(results, expected)
            if expected_calls is not None:
                self.assertEqual(calls, expected_calls)

    def test_batches_small_records(self):
        writes = [(b"record\n", MAX, MAX, 0, 0)] * 1024
        self.compare(256, writes + [(None, MAX, MAX, 0, 0)], expected_calls=28)

    def test_retry_after_progress(self):
        self.compare(4, [
            (b"abc", 0, 0, 0, 11), (b"defghij", 0, 0, 2, 11),
            (b"efghij", 1, 2, 1, 11), (b"fghij", 0, 0, 0, 11),
            (b"fghij", 1, 2, 3, 11), (b"klmn", 0, 0, 0, 0),
            (None, 1, 1, 1, 11), (None, 0, 0, 0, 0),
            (None, 0, 0, MAX, 11), (None, 0, 0, MAX, 0),
            (None, MAX, 1, 0, 0), (None, 0, 0, 0, 11),
        ], [
            (0, 3, b"abc"), (11, 1, b"cd"), (11, 1, b""), (11, 0, b""),
            (11, 5, b""), (0, 4, b"klmn"), (11, 0, b"mn"), (5, 0, b"mn"),
            (5, 0, b"mn"), (5, 0, b"mn"), (0, 0, b""), (0, 0, b""),
        ])
        self.compare(4, [
            (b"ab", MAX, MAX, 0, 0), (b"cdefghijk", 1, MAX, 2, 11),
            (b"ghijk", 1, 2, MAX, 0), (b"ijk", MAX, MAX, 0, 0),
            (None, 0, 0, 3, 11), (None, MAX, MAX, 0, 0),
        ], [
            (0, 2, b"ab"), (11, 4, b""), (5, 2, b""),
            (0, 3, b"ijk"), (11, 0, b""), (0, 0, b""),
        ])

    def test_random_output(self):
        rng = random.Random(448306)
        for size in (1, 2, 7, 32, 129, 4093):
            commands = []
            for _ in range(300):
                count = rng.choice((0, 1, size, size + 1, rng.randrange(3 * size + 1)))
                data = rng.randbytes(count) if rng.randrange(4) else None
                before = rng.randrange(4)
                limit = rng.choice((1, 2, size, MAX))
                done = rng.choice((0, 1, 2, size, MAX))
                code = rng.choice((4, 11, 28, 71)) if done not in (0, MAX) else rng.choice((0, 11))
                commands.append((data, before, limit, done, code))
            commands.append((None, MAX, MAX, 0, 0))
            self.compare(size, commands)

    def test_file(self):
        rng = random.Random(34105)
        for size, chunk, length in ((1, 1, 0), (1, 1, 37), (4096, 7, 100001),
                                    (131072, 8192, 275000), (4096, 200000, 200001)):
            data = rng.randbytes(length)
            for tool in self.tools:
                path = self.root / "new file"
                run = subprocess.run([tool, path, str(size), str(chunk)], input=data,
                                     capture_output=True, timeout=15)
                self.assertEqual((run.returncode, run.stdout, run.stderr), (0, b"", b""))
                self.assertEqual(path.read_bytes(), data)
                path.unlink()

    def test_partial_file_flush(self):
        limit = 65536 + 17

        def restrict_size():
            signal.signal(signal.SIGXFSZ, signal.SIG_IGN)
            _, hard = resource.getrlimit(resource.RLIMIT_FSIZE)
            resource.setrlimit(resource.RLIMIT_FSIZE, (limit, hard))

        data = random.Random(47046).randbytes(150000)
        for tool in self.tools:
            path = self.root / "limited"
            run = subprocess.run([tool, path, str(len(data)), "512"], input=data, capture_output=True,
                                 preexec_fn=restrict_size, timeout=15)
            self.assertEqual((run.returncode, run.stderr), (1, struct.pack("<Q", errno.EFBIG)))
            self.assertEqual(path.read_bytes(), data[:limit])
            self.assertEqual(run.stdout, data[limit:])
            path.unlink()

    def test_invalid_capacities(self):
        for tool in self.tools:
            for size, code in ((0, 22), (1 << 63, 27), (MAX, 27)):
                run = subprocess.run([tool], input=struct.pack("<Q", size), capture_output=True, timeout=10)
                self.assertEqual((run.returncode, run.stdout, run.stderr), (1, b"", struct.pack("<Q", code)))

    def test_sealed_state_and_live_view(self):
        prefix = """use bufio: output, pending, write_buffered, flush;
use file: File, create_file, write_some;

fn main() -> error with io {
    let mut b = output(8)?;
    using file = create_file("destination")?;
    let view = pending(b);
"""
        self.reject(prefix, (
            ("return b.end;", b"representation of 'Output' is sealed"),
            ("flush[File, fn write_some](b, file)?; return view.len();", b"live view"),
            ('let n = write_buffered[File, fn write_some](b, file, "a")?; return view.len() + n;', b"live view"),
        ))


if __name__ == "__main__":
    unittest.main()
