from pathlib import Path
import random
import struct
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[2]
PEL = ROOT / "bin/pel"
COMPILER = ROOT / "target/release/pel-compiler"
MODES = (("default", []), ("ordinary", ["--without-search"]))

TIMERS = """
use priority: PriorityQueue, priority_queue, length, set_priority, first_key, first_priority, pop_first, discard;
use io: read_all, write_all;

seal {
    zero struct Token { id: u32, stamp: u32 }

    fn token(id: u32, stamp: u32) -> Token { return Token { id: id, stamp: stamp }; }
    fn bits(t: Token) -> usize { return (t.id << 32) | t.stamp; }
    fn digest(t: Token) -> usize { return (t.id % 8).wrapping_sub(1); }
    fn equal(a: Token, b: Token) -> bool { return a.id == b.id; }
}

fn check_empty(q: &mut PriorityQueue[Token]) -> error with alloc {
    match try first_key(q) {
        ok(key) { fail 22; }
        error(code) { if code != 2 { fail 22; } }
    }
    match try first_priority(q) {
        ok(priority) { fail 22; }
        error(code) { if code != 2 { fail 22; } }
    }
    match try pop_first(q) {
        ok(key) { fail 22; }
        error(code) { if code != 2 { fail 22; } }
    }
    return 0;
}

fn main() -> error with io {
    let mut q = priority_queue[Token](fn digest, fn equal)?;
    let input = read_all(0)?;
    let mut out = allocate[u8](input.len() * 2)?;
    for i in 0..input.len() / 16 {
        let op = input[16 * i: le u32];
        let key = token(input[16 * i + 4: le u32], i + 1);
        if op == 0 {
            set_priority(q, key, input[16 * i + 8: le u64])?;
        } else if op == 1 {
            discard(q, key)?;
        } else if length(q) != 0 {
            out[32 * i + 24: le u64] = bits(pop_first(q)?);
        }
        out[32 * i: le u64] = length(q);
        if length(q) == 0 {
            check_empty(q)?;
        } else {
            out[32 * i + 8: le u64] = bits(first_key(q)?);
            out[32 * i + 16: le u64] = first_priority(q)?;
        }
    }
    return write_all(1, out);
}
"""

FAULTS = """
use priority: priority_queue, length, set_priority, discard, first_key, first_priority, pop_first;

fn digest(x: usize) -> usize { return x; }
fn equal(a: usize, b: usize) -> bool { return a == b; }

pub fn exercise(rounds: usize) -> (usize, error) with alloc {
    let mut q = priority_queue[usize](fn digest, fn equal)?;
    let mut failures = 0;
    for i in 0..97 {
        match try set_priority(q, i, 97 - i) {
            ok {}
            error(code) {
                if code != 12 || length(q) != i { fail 22; }
                if i != 0 {
                    if first_key(q)? != i - 1 || first_priority(q)? != 98 - i { fail 22; }
                    set_priority(q, 0, 0)?;
                    if first_key(q)? != 0 { fail 22; }
                    set_priority(q, 0, 97)?;
                }
                failures = failures + 1;
                set_priority(q, i, 97 - i)?;
            }
        }
    }
    for i in 0..rounds {
        let key = i % 97;
        set_priority(q, key, 0)?;
        set_priority(q, key, 97 - key)?;
        discard(q, key)?;
        set_priority(q, key, 97 - key)?;
    }
    for i in 0..97 {
        if first_priority(q)? != i + 1 || pop_first(q)? != 96 - i { fail 22; }
    }
    if length(q) != 0 { fail 22; }
    return (failures, 0);
}
"""

ALLOCATOR = r"""
#include "host.h"

typedef struct { uint64_t failures, error; } Result;
extern Result exercise(uint64_t);

static size_t run(size_t fail, size_t rounds) {
    reset(fail);
    Result r = exercise(rounds);
    require(r.error == 0 && r.failures == (fail != 0));
    clean();
    return attempts;
}

int main(void) {
    size_t count = run(0, 0);
    require(count > 3);
    for (size_t i = 1; i <= count; ++i) run(i, 0);
    require(run(0, 4096) == count);
    printf("allocator faults %zu\n", count);
}
"""


class Priority(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.work = Path(folder.name)

    def run_tool(self, *command, data=b""):
        result = subprocess.run(command, cwd=self.work, input=data, capture_output=True, timeout=90)
        self.assertEqual(result.returncode, 0, (command, result.stderr))
        return result.stdout

    def test_cancel_reschedule_and_pop(self):
        rng = random.Random(8249)
        last = (1 << 64) - 1
        put, cancel, pop = range(3)
        take = (pop, 0, 0)
        steps = [take, (cancel, 7, 0), (put, 7, last), (cancel, 7, 0), take]
        steps += [(put, i, p) for i, p in enumerate([1, 50, 2, 51, 52, 3, 4])]
        steps += [(cancel, 3, 0), (cancel, 1, 0), (cancel, 0, 0)] + [take] * 4
        steps += [(put, 9, 5), (put, 1, 5), (put, 2, 5), (put, 9, 5),
                  (put, 9, last), (put, 9, 5), (put, 2, 0), (put, 2, 5),
                  (cancel, 1, 0), (put, 1, 5)] + [take] * 3
        keys = [*range(256), 0xffffffff]
        steps += [(put, key, last) for key in keys]
        steps.append((cancel, keys[-1], 0))
        for _ in range(5000):
            op = rng.choice((put, put, put, cancel, pop))
            priority = rng.choice((0, last, rng.randrange(8), rng.getrandbits(64)))
            steps.append((op, rng.choice(keys), priority))
        steps += [take] * (len(keys) + 1)
        entries = {}
        expected = []
        data = bytearray()
        for stamp, (op, key, priority) in enumerate(steps, 1):
            data.extend(struct.pack("<IIQ", op, key, priority))
            removed = 0
            if op == put:
                entries[key] = priority, entries[key][1] if key in entries else stamp
            elif op == cancel:
                entries.pop(key, None)
            elif entries:
                old = min(entries, key=entries.get)
                removed = old << 32 | entries.pop(old)[1]
            if entries:
                first = min(entries, key=entries.get)
                due, order = entries[first]
                expected.append((len(entries), first << 32 | order, due, removed))
            else:
                expected.append((0, 0, 0, removed))
        self.assertFalse(entries)
        source = self.work / "main.pel"
        source.write_text(TIMERS)
        for mode, flags in MODES:
            with self.subTest(mode=mode):
                tool = self.work / mode
                self.run_tool(PEL, "build", source, *flags, "-o", tool)
                output = self.run_tool(tool, data=data)
                self.assertEqual(len(output), len(steps) * 32)
                for i, row in enumerate(struct.iter_unpack("<QQQQ", output)):
                    self.assertEqual(row, expected[i], (i, steps[i]))

    def test_allocation_failures_and_reuse(self):
        source = self.work / "faults.pel"
        source.write_text(FAULTS)
        host = self.work / "faults.c"
        host.write_text(ALLOCATOR)
        for mode, flags in MODES:
            with self.subTest(mode=mode):
                obj = self.work / (mode + ".o")
                tool = self.work / mode
                self.run_tool(COMPILER, "object", "--hooks", "--select", "faults", "exercise",
                              *flags, ROOT / "lib/option.pel", ROOT / "lib/result.pel",
                              ROOT / "lib/hash_map.pel",
                              ROOT / "lib/priority.pel", source, "-o", obj)
                self.run_tool("cc", "-I", ROOT / "compiler/tests", host, obj, "-o", tool)
                self.assertIn(b"allocator faults", self.run_tool(tool))


if __name__ == "__main__":
    unittest.main()
