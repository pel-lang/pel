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

POSITIONS = """
use sequence: sequence, length, insert, get, get_mut, remove, move_range, visit;
use io: read_all, write_all;

fn fold(total: &mut usize, value: &usize) -> error {
    total = total.wrapping_mul(257).wrapping_add(value);
    return 0;
}

fn main() -> error with io {
    let data = read_all(0)?;
    let mut rows = sequence[usize]()?;
    let mut reply = allocate[u8](data.len() / 24 * 16)?;
    for i in 0..data.len() / 24 {
        let op = data[24 * i: le u64];
        let k = data[24 * i + 8: le u64];
        let n = data[24 * i + 16: le u64];
        let mut answer = 0;
        if op == 0 {
            insert(rows, k, n)?;
        } else if op == 1 {
            answer = remove(rows, k)?;
        } else if op == 2 {
            let some(mut value) = get_mut(rows, k) else { return 34; };
            answer = value;
            value = n;
        } else if op == 3 {
            let some(value) = get(rows, k) else { return 34; };
            answer = value;
        } else if op == 5 {
            move_range(rows, k, n >> 32, n & 4294967295)?;
        } else {
            visit[fn fold](rows, k, n, answer)?;
        }
        reply[16 * i: le u64] = answer;
        reply[16 * i + 8: le u64] = length(rows);
    }
    return write_all(1, reply);
}
"""

BOUNDS = """
use sequence: sequence, capacity, length, insert, reserve, remove, get, get_mut, partition_point, move_range, visit;

struct Limit { n: &usize }

fn before(limit: &Limit, element: &usize) -> bool {
    return element < limit.n;
}

fn next(pos: &mut usize, element: &usize) -> error {
    if element != pos / 3 { return 22; }
    pos = pos + 1;
    if pos == 93 { return 5; }
    return 0;
}

fn main() -> error with alloc {
    let mut s = sequence[usize]()?;
    let mut pos = 0;
    match get(s, 0) { some(_) { return 1; } none {} }
    match get_mut(s, 0) { some(_) { return 1; } none {} }
    visit[fn next](s, 0, 0, pos)?;
    match try insert(s, 1, 0) {
        ok { return 2; }
        error(code) { if code != 34 { return code; } }
    }
    match try remove(s, 0) {
        ok(x) { return 3; }
        error(code) { if code != 34 { return code; } }
    }
    let n = 6144;
    reserve(s, n)?;
    let slots = capacity(s);
    for i in 0..n { insert(s, i, i / 3)?; }
    if length(s) != n || capacity(s) != slots { return 4; }
    for i in 0..2049 {
        if partition_point[fn before](s, Limit { n: i }) != 3 * i { return 6; }
    }
    match get(s, n) { some(_) { return 7; } none {} }
    match get_mut(s, 18446744073709551615) { some(_) { return 7; } none {} }
    match try visit[fn next](s, 1, 0, pos) {
        ok { return 8; }
        error(code) { if code != 34 { return code; } }
    }
    match try visit[fn next](s, 0, n + 1, pos) {
        ok { return 9; }
        error(code) { if code != 34 || pos != 0 { return 10; } }
    }
    pos = 57;
    match try visit[fn next](s, 57, n, pos) {
        ok { return 11; }
        error(code) { if code != 5 || pos != 93 { return 12; } }
    }
    match try reserve(s, 18446744073709551615) {
        ok { return 13; }
        error(code) { if code != 12 { return code; } }
    }
    move_range(s, 0, n, 0)?;
    move_range(s, n, n, 0)?;
    match try move_range(s, 2, 1, 0) {
        ok { return 16; }
        error(code) { if code != 34 { return code; } }
    }
    match try move_range(s, 1, n + 1, 0) {
        ok { return 17; }
        error(code) { if code != 34 { return code; } }
    }
    match try move_range(s, 0, n - 1, 2) {
        ok { return 18; }
        error(code) { if code != 34 { return code; } }
    }
    if capacity(s) != slots || length(s) != n { return 14; }
    for i in 0..n {
        let last = n - 1 - i;
        if remove(s, last)? != last / 3 { return 15; }
    }
    return length(s);
}
"""

BUFFERS = """
use sequence: sequence, insert, get, get_mut, visit, partition_point;

fn shorter(limit: &usize, bytes: &[u8]) -> bool {
    return bytes.len() < limit;
}

fn count(total: &mut usize, bytes: &[u8]) -> error {
    total = total + bytes.len();
    return 0;
}

fn main() -> error with alloc {
    let mut rows = sequence[Buffer[u8]]()?;
    insert(rows, 0, allocate[u8](0)?)?;
    let some(empty) = get(rows, 0) else { return 1; };
    if empty.len() != 0 { return 2; }
    let some(mut bytes) = get_mut(rows, 0) else { return 3; };
    resize(bytes, 3)?;
    bytes[2] = 42;
    for i in 0..128 { insert(rows, 0, allocate[u8](0)?)?; }
    let some(last) = get(rows, 128) else { return 4; };
    if last.len() != 3 || last[2] != 42 { return 5; }
    if partition_point[fn shorter](rows, 1) != 128 { return 6; }
    let mut total = 0;
    visit[fn count](rows, 0, 129, total)?;
    if total != 3 { return 7; }
    return 0;
}
"""

FAULTS = """
use sequence: Sequence, sequence, length, insert, get, remove, move_range;

fn add(s: &mut Sequence[Buffer[usize]], value: usize) -> error with alloc {
    let mut item = allocate[usize](1)?;
    item[0] = value;
    return insert(s, 0, move(item));
}

pub fn exercise(rounds: usize) -> (usize, error) with alloc {
    let mut seq = sequence[Buffer[usize]]()?;
    let mut failures = 0;
    for i in 0..65 {
        match try add(seq, i) {
            ok {}
            error(code) {
                if code != 12 || length(seq) != i { fail 22; }
                for j in 0..i {
                    let some(item) = get(seq, j) else { fail 5; };
                    if item.len() != 1 || item[0] != i - 1 - j { fail 5; }
                }
                failures = failures + 1;
                add(seq, i)?;
            }
        }
    }
    for i in 0..rounds {
        move_range(seq, 0, 31, 34)?;
        move_range(seq, 34, 65, 0)?;
        let index = i % 65;
        let item = remove(seq, index)?;
        if item.len() != 1 || item[0] != 64 - index { fail 22; }
        insert(seq, index, move(item))?;
    }
    for i in 0..65 {
        let item = remove(seq, 0)?;
        if item[0] != 64 - i { fail 22; }
    }
    if length(seq) != 0 { fail 22; }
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
    require(count > 65);
    for (size_t i = 1; i <= count; ++i) run(i, 0);
    require(run(0, 4096) == count);
    printf("allocator faults %zu\n", count);
}
"""


class Sequence(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.work = Path(folder.name)

    def run_tool(self, *command, data=b""):
        result = subprocess.run(command, cwd=self.work, input=data, capture_output=True, timeout=90)
        self.assertEqual(result.returncode, 0, (command, result.stderr))
        return result.stdout

    def test_positions_and_ranges(self):
        source = self.work / "edits.pel"
        source.write_text(POSITIONS)
        rng = random.Random(6845)
        values, steps, expected = [], bytearray(), []
        mask = (1 << 64) - 1

        def perform(op, index, n=0):
            steps.extend(struct.pack("<QQQ", op, index, n))
            answer = 0
            if op == 0:
                values.insert(index, n)
            elif op == 1:
                answer = values.pop(index)
            elif op == 2:
                answer, values[index] = values[index], n
            elif op == 3:
                answer = values[index]
            elif op == 5:
                end, dest = n >> 32, n & 0xffffffff
                block = values[index:end]
                del values[index:end]
                values[dest:dest] = block
            else:
                for item in values[index:n]:
                    answer = (answer * 257 + item) & mask
            expected.append((answer, len(values)))

        for i in range(2048):
            perform(0, 0 if i % 2 else len(values), i)
        for _ in range(12000):
            op = rng.randrange(6) if values else 0
            k = rng.randrange(len(values) + (op in (0, 4, 5)))
            if op == 4:
                perform(op, k, rng.randrange(k, len(values) + 1))
            elif op == 5:
                end = rng.randrange(k, len(values) + 1)
                dest = rng.randrange(len(values) - (end - k) + 1)
                perform(op, k, (end << 32) | dest)
            else:
                perform(op, k, rng.getrandbits(64))
        while values:
            perform(1, rng.randrange(len(values)))
        for i in range(513):
            perform(0, i // 2, mask - i)
        perform(4, 0, len(values))
        for mode, flags in MODES:
            with self.subTest(mode=mode):
                tool = self.work / mode
                self.run_tool(PEL, "build", source, *flags, "-o", tool)
                result = self.run_tool(tool, data=steps)
                self.assertEqual(len(result), len(expected) * 16)
                for i, row in enumerate(struct.iter_unpack("<QQ", result)):
                    self.assertEqual(row, expected[i], i)

    def test_sorted_partition_bounds_and_early_exit(self):
        source = self.work / "bounds.pel"
        source.write_text(BOUNDS)
        for mode, flags in MODES:
            with self.subTest(mode=mode):
                self.run_tool(PEL, "run", source, *flags)

    def test_empty_buffer_is_present_and_mutation_survives_growth(self):
        source = self.work / "buffers.pel"
        source.write_text(BUFFERS)
        for mode, flags in MODES:
            with self.subTest(mode=mode):
                self.run_tool(PEL, "run", source, *flags)

    def test_structural_changes_require_the_previous_view_to_end(self):
        source = self.work / "view.pel"
        changes = (
            "insert(s, 0, 2)?;",
            "let x = remove(s, 1)?;",
            "move_range(s, 0, 1, 1)?;",
            "reserve(s, 100)?;",
        )
        for lookup in ("get", "get_mut"):
            for change in changes:
                with self.subTest(lookup=lookup, change=change):
                    source.write_text(f"""
use sequence: sequence, insert, get, get_mut, remove, move_range, reserve;

fn main() -> error with alloc {{
    let mut s = sequence[usize]()?;
    insert(s, 0, 0)?;
    insert(s, 1, 1)?;
    let some(value) = {lookup}(s, 0) else {{ return 1; }};
    {change}
    return value;
}}
""")
                    check = subprocess.run(
                        [PEL, "check", "--types", source], cwd=self.work, capture_output=True, timeout=30
                    )
                    self.assertEqual(check.returncode, 1, check.stderr)
                    self.assertIn(b"conflicts with live view", check.stderr)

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
                              *flags, ROOT / "lib/option.pel", ROOT / "lib/sequence.pel", source, "-o", obj)
                self.run_tool("cc", "-I", ROOT / "compiler/tests", host, obj, "-o", tool)
                self.assertIn(b"allocator faults", self.run_tool(tool))


if __name__ == "__main__":
    unittest.main()
