from pathlib import Path
import random
import struct
import subprocess
import tempfile
import unittest

PEL = Path(__file__).resolve().parents[2] / "bin/pel"

EDGES = """
use hash_map: HashMap, hash_map, length, insert, get, get_mut, remove;
use io: read_all, write_all;

struct Edge { a: u32, b: u32 }
struct Weight { value: u32, changes: u32 }

fn digest(e: Edge) -> usize {
    return (e.a + e.b).wrapping_sub(1);
}

fn same(e: Edge, f: Edge) -> bool {
    return e.a == f.a && e.b == f.b || e.a == f.b && e.b == f.a;
}

fn apply(graph: &mut HashMap[Edge, Weight], op: usize, key: Edge, value: u32) -> (Weight, error) with alloc {
    if op == 0 {
        insert(graph, key, Weight { value: value, changes: 1 })?;
    } else if op == 1 {
        match get_mut(graph, key) {
            some(mut hit) {
                hit.value = value;
                hit.changes = hit.changes + 1;
            }
            none {}
        }
    } else if op == 2 {
        match try remove(graph, key) {
            ok(old) { return (old, 0); }
            error(code) { if code != 2 { fail code; } }
        }
    }
    let some(hit) = get(graph, key) else { return (Weight { value: 0, changes: 0 }, 0); };
    return (hit, 0);
}

fn main() -> error with io {
    let mut graph = hash_map[Edge, Weight](fn digest, fn same)?;
    let data = read_all(0)?;
    let mut out = allocate[u8](data.len())?;
    let mut i = 0;
    while i < data.len() {
        let key = Edge { a: data[i + 4: le u32], b: data[i + 8: le u32] };
        let weight = apply(graph, data[i: le u32], key, data[i + 12: le u32])?;
        out[i: le u64] = length(graph);
        out[i + 8: le u32] = weight.value;
        out[i + 12: le u32] = weight.changes;
        i = i + 16;
    }
    return write_all(1, out);
}
"""

OWNERS = """
use hash_map: hash_map, length, insert, get, remove, visit;

fn constant(n: usize) -> usize { return 7; }
fn same(a: usize, b: usize) -> bool { return a == b; }
fn bucket(n: usize) -> usize { return n % 4; }
fn equivalent(a: usize, b: usize) -> bool { return bucket(a) == bucket(b); }

struct State { seen: usize, stop: usize }

fn check(state: &mut State, key: usize, value: &[u8]) -> error {
    if value.len() != 1 || value[0] != 124 + key { return 22; }
    state.seen = state.seen + 1;
    if state.seen == state.stop { return 5; }
    return 0;
}

fn main() -> error with io {
    let mut exact = hash_map[usize, Buffer[u8]](fn constant, fn same)?;
    let mut groups = hash_map[usize, Buffer[u8]](fn bucket, fn equivalent)?;
    for i in 0..128 {
        let mut item = allocate[u8](1)?;
        item[0] = i;
        insert(exact, i, move(item))?;
    }
    for i in 0..128 {
        let item = remove(exact, i)?;
        if item[0] != i { return 22; }
        insert(groups, i, move(item))?;
    }
    if length(exact) != 0 || length(groups) != 4 { return 22; }
    let some(hit) = get(groups, 17) else { return 22; };
    if hit.len() != 1 || hit[0] != 125 { return 22; }
    let mut state = State { seen: 0, stop: 2 };
    match try visit[usize, Buffer[u8], State, fn check](groups, state) {
        ok { return 22; }
        error(code) { if code != 5 || state.seen != 2 { return 22; } }
    }
    state.stop = 0;
    visit[usize, Buffer[u8], State, fn check](groups, state)?;
    if state.seen != 6 { return 22; }
    return 0;
}
"""

LAZY = """
use hash_map: hash_map, get_or_insert_with, length, insert, remove, get;
use io: write_all;
use result: Result;

fn digest(key: usize) -> usize { return 7; }
fn same(a: usize, b: usize) -> bool { return a == b; }

fn start(block: &mut bool, key: usize, count: usize) -> Result[usize, usize] with io {
    let mut data = local_array[u8](2);
    data[0] = key;
    data[1] = count;
    match try write_all(1, data) {
        ok {}
        error(code) { fail code; }
    }
    if block { fail 0; }
    return Result::ok(key + count);
}

fn main() -> error with io {
    let mut map = hash_map[usize, usize](fn digest, fn same)?;
    for i in 0..6 { insert(map, i, i + 10)?; }
    let mut block = true;
    match get_or_insert_with[fn start](map, 13, block) {
        ok(_) { return 1; }
        error(code) { if code != 0 { return 2; } }
    }
    if length(map) != 6 { return 3; }
    match get(map, 13) { some(_) { return 4; } none {} }
    block = false;
    match get_or_insert_with[fn start](map, 13, block) {
        ok(mut row) {
            if row != 19 { return 5; }
            row = row + 1;
        }
        error(_) { return 6; }
    }
    block = true;
    match get_or_insert_with[fn start](map, 13, block) {
        ok(mut row) {
            if row != 20 { return 7; }
            row = row + 1;
        }
        error(_) { return 8; }
    }
    insert(map, 2, 99)?;
    if length(map) != 7 || remove(map, 2)? != 99 { return 9; }
    let some(value) = get(map, 13) else { return 10; };
    if value != 21 { return 11; }
    block = false;
    match get_or_insert_with[fn start](map, 2, block) {
        ok(row) { if row != 8 { return 12; } }
        error(_) { return 13; }
    }
    if length(map) != 7 { return 14; }
    for i in 0..6 {
        let some(item) = get(map, i) else { return 15; };
        if i != 2 && item != i + 10 { return 16; }
    }
    return 0;
}
"""


class HashMap(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.work = Path(folder.name)
        self.source = self.work / "main.pel"

    def both(self, source, data=b""):
        self.source.write_text(source)
        for name, flags in (("default", []), ("ordinary", ["--without-search"])):
            tool = self.work / name
            subprocess.run([PEL, "build", self.source, *flags, "-o", tool],
                           cwd=self.work, check=True, timeout=90)
            result = subprocess.run([tool], input=data, capture_output=True, timeout=30)
            self.assertEqual((result.returncode, result.stderr), (0, b""), name)
            yield result.stdout

    def test_undirected_edges(self):
        rng = random.Random(1533)
        edges = [(i, 256 - i) for i in range(128)] + [(0, 0), (0xffffffff, 0xffffffff)]
        steps = [(2, (0, 0)), (3, (0, 0))]
        wrapped = [(1, 7), (0, 1), (2, 6), (0, 3), (0, 9)]
        steps += [(0, edge) for edge in wrapped]
        steps += [(2, wrapped[0])]
        steps += [(3, edge) for edge in wrapped]
        steps += [(2, edge) for edge in wrapped[1:]]
        steps += [(0, edge) for edge in edges]
        steps += [(2, edge[::-1]) for edge in edges[::3]]
        steps += [(1, edge) for edge in edges]
        edges.extend((i, rng.randrange(512)) for i in range(400))
        steps += [(rng.randrange(4), rng.choice(edges)) for _ in range(3000)]
        steps += [(3, edge[::-1]) for edge in edges] + [(2, edge) for edge in edges]
        data = bytearray()
        expected = []
        graph = {}
        for op, (a, b) in steps:
            value = rng.getrandbits(32)
            data.extend(struct.pack("<IIII", op, a, b, value))
            key = min(a, b), max(a, b)
            if op == 0:
                graph[key] = value, 1
            elif op == 1 and key in graph:
                graph[key] = value, graph[key][1] + 1
            observed = graph.get(key, (0, 0))
            if op == 2:
                graph.pop(key, None)
            expected.append((len(graph), *observed))
        self.assertFalse(graph)
        for output in self.both(EDGES, data):
            self.assertEqual(len(output), len(data))
            for i, row in enumerate(struct.iter_unpack("<QII", output)):
                self.assertEqual(row, expected[i], (i, steps[i]))

    def test_distinct_policies_and_owned_values(self):
        for output in self.both(OWNERS):
            self.assertEqual(output, b"")

    def test_initializer_runs_once_per_miss_including_a_failed_attempt(self):
        for output in self.both(LAZY):
            self.assertEqual(output, bytes([13, 6, 13, 6, 2, 6]))
        for before, after, message in [
            ("fn main() -> error with io", "fn main() -> error with alloc", b"needs Io effects"),
            ("if row != 19", "insert(map, 77, 8)?; if row != 19", b"conflicts with live view"),
        ]:
            with self.subTest(message=message):
                self.assertEqual(LAZY.count(before), 1)
                self.source.write_text(LAZY.replace(before, after))
                check = subprocess.run([PEL, "check", self.source, "--types"], cwd=self.work,
                                       capture_output=True, timeout=30)
                self.assertEqual(check.returncode, 1)
                self.assertIn(message, check.stderr)

    def test_loans_and_seal(self):
        cases = [
            ("let some(view) = get(m, 1) else { fail 2; }; insert(m, 2, 3)?; return view;", b"live view"),
            ("let some(mut view) = get_mut(m, 1) else { fail 2; }; let n = remove(m, 1)?; return view;", b"live view"),
            ("let held = get(m, 1); insert(m, 2, 3)?; let some(v) = held else { fail 2; }; return v;", b"live view"),
            ("m.hash = fn other; return 0;", b"sealed"),
        ]
        for body, message in cases:
            with self.subTest(body=body):
                self.source.write_text("""
use hash_map: hash_map, insert, get, get_mut, remove;
fn hash(n: usize) -> usize { return n; }
fn other(n: usize) -> usize { return 0; }
fn same(a: usize, b: usize) -> bool { return a == b; }
fn main() -> error with io {
    let mut m = hash_map[usize, usize](fn hash, fn same)?;
    insert(m, 1, 9)?;
    """ + body + "\n}\n")
                result = subprocess.run([PEL, "check", self.source, "--types"], cwd=self.work,
                                        capture_output=True, timeout=30)
                self.assertEqual(result.returncode, 1)
                self.assertIn(message, result.stderr)


if __name__ == "__main__":
    unittest.main()
