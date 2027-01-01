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
        let mut hit = get_mut(graph, key);
        if hit.len() != 0 {
            hit[0].value = value;
            hit[0].changes = hit[0].changes + 1;
        }
    } else if op == 2 {
        match try remove(graph, key) {
            ok(old) { return (old, 0); }
            error(code) { if code != 2 { fail code; } }
        }
    }
    let hit = get(graph, key);
    if hit.len() != 0 { return (hit[0], 0); }
    return (Weight { value: 0, changes: 0 }, 0);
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

fn check(state: &mut State, key: usize, values: &[Buffer[u8]]) -> error {
    if values.len() != 1 || values[0][0] != 124 + key { return 22; }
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
    if get(groups, 17)[0][0] != 125 { return 22; }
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

    def test_loans_and_seal(self):
        cases = [
            ("let view = get(m, 1); insert(m, 2, 3)?; return view[0];", b"live view"),
            ("let mut view = get_mut(m, 1); let n = remove(m, 1)?; return view[0];", b"live view"),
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
