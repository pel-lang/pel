from pathlib import Path
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[2]
PEL = ROOT / "bin/pel"

GRAPH = """
use pool: Key, pool, missing, same, insert, contains, length, capacity, reserve,
    get, get_mut, get_pair_mut, remove, release, visit;

struct Node[B] {
    next: Key[B],
    bytes: Buffer[u8],
}

struct Cursor[B] { head: Key[B] }
struct Stats { count: usize, sum: usize, stop: usize }

fn at_head[B](cursor: &Cursor[B], k: &Key[B]) -> bool {
    return same(cursor.head, k);
}

fn add[B](stats: &mut Stats, k: Key[B], node: &Node[B]) -> error {
    if same(k, missing[B]()) || node.bytes.len() != 1 { return 22; }
    stats.count = stats.count + 1;
    stats.sum = stats.sum + node.bytes[0];
    if stats.stop == stats.count { return 5; }
    return 0;
}

fn main() -> error with io {
    let mut nodes = brand G in pool[Node[G]]()?;
    let mut keys = allocate[Key[G]](129)?;
    if length(nodes) != 0 || contains(nodes, keys[0]) || !same(keys[0], missing[G]()) { return 1; }
    for i in 1..keys.len() {
        let mut data = allocate[u8](1)?;
        data[0] = i;
        keys[i] = insert(nodes, Node[G] { next: keys[i - 1], bytes: move(data) })?;
    }
    let cursor = Cursor[G] { head: keys[128] };
    let mut k = cursor.head;
    if !at_head(cursor, k) { return 1; }
    let mut remaining = length(nodes);
    while true {
        let some(hit) = get(nodes, k) else { break; };
        if !contains(nodes, k) || hit.bytes[0] != remaining { return 2; }
        k = hit.next;
        remaining = remaining - 1;
    }
    if remaining != 0 || !same(k, keys[0]) { return 3; }
    let mut pair = get_pair_mut(nodes, keys[120], keys[4])?;
    pair.first.bytes[0] = pair.second.bytes[0] + 9;
    pair.second.next = keys[12];
    let mut reverse = get_pair_mut(nodes, keys[4], keys[120])?;
    if reverse.second.bytes[0] != 13 || !same(reverse.first.next, keys[12]) { return 4; }
    reverse.second.bytes[0] = 120;
    match try get_pair_mut(nodes, keys[2], keys[2]) {
        ok(both) { return 5; }
        error(code) { if code != 22 { return 6; } }
    }
    let limit = capacity(nodes);
    let prior = keys[64];
    let item = remove(nodes, prior)?;
    if item.bytes[0] != 64 || !same(item.next, keys[63]) { return 7; }
    let replacement = insert(nodes, move(item))?;
    if same(prior, replacement) || capacity(nodes) != limit || contains(nodes, prior) { return 8; }
    match get(nodes, prior) { some(_) { return 9; } none {} }
    match get_mut(nodes, prior) { some(_) { return 9; } none {} }
    match try get_pair_mut(nodes, prior, replacement) {
        ok(both) { return 10; }
        error(code) { if code != 2 { return 11; } }
    }
    match try release(nodes, prior) {
        ok { return 12; }
        error(code) { if code != 2 { return 13; } }
    }
    match try reserve(nodes, 18446744073709551615) {
        ok { return 18; }
        error(code) { if code != 75 || capacity(nodes) != limit { return 19; } }
    }
    reserve(nodes, limit + 1)?;
    if capacity(nodes) <= limit { return 14; }
    let some(current) = get(nodes, replacement) else { return 14; };
    if current.bytes[0] != 64 { return 14; }
    release(nodes, keys[8])?;
    let mut stats = Stats { count: 0, sum: 0, stop: 4 };
    match try visit[fn add[G]](nodes, stats) {
        ok { return 15; }
        error(code) { if code != 5 || stats.count != 4 { return 16; } }
    }
    stats.count = 0;
    stats.sum = 0;
    stats.stop = 0;
    visit[fn add[G]](nodes, stats)?;
    if length(nodes) != 127 || stats.count != 127 || stats.sum != 8248 { return 17; }
    return 0;
}
"""

TRANSFER = """
use pool: pool, length, capacity, get, get_mut, insert, transfer, remove, contains;

fn main() -> error with io {
    let mut a = brand A in pool[Buffer[u8]]()?;
    let mut b = brand B in pool[Buffer[u8]]()?;
    let key = insert(a, allocate[u8](9)?)?;
    let some(mut source) = get_mut(a, key) else { return 1; };
    source[5] = 23;
    let changed = transfer(a, b, key)?;
    if length(a) != 0 || contains(a, key) { return 1; }
    let some(target) = get(b, changed) else { return 1; };
    if target[5] != 23 { return 1; }
    let n = capacity(b);
    match try transfer(a, b, key) {
        ok(wrong) { return 2; }
        error(code) { if code != 2 || capacity(b) != n || length(b) != 1 { return 3; } }
    }
    let next = transfer(b, a, changed)?;
    if contains(a, key) || contains(b, changed) { return 4; }
    let data = remove(a, next)?;
    if data.len() != 9 || data[5] != 23 { return 5; }
    let empty = insert(a, allocate[u8](0)?)?;
    let some(bytes) = get(a, empty) else { return 6; };
    if bytes.len() != 0 { return 7; }
    return 0;
}
"""

RETIREMENT = """
use aged: pool, length, capacity, insert, release, same, contains, get, get_mut;

fn main() -> error with alloc {
    let mut p = brand A in pool[usize]()?;
    let a = insert(p, 10)?;
    let limit = capacity(p);
    release(p, a)?;
    let b = insert(p, 20)?;
    if same(a, b) || contains(p, a) || capacity(p) != limit { return 1; }
    release(p, b)?;
    if length(p) != 0 || capacity(p) != limit - 1 { return 2; }
    for i in 0..limit {
        let k = insert(p, i)?;
        if !contains(p, k) || contains(p, a) || contains(p, b) { return 3; }
    }
    if capacity(p) < limit || length(p) != limit { return 4; }
    match get(p, a) { some(_) { return 5; } none {} }
    match get_mut(p, b) { some(_) { return 6; } none {} }
    return 0;
}
"""


class TypedPool(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.work = Path(folder.name)
        self.source = self.work / "main.pel"

    def native(self, body):
        self.source.write_text(body)
        for flags in ((), ("--without-search",)):
            with self.subTest(flags=flags):
                exe = self.work / ("plain" if flags else "default")
                subprocess.run([PEL, "build", self.source, *flags, "-o", exe],
                               cwd=self.work, check=True, timeout=60)
                run = subprocess.run([exe], capture_output=True, timeout=10)
                self.assertEqual((run.returncode, run.stdout, run.stderr), (0, b"", b""))

    def test_schedule(self):
        requests = [
            ("put a 1", "ok"),
            ("put b 1", "ok"),
            ("put aa 1", "ok"),
            ("put c 4", "ok"),
            ("need c a", "ok"),
            ("need c aa", "ok"),
            ("need a c", "error\tcycle"),
            ("ready", "ready\ta=5\taa=5\tb=1"),
            ("claim a", "ticket\t1"),
            ("finish 1", "ok"),
            ("claim aa", "ticket\t2"),
            ("finish 2", "ok"),
            ("claim c", "ticket\t3"),
            ("touch a", "ok"),
            ("finish 3", "error\tstale"),
            ("ticket 3", "work\t3\tc\t4\tcancelled"),
            ("drop a", "ok"),
            ("put a 1", "ok"),
            ("ticket 1", "work\t1\t-\t1\tretired"),
            ("ready", "ready\tc=4\ta=1\tb=1"),
            ("cut c aa", "ok"),
            ("need c a", "ok"),
            ("status c", "job\tc\t4\twaiting\t1\t0\t0"),
            ("x" * 513, "error\tlong"),
            ("stats", "stats\t4\t1\t3"),
            ("ticket 2", "work\t2\taa\t1\tdone"),
            ("claim a", "ticket\t4"),
            ("put a 1", "ok"),
            ("ticket 4", "work\t4\ta\t1\trunning"),
            ("put a 2", "ok"),
            ("ticket 4", "work\t4\ta\t1\tcancelled"),
            ("finish 4", "error\tstale"),
            ("drop a", "ok"),
            ("ticket 4", "work\t4\t-\t1\tretired"),
            ("status a", "error\tmissing"),
            ("put a 3", "ok"),
            ("finish 4", "error\tstale"),
            ("stats", "stats\t4\t0\t4"),
        ]
        commands = "\n".join(q for q, _ in requests).encode()
        replies = "".join(r + "\n" for _, r in requests).encode()
        project = ROOT / "examples/schedule"
        for flags in ((), ("--without-search",)):
            with self.subTest(flags=flags):
                binary = self.work / ("plain" if flags else "default")
                objects = self.work / (binary.name + "-objects")
                subprocess.run([PEL, "build", project, *flags, "--objects", objects, "-o", binary],
                               cwd=self.work, check=True, timeout=60)
                run = subprocess.run([binary], input=commands, capture_output=True, timeout=10)
                self.assertEqual((run.returncode, run.stdout, run.stderr), (0, replies, b""))
        proof = self.work / "proof"
        subprocess.run([PEL, "check", project, "extend_path", "--exact-result", "--out", proof],
                       cwd=self.work, check=True, timeout=90)
        subprocess.run([PEL, "verify", proof, project / "extend_path.peli",
                        "--object", self.work / "default-objects/pel.program.o",
                        "--program", self.work / "default", "--python"],
                       cwd=self.work, check=True, timeout=90)

    def test_slice_order(self):
        self.native("""
use slice: equal, less;

fn main() -> error {
    let mut a = local_array[i32](3);
    let mut b = local_array[i32](3);
    a[1] = -1;
    if !less(a, b) || less(b, a) || equal(a, b) { return 1; }
    if !less(a[..1], a) || less(a, a[..1]) || !equal(a[..1], b[..1]) { return 2; }
    if less("", "") || !less("", "T") || equal("T", "TT") { return 3; }
    return 0;
}
""")

    def test_owned_graph_and_disjoint_edits(self):
        self.native(GRAPH)

    def test_transfer_and_stale_access(self):
        self.native(TRANSFER)

    def test_retire_at_generation_limit(self):
        source = (ROOT / "lib/pool.pel").read_text()
        init = "p.slots[i].generation = 1;"
        self.assertEqual(source.count(init), 1)
        (self.work / "aged.pel").write_text(source.replace(init, "p.slots[i].generation = 18446744073709551614;"))
        self.native(RETIREMENT)

    def test_owner_identity_and_seal(self):
        for body, message in [
            ("let some(v) = get(p, foreign) else { return 1; }; return v;", b"conflicting types"),
            ("let some(v) = get[A, usize](p, foreign) else { return 1; }; return v;", b"mismatch"),
            ("let v = get_pair_mut(p, a, foreign)?; return 0;", b"conflicting types"),
            ("let k = transfer(p, q, foreign)?; return 0;", b"conflicting types"),
            ("let k = transfer(p, p, a)?; return 0;", b"conflicting arguments"),
            ("let k = Key[A] { slot: 0, generation: 1 }; return 0;", b"sealed"),
            ("return a.generation;", b"sealed"),
            ("return p.used;", b"sealed"),
            ("let x = pool[A, usize]()?; return 0;", b"generative"),
            ("let x = allocate[Pool[A, usize]](1)?; return 0;", b"without a zero constructor"),
        ]:
            self.reject(body, message)

    def test_live_views(self):
        for body in [
            "let some(v) = get(p, a) else { return 1; }; release(p, a)?; return v;",
            "let some(v) = get(p, a) else { return 1; }; let k = insert(p, 3)?; return v;",
            "let some(mut v) = get_mut(p, a) else { return 1; }; reserve(p, 64)?; return v;",
            "let some(mut v) = get_mut(p, a) else { return 1; }; "
            "let some(mut w) = get_mut(p, b) else { return 1; }; v = w; return 0;",
            "let mut v = get_pair_mut(p, a, b)?; release(p, a)?; return v.second;",
            "let some(v) = get(q, foreign) else { return 1; }; let k = transfer(p, q, a)?; return v;",
            "let loan = get(p, a); release(p, a)?; let some(v) = loan else { return 1; }; return v;",
        ]:
            self.reject(body, b"live view")
        self.reject("let some(mut v) = get(p, a) else { return 1; }; v = 3; return v;", b"immutable binding")

    def reject(self, body, message):
        with self.subTest(body=body):
            self.source.write_text("""
use pool: Pool, Key, pool, insert, get, get_mut, get_pair_mut, reserve, release, transfer;

fn main() -> error with alloc {
    let mut p = brand A in pool[usize]()?;
    let mut q = brand B in pool[usize]()?;
    let a = insert(p, 1)?;
    let b = insert(p, 2)?;
    let foreign = insert(q, 3)?;
    """ + body + "\n}\n")
            run = subprocess.run([PEL, "check", "--types", self.source],
                                 cwd=self.work, capture_output=True, timeout=30)
            self.assertEqual(run.returncode, 1, run.stderr)
            self.assertIn(message, run.stderr)


if __name__ == "__main__":
    unittest.main()
