from contextlib import contextmanager
from pathlib import Path
import struct
import subprocess
import tempfile
import unittest


TOOL = Path(__file__).resolve().parents[2] / "target/release/pel-core"


def message(source):
    return struct.pack(">I", len(source)) + source


def compile_image(process, source):
    process.stdin.write(message(source))
    process.stdin.flush()

    def read(n):
        data = process.stdout.read(n)
        if len(data) != n:
            raise EOFError("short reply")
        return data

    def count():
        return struct.unpack(">I", read(4))[0]

    def data():
        return read(count())

    status = read(1)
    if status == b"\1":
        raise ValueError(data().decode())
    if status != b"\0":
        raise ValueError(f"unexpected status {status!r}")
    return (count(), count()), (data(), data(), data())


@contextmanager
def images(target="macos", names=(), options=()):
    command = [TOOL, *options, "images", target, *names]
    with subprocess.Popen(command, stdin=subprocess.PIPE, stdout=subprocess.PIPE) as process:
        try:
            yield process
        finally:
            process.stdin.close()
            if process.wait(15):
                raise RuntimeError(f"images failed on {target} with {names}")


SOURCE = b"""fn leaf(x: usize) -> usize { return x + 1; }
fn branch(x: usize) -> usize { return leaf(x) + 2; }
fn other(x: usize) -> usize { return x + 3; }
fn read(x: usize) -> usize stack 128 {
    let a = branch(x);
    return other(a);
}
"""


TEXTS = b"""fn byte(text: &[u8], i: usize) -> usize {
    if i >= text.len() { return 255; }
    if text[i] == 65 { return 99; }
    return text[i];
}
fn palette(i: usize) -> usize { return byte(b"@palette@", i); }
fn independent(i: usize) -> usize { return i + 17; }
fn reply(i: usize) -> usize { return byte(b"ABZABA", i); }
fn untouched(i: usize) -> usize { return byte(b"ZKLLVX", i); }
fn both(i: usize) -> usize {
    let x = independent(i);
    let y = reply(i);
    return x + y;
}
fn entry(args: &[u8]) -> usize stack 2048 {
    let i = 5;
    let a = palette(i);
    let b = both(i);
    let c = untouched(i);
    return a + b + c;
}
""".replace(b"@palette@", b"ABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789" * 3)


def fresh(source, target="macos", names=(), options=()):
    with tempfile.TemporaryDirectory() as directory:
        out = Path(directory)
        path = out / "chosen.pel"
        path.write_bytes(source)
        if names:
            args = ["compile-isolated", path, out, target, *names]
        else:
            args = ["compile", path, out, "--system", target]
        result = subprocess.run([TOOL, *options, *args], capture_output=True)
        if result.returncode:
            raise ValueError(result.stderr.decode().strip())
        return (
            (out / "body.bin").read_bytes(),
            (out / "facts.txt").read_bytes(),
            (out / "symbols.tsv").read_bytes() if names else b"",
        )


class ResidentImages(unittest.TestCase):
    def compare(self, process, source, *args):
        expected = fresh(source, *args)
        metrics, actual = compile_image(process, source)
        self.assertEqual(actual, expected)
        return metrics

    def test_changes(self):
        for target in ("macos", "linux"):
            with self.subTest(target=target), images(target) as process:
                self.assertEqual(self.compare(process, SOURCE, target), (4, 4))
                edit = SOURCE.replace(b"x + 1", b"x + 5")
                self.assertNotEqual(fresh(SOURCE, target), fresh(edit, target))
                self.assertEqual(self.compare(process, edit, target), (3, 4))
                edit = edit.replace(b"x + 3", b"x + 7")
                self.assertEqual(self.compare(process, edit, target), (2, 4))
                edit = edit.replace(b"other(a)", b"other(x)")
                self.assertEqual(self.compare(process, edit, target), (1, 4))
                self.compare(process, SOURCE, target)
                self.compare(process, b"fn tiny(x: usize) -> usize { return x; }", target)

    def test_callee_changes_and_retained_callers(self):
        source = b"""fn leaf(out: &mut [u8], x: usize) -> usize { out[0] = 1; return x; }
fn through(out: &mut [u8], x: usize) -> usize { let n = leaf(out, x); return n + 3; }
fn other(x: usize) -> usize { return x + 13; }
fn top(out: &mut [u8], x: usize) -> usize { let v = through(out, x); return v * 2; }
fn run(out: &mut [u8], x: usize) -> usize stack 4096 { let y = top(out, x); return other(y); }
"""
        for args in (("macos", ()), ("linux", ("@*",))):
            with self.subTest(args=args), images(*args) as process:
                self.assertEqual(self.compare(process, source, *args), (5, 5))
                for store, count in (
                    (b"out[0] = 5;", 2),
                    (b"out[0] = x as u8;", 4),
                    (b"out[0] = 3;", 4),
                    (b"out[0] = 3; out[1] = 4;", 2),
                    (b"out[0] = 1;", 2),
                ):
                    edited = source.replace(b"out[0] = 1;", store)
                    self.assertEqual(self.compare(process, edited, *args), (count, 5))
                twice = source.replace(b"return n + 3;", b"return leaf(out, n) + 3;")
                self.compare(process, twice, *args)
                self.compare(process, twice.replace(b"out[0] = 1;", b"out[0] = x as u8;"), *args)
                unknown = source.replace(b"return x;", b"return missing;")
                with self.assertRaises(ValueError) as cold:
                    fresh(unknown, *args)
                with self.assertRaises(ValueError) as warm:
                    compile_image(process, unknown)
                self.assertEqual(str(warm.exception), str(cold.exception))
                self.compare(process, source, *args)

    def test_observed_helpers(self):
        sample = b"""fn room(count: usize) -> error with io {
    let mut items: [u16] = pages(count)?;
    if items.len() != count { return 40; }
    return 0;
}

fn sizes(count: usize) -> error with io {
    let mut words: [u8] = pages(count)?;
    return 0;
}

fn run(args: &[u8]) -> usize with io stack 16384 {
    let a = room(args.len());
    if a != 0 { return a; }
    let b = sizes(args.len());
    return b;
}
"""
        for target in ("macos", "linux"):
            names = ("@room", "@sizes")
            with self.subTest(target=target), images(target, names) as process:
                for kind in (b"u16", b"u8", b"u64", b"u16"):
                    changed = sample.replace(b"[u16]", b"[" + kind + b"]")
                    _, actual = compile_image(process, changed)
                    self.assertEqual(actual, fresh(changed, target, names))
                    self.assertEqual(actual[0], fresh(changed, target)[0])
                    places = [row.split() for row in actual[2].splitlines()]
                    self.assertCountEqual([r[0] for r in places], [b"room", b"sizes"])
                    end = 0
                    for _, pos, size in places:
                        self.assertGreaterEqual(int(pos), end)
                        end = int(pos) + int(size)
                        self.assertLessEqual(end, len(actual[0]))
                        block = actual[0][int(pos):end]
                        trap = 0xd4000001 if target == "linux" else 0xd4001001
                        self.assertEqual(block.count(struct.pack("<I", trap)), 2)
            for repeated in (("@room", "room"), ("@room", "@room")):
                with self.assertRaisesRegex(ValueError, "selected more than once"):
                    fresh(sample, target, repeated)
            with self.assertRaisesRegex(ValueError, "not a callee"):
                fresh(sample, target, ("@unknown",))

    def test_isolated(self):
        for names in (("branch",), ("branch", "other")):
            args = ("macos", names)
            with self.subTest(names=names), images(*args) as process:
                for text in (SOURCE, SOURCE.replace(b"x + 1", b"x + 8"), SOURCE):
                    self.compare(process, text, *args)
                bad = SOURCE.replace(b"branch(x)", b"leaf(x)")
                with self.assertRaises(ValueError):
                    compile_image(process, bad)
                self.compare(process, SOURCE, *args)

    def test_isolated_callee_edits(self):
        args = ("linux", ("branch",))
        with images(*args) as process:
            previous = None
            for leaf, branch in ((1, 2), (7, 2), (7, 4), (1, 2)):
                source = SOURCE.replace(b"x + 1", f"x + {leaf}".encode())
                source = source.replace(b"leaf(x) + 2", f"leaf(x) + {branch}".encode())
                _, actual = compile_image(process, source)
                self.assertEqual(actual, fresh(source, *args))
                body, _, symbols = actual
                name, start, size = symbols.split()
                offset = int(start)
                self.assertEqual(name, b"branch")
                linked = body[offset : offset + int(size)]
                self.assertEqual(linked, fresh(source.split(b"fn other")[0], "linux")[0])
                self.assertNotEqual(linked, previous)
                previous = linked
                broken = source.replace(b"leaf(x)", b"leaf(x, x)")
                with self.assertRaises(ValueError):
                    compile_image(process, broken)
                self.assertEqual(compile_image(process, source)[1], actual)

    def test_isolated_replacement_relinks_retained_callers(self):
        source = b"""fn prior(x: usize) -> usize { return x + 7; }
fn leaf(x: usize) -> usize { return x + 1; }
fn branch(x: usize) -> usize { let a = leaf(x); return prior(a); }
fn run(x: usize) -> usize stack 128 { return branch(x); }
"""
        changes = (b"return x + 1;", b"return x + 123456789123456789;", b"if x == 72345 { return 11; } return 9;")
        for target in ("macos", "linux"):
            args = (target, ("leaf", "prior", "@branch"))
            with self.subTest(target=target), images(*args) as process:
                caller = None
                positions = set()
                for replacement in (*changes, changes[0]):
                    edited = source.replace(changes[0], replacement)
                    metrics, actual = compile_image(process, edited)
                    self.assertEqual(actual, fresh(edited, *args))
                    self.assertEqual(metrics, (4 if caller is None else 2, 4))
                    body, _, regions = actual
                    offsets = {name: (int(at), int(size)) for name, at, size in map(bytes.split, regions.splitlines())}
                    positions.add(offsets[b"prior"][0])
                    start, size = offsets[b"branch"]
                    self.assertNotEqual(caller, body[start : start + size])
                    caller = body[start : start + size]
                self.assertGreater(len(positions), 1)

    def test_isolated_replacement_rechecks_contracts_and_stack(self):
        args = ("linux", ("leaf", "@branch"))
        with images(*args) as process:
            self.compare(process, SOURCE, *args)
            contract = SOURCE.replace(b"usize { return x + 1;", b"usize requires x >= 5 { return x + 1;")
            changed = contract.replace(b">= 5", b">= 7").replace(b"x + 1", b"x + 9")
            for source in (contract, changed, SOURCE):
                self.assertEqual(self.compare(process, source, *args), (3, 4))
            allocated = SOURCE.replace(
                b"usize { return x + 1;",
                b"usize stack 256 { let mut b: [u8; 256]; b[0] = x % 255; return b[0];",
            )
            with self.assertRaisesRegex(ValueError, "needs 256 bytes of stack") as cold:
                fresh(allocated, *args)
            with self.assertRaises(ValueError) as warm:
                compile_image(process, allocated)
            self.assertEqual(str(warm.exception), str(cold.exception))
            self.compare(process, allocated.replace(b"stack 128", b"stack 4096"), *args)
            self.compare(process, SOURCE, *args)

    def test_isolated_replacement_rechecks_permissions(self):
        source = b"""fn leaf(v: &[u8], x: usize) -> usize { return x + 1; }
fn branch(v: &[u8], x: usize) -> usize { return leaf(v, x) + 2; }
fn read(v: &[u8], x: usize) -> usize stack 128 { return branch(v, x); }
"""
        writes = source.replace(b"&[u8]", b"&mut [u8]", 1).replace(b"return x + 1;", b"v[0] = 9; return 9;")
        args = ("linux", ("leaf", "@branch"))
        with images(*args) as process:
            self.compare(process, source, *args)
            with self.assertRaisesRegex(ValueError, "needs a writable slice") as cold:
                fresh(writes, *args)
            with self.assertRaises(ValueError) as warm:
                compile_image(process, writes)
            self.assertEqual(str(warm.exception), str(cold.exception))
            self.compare(process, source, *args)

    def test_recovery(self):
        cases = [
            b"",
            SOURCE[:50],
            SOURCE.replace(b"return leaf(x)", b"return gone(x)"),
            SOURCE.replace(b"return leaf(x)", b"return leaf(x, x)"),
            SOURCE.replace(b"stack 128", b"stack 0"),
        ]
        with images() as process:
            self.compare(process, SOURCE)
            for source in cases:
                with self.subTest(source=source), self.assertRaises(ValueError) as cold:
                    fresh(source)
                with self.assertRaises(ValueError) as warm:
                    compile_image(process, source)
                self.assertEqual(str(cold.exception), str(warm.exception))
                self.compare(process, SOURCE)
            with self.assertRaises(ValueError):
                compile_image(process, b"\xff")
            self.compare(process, SOURCE)

    def test_import(self):
        with tempfile.TemporaryDirectory() as directory, images() as process:
            root = Path(directory)
            source = root / "entry.pel"
            dep = root / "dep.pel"
            source.write_text("use dep: leaf;\npub fn entry(x: usize) -> usize stack 128 {return leaf(x);}\n")
            results = []
            for word in (1, 5, 1):
                dep.write_text(f"fn leaf(x: usize) -> usize {{ return x + {word}; }}\n")
                command = [TOOL, "select", source, "entry", root, dep]
                subprocess.run(command, check=True, capture_output=True)
                chosen = (root / "chosen.pel").read_bytes()
                _, actual = compile_image(process, chosen)
                self.assertEqual(actual, fresh(chosen))
                results.append(actual[0])
            self.assertNotEqual(results[0], results[1])
            self.assertEqual(results[0], results[2])

    def test_tables(self):
        source = b"""spec fn item(n: usize) -> usize { 11 + n }
const ROW: [u8; 4] = [for i in 0..4: item(i)];
fn choose(k: usize) -> usize requires k < 4 { return ROW[k]; }
fn read(k: usize) -> usize stack 128 requires k < 4 { return choose(k); }
"""
        args = ("macos", (), ("--without", "vectors"))
        with images(*args) as process:
            for n in (11, 12, 254, 13, 11):
                edit = source.replace(b"11 + n", f"{n} + n".encode())
                if n > 252:
                    with self.assertRaisesRegex(ValueError, "above 8 bits"):
                        compile_image(process, edit)
                    continue
                _, actual = compile_image(process, edit)
                self.assertEqual(actual, fresh(edit, *args))
                self.assertTrue(actual[0].endswith(bytes(range(n, n + 4))))

    def test_shared_byte_strings(self):
        for target, names, inline in (("linux", (), True), ("macos", ("reply",), False)):
            source = TEXTS.replace(b"fn byte(", b"inline fn byte(") if inline else TEXTS
            total = 6 if inline else 7
            args = (target, names)
            with self.subTest(target=target), images(*args) as process:
                previous = None
                words = (b"ABZABA", b"ABZABC", b"ABZABA", b"ABZABB", b"ABZABCD", b"ABC", b"BCD", b"ABZABA")
                for word in words:
                    edited = source.replace(b"ABZABA", word)
                    stats, actual = compile_image(process, edited)
                    self.assertEqual(actual, fresh(edited, *args))
                    self.assertNotEqual(previous, actual[0])
                    if word == b"ABZABC":
                        self.assertEqual(stats, (3, total))
                    if word == b"BCD":
                        self.assertEqual(stats, (2, total))
                    if word == b"ABZABB":
                        self.assertEqual(stats, (6, total))
                    if word == b"ABZABCD":
                        self.assertEqual(stats, (3 if inline else 4, total))
                    previous = actual[0]
                broken = source.replace(b"ABZABA", br"ABZ\q")
                with self.assertRaises(ValueError) as cold:
                    fresh(broken, *args)
                with self.assertRaises(ValueError) as warm:
                    compile_image(process, broken)
                self.assertEqual(str(warm.exception), str(cold.exception))
                self.compare(process, source, *args)

    def test_table_length_and_user_constants(self):
        count = 108 + 6 + 6
        for n, rebuilt in ((15, 2), (count, 3), (count + 1, 3), (count + 2, 2)):
            source = TEXTS.replace(b'", i);', f'", i + {n});'.encode(), 1)
            grown = source.replace(b"ZKLLVX", b"ZKLLVXX")
            with self.subTest(n=n), images() as process:
                self.assertEqual(self.compare(process, source), (7, 7))
                self.assertEqual(self.compare(process, grown), (rebuilt, 7))
                self.assertEqual(self.compare(process, source), (rebuilt, 7))

    def test_resized_string_and_changed_callee_depth(self):
        source = b"""fn heavy(i: usize) -> usize {
    let mut a: [u8; 2112];
    a[0] = i % 255;
    return a[0];
}
""" + TEXTS
        bad = source.replace(
            b'return byte(b"ABZABA", i);',
            b'let j = heavy(i); return byte(b"ABZABCD", j);',
        )
        with images() as process:
            self.compare(process, source)
            with self.assertRaisesRegex(ValueError, "needs 2112 bytes of stack") as cold:
                fresh(bad)
            with self.assertRaises(ValueError) as warm:
                compile_image(process, bad)
            self.assertEqual(str(warm.exception), str(cold.exception))
            self.compare(process, source)
            self.compare(process, bad.replace(b"stack 2048", b"stack 4096"))
            self.compare(process, source)

    def test_relocated_byte_strings(self):
        for target in ("macos", "linux"):
            args = (target, ("reply", "independent"))
            with self.subTest(target=target), images(*args) as process:
                positions = []
                helpers = []
                for word in (b"ABZABA", b"ABC", b"ABZABCD", b"ABZABA"):
                    source = TEXTS.replace(b"ABZABA", word)
                    stats, actual = compile_image(process, source)
                    self.assertEqual(actual, fresh(source, *args))
                    body, _, symbols = actual
                    ranges = [line.split() for line in symbols.splitlines()]
                    self.assertEqual([r[0] for r in ranges], [b"reply", b"independent"])
                    start, size = map(int, ranges[1][1:])
                    positions.append(start)
                    helpers.append(body[start : start + size])
                    if len(positions) > 1:
                        self.assertEqual(stats, (4, 7))
                self.assertLess(positions[1], positions[0])
                self.assertEqual(positions[0], positions[-1])
                self.assertTrue(helpers[0])
                self.assertEqual(len(set(helpers)), 1)

    def test_small_tables_and_inline_comparisons(self):
        small = TEXTS.replace(b"ABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789" * 3, b"ABXYZ")
        comparison = TEXTS.replace(b"text[i] == 65", b'text.starts_with(b"ABA")')
        for source, changed, rebuilt in (
            (small, small.replace(b"ABZABA", b"ABZABX"), 6),
            (small, TEXTS, 6),
            (comparison, comparison.replace(b'with(b"ABA")', b'with(b"ABC")'), 2),
        ):
            with images() as process:
                self.assertNotEqual(fresh(source), fresh(changed))
                self.assertEqual(self.compare(process, source), (7, 7))
                self.assertEqual(self.compare(process, changed), (rebuilt, 7))
                self.assertEqual(self.compare(process, source), (rebuilt, 7))

    def test_user_table_named_like_strings(self):
        values = b"ABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789" * 3
        values = values[:-6] + b"QWERTY"
        source = b'const texts_1: [u8; 108] = b"' + values + b'";\n'
        source += TEXTS.replace(b"i + 17", b"i + texts_1[107]")
        with images() as process:
            self.assertEqual(self.compare(process, source), (7, 7))
            named = source.replace(b"QWERTY", b"QWERTZ")
            self.assertEqual(self.compare(process, named), (7, 7))
            quoted = named.replace(b"ABZABA", b"ABZABC")
            self.assertEqual(self.compare(process, quoted), (3, 7))
            self.assertEqual(self.compare(process, named), (3, 7))
            self.assertEqual(self.compare(process, source), (7, 7))

    def test_recursion(self):
        source = b"""fn seed(x: usize) -> usize { return x + 1; }
fn descend(x: usize) -> usize decreases x {
    if x == 0 { return 1; }
    return descend(x - 1);
}
fn read(x: usize) -> usize stack 4096 {
    let a = seed(x);
    return descend(a);
}
"""
        with images() as process:
            self.compare(process, source)
            self.assertEqual(self.compare(process, source.replace(b"x + 1", b"x + 2")), (2, 3))
            self.compare(process, source.replace(b"x + 1", b"(x + 2) * (x + 9) + (x + 3) * (x + 5)"))
            self.compare(process, source)

    def test_large_program(self):
        functions = [f"fn part{i}(x: usize) -> usize {{ return x + {i}; }}" for i in range(256, 512)]
        for i in range(255, 0, -1):
            stack = " stack 4096" if i == 1 else ""
            functions.append(
                f"fn part{i}(x: usize) -> usize{stack} {{ let n = part{2*i}(x); return part{2*i+1}(n); }}"
            )
        source = "\n".join(functions).encode()
        with images() as process:
            self.assertEqual(self.compare(process, source), (511, 511))
            self.assertEqual(self.compare(process, source.replace(b"x + 301;", b"x + 701;")), (9, 511))

    def test_truncation(self):
        for data in (b"\0", b"\0\0\0\x05x"):
            result = subprocess.run([TOOL, "images", "macos"], input=data, capture_output=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertEqual(result.stdout, b"")


if __name__ == "__main__":
    unittest.main()
